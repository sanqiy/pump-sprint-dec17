// Paper-trading sprint bot for pump.fun bonding curves (agent-fun/replay/v2).
//
// Most launches fail fast and each round trip surrenders roughly two and a
// half percent to curve fees, so this bot would rather sit in cash than
// churn. It buys a coin at most once, and only after demand has proved both
// broad and current: at least eight distinct buyers, buy-dominated lifetime
// volume with no single wallet dominating, positive net inflow over the last
// nine hundred slots without heavy recent selling, a real SOL reserve that
// has already built up but is far from graduation, no creator exit, and a
// price that has climbed gently rather than gone vertical or rolled over.
//
// Winners are harvested in two stages. Half the position is banked once the
// estimated exit value reaches a quarter above cost; the remainder then
// rides toward a higher target under a trailing stop. Losers and stale
// positions leave through a hard stop, a reserve-collapse stop, an
// inactivity stop, or a maximum holding period, which keeps slots recycling
// across enough distinct coins. Stakes shrink as equity draws down, and a
// late, minimum-size relaxed tier exists only to keep the distinct-coin
// pace when strict entries have been too scarce.
//
// The strategy is a pure function of the delivered batches: no clock, no
// randomness, no network, no environment. Identical replays therefore yield
// identical order logs.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

const LAMPORTS_PER_SOL = 1_000_000_000;

// Every threshold the strategy consults, named for the job it does.
const RULES = {
  // Position sizing.
  stakeSol: 0.19,
  minimumStakeSol: 0.03,
  pacingStakeSol: 0.016,
  pacingStakeFloorSol: 0.011,
  // Curve maturity window for a strict entry.
  reserveAtLeastSol: 2,
  reserveAtMostSol: 16,
  pacingReserveAtLeastSol: 0.8,
  ageAtLeastSlots: 500,
  ageAtMostSlots: 950,
  pacingAgeAtMostSlots: 24_000,
  // Breadth of demand.
  tradesAtLeast: 10,
  pacingTradesAtLeast: 6,
  buyersAtLeast: 8,
  pacingBuyersAtLeast: 4,
  buyShareAtLeast: 0.62,
  pacingBuyShareAtLeast: 0.5,
  largestBuyerShareAtMost: 0.45,
  // Trailing flow window.
  flowLookbackSlots: 900,
  recentNetAtLeastSol: 0.4,
  pacingRecentNetAtLeastSol: 0.05,
  recentBuysAtLeast: 6,
  pacingRecentBuysAtLeast: 3,
  recentSellShareAtMost: 0.55,
  // Price path over the momentum window.
  momentumLookbackSlots: 700,
  momentumAtLeast: 0.04,
  pacingMomentumAtLeast: -0.05,
  momentumAtMost: 0.55,
  pullbackFromPeakAtMost: 0.3,
  priceSampleEverySlots: 25,
  // Exits, as multiples of cost unless the name says otherwise.
  partialProfitMultiple: 1.25,
  fullProfitMultiple: 1.45,
  pacingProfitMultiple: 1.15,
  trailArmsAtMultiple: 1.22,
  trailKeepsFraction: 0.92,
  // Once half is banked the remainder has less to prove, so its trailing
  // stop keeps a larger fraction of the (reset) peak.
  trailKeepsFractionAfterPartial: 0.94,
  stopLossMultiple: 0.7,
  pacingStopLossMultiple: 0.85,
  reserveCollapseBelowFraction: 0.45,
  holdAtMostSlots: 2_200,
  pacingHoldAtMostSlots: 700,
  quietExitAfterSlots: 1_000,
  sellRetryAfterSlots: 30,
  buyRetryAfterSlots: 400,
  // Harness slippage tolerance.
  buySlippageBps: 900,
  sellSlippageBps: 1_500,
  // Distinct-coin pacing and drawdown brakes.
  pacingStartsAfterSlots: 40_000,
  distinctCoinTarget: 24,
  slotsPerPacedCoin: 9_000,
  halveStakeAtDrawdown: 0.1,
  haltEntriesAtDrawdown: 0.22,
};

type FlowEntry = { slot: number; signedSol: number; buy: boolean };
type PriceEntry = { slot: number; price: number };

interface CoinLedger {
  firstSeenSlot: number;
  creatorWallet: string;
  tradeTotal: number;
  buyerWallets: Set<string>;
  totalBoughtSol: number;
  totalSoldSol: number;
  biggestSingleBuySol: number;
  creatorSoldOut: boolean;
  peakPriceSeen: number;
  mostRecentTradeSlot: number;
  recentFlow: FlowEntry[];
  priceTrail: PriceEntry[];
}

interface PositionRecord {
  pacingEntry: boolean;
  openedSlot: number;
  reserveWhenOpenedSol: number;
  peakExitValueSol: number;
  lastSellOrderSlot: number;
  halfAlreadyBanked: boolean;
}

const ledgers = new Map<string, CoinLedger>();
const everBought = new Set<string>();
const buyAttemptSlot = new Map<string, number>();
const positionRecords = new Map<string, PositionRecord>();
const pacingBuyMints = new Set<string>();

let replayStartSlot: number | null = null;
let equityHighWaterSol = 0;

function newLedger(slot: number, creatorWallet: string): CoinLedger {
  return {
    firstSeenSlot: slot,
    creatorWallet,
    tradeTotal: 0,
    buyerWallets: new Set<string>(),
    totalBoughtSol: 0,
    totalSoldSol: 0,
    biggestSingleBuySol: 0,
    creatorSoldOut: false,
    peakPriceSeen: 0,
    mostRecentTradeSlot: slot,
    recentFlow: [],
    priceTrail: [],
  };
}

function currentPrice(state: BotState, mint: string): number {
  const curve = state.curves.get(mint);
  if (curve === undefined) return 0;
  const tokenReserve = Number(curve.virtual_token_reserves);
  if (tokenReserve === 0) return 0;
  return Number(curve.virtual_quote_reserves) / tokenReserve;
}

// Estimated proceeds from selling the whole holding into the curve now:
// constant-product output, less an allowance for the curve fee.
function sellAllValueSol(state: BotState, mint: string): number {
  const position = state.positions.get(mint);
  const curve = state.curves.get(mint);
  if (position === undefined || curve === undefined) return 0;
  const quoteReserveSol = Number(curve.virtual_quote_reserves) / LAMPORTS_PER_SOL;
  const tokenReserve = Number(curve.virtual_token_reserves);
  const tokensHeld = Number(position.token_amount);
  if (tokenReserve <= 0 || tokensHeld <= 0) return 0;
  const beforeFees = quoteReserveSol * (tokensHeld / (tokenReserve + tokensHeld));
  return beforeFees * 0.9875;
}

function markedEquitySol(state: BotState): number {
  let equity = Number(state.cash) / LAMPORTS_PER_SOL;
  for (const mint of state.positions.keys()) equity += sellAllValueSol(state, mint);
  return equity;
}

function trimLedger(ledger: CoinLedger, slot: number): void {
  const flowCutoff = slot - RULES.flowLookbackSlots;
  ledger.recentFlow = ledger.recentFlow.filter((entry) => entry.slot >= flowCutoff);
  const priceCutoff = slot - RULES.momentumLookbackSlots - 400;
  while (ledger.priceTrail.length > 1 && ledger.priceTrail[0].slot < priceCutoff) {
    ledger.priceTrail.shift();
  }
}

// Update ledgers from a batch's events, then register any filled buys so a
// coin is never entered twice and its exit record starts from the fill.
function recordBatch(state: BotState, batch: Batch): void {
  for (const event of batch.events) {
    if (event.event === 'CreateEvent') {
      if (!ledgers.has(event.mint)) {
        ledgers.set(event.mint, newLedger(event.slot, event.creator));
      }
      continue;
    }
    if (event.event !== 'TradeEvent') continue;

    // A coin whose creation predates the window is anchored at first sight;
    // its age is approximate, but every flow gate still applies.
    let ledger = ledgers.get(event.mint);
    if (ledger === undefined) {
      ledger = newLedger(event.slot, event.creator);
      ledgers.set(event.mint, ledger);
    }
    const amountSol = Number(BigInt(event.quote_amount)) / LAMPORTS_PER_SOL;
    ledger.tradeTotal += 1;
    ledger.mostRecentTradeSlot = event.slot;
    if (event.is_buy) {
      ledger.buyerWallets.add(event.user);
      ledger.totalBoughtSol += amountSol;
      if (amountSol > ledger.biggestSingleBuySol) ledger.biggestSingleBuySol = amountSol;
    } else {
      ledger.totalSoldSol += amountSol;
      if (event.user === ledger.creatorWallet) ledger.creatorSoldOut = true;
    }
    ledger.recentFlow.push({
      slot: event.slot,
      signedSol: event.is_buy ? amountSol : -amountSol,
      buy: event.is_buy,
    });

    const price = currentPrice(state, event.mint);
    if (price > ledger.peakPriceSeen) ledger.peakPriceSeen = price;
    const newestSample = ledger.priceTrail[ledger.priceTrail.length - 1];
    if (newestSample === undefined || event.slot - newestSample.slot >= RULES.priceSampleEverySlots) {
      ledger.priceTrail.push({ slot: event.slot, price });
    }
    trimLedger(ledger, event.slot);
  }

  for (const fill of batch.fills) {
    if (fill.side !== 'buy' || fill.status !== 'filled') continue;
    everBought.add(fill.mint);
    const curve = state.curves.get(fill.mint);
    positionRecords.set(fill.mint, {
      pacingEntry: pacingBuyMints.has(fill.mint),
      openedSlot: batch.slot,
      reserveWhenOpenedSol:
        curve === undefined ? 0 : Number(curve.real_quote_reserves) / LAMPORTS_PER_SOL,
      peakExitValueSol: 0,
      lastSellOrderSlot: Number.NEGATIVE_INFINITY,
      halfAlreadyBanked: false,
    });
  }
}

// Fractional price change across the momentum lookback, referenced to the
// last sample at or before the window start (or the earliest sample when the
// coin is younger than the window).
function priceMomentum(ledger: CoinLedger, slot: number, priceNow: number): number | null {
  const windowStart = slot - RULES.momentumLookbackSlots;
  let reference: PriceEntry | undefined;
  for (const sample of ledger.priceTrail) {
    if (sample.slot > windowStart) break;
    reference = sample;
  }
  if (reference === undefined) reference = ledger.priceTrail[0];
  if (reference === undefined || reference.price <= 0) return null;
  return priceNow / reference.price - 1;
}

interface RecentFlow {
  netSol: number;
  buys: number;
  sellShare: number;
}

function recentFlowOf(ledger: CoinLedger): RecentFlow {
  let netSol = 0;
  let buys = 0;
  let soldSol = 0;
  let grossSol = 0;
  for (const entry of ledger.recentFlow) {
    netSol += entry.signedSol;
    grossSol += Math.abs(entry.signedSol);
    if (entry.buy) buys += 1;
    else soldSol -= entry.signedSol;
  }
  return { netSol, buys, sellShare: grossSol === 0 ? 0 : soldSol / grossSol };
}

// A coin qualifies only by clearing every gate for its tier; the returned
// score merely ranks qualifiers against each other for the free slots.
function scoreIfQualified(
  state: BotState,
  mint: string,
  slot: number,
  pacing: boolean,
): number | null {
  const ledger = ledgers.get(mint);
  const curve = state.curves.get(mint);
  if (ledger === undefined || curve === undefined || curve.complete) return null;

  const reserveSol = Number(curve.real_quote_reserves) / LAMPORTS_PER_SOL;
  const ageSlots = slot - ledger.firstSeenSlot;
  const priceNow = currentPrice(state, mint);
  if (priceNow <= 0) return null;

  const reserveFloor = pacing ? RULES.pacingReserveAtLeastSol : RULES.reserveAtLeastSol;
  const ageCeiling = pacing ? RULES.pacingAgeAtMostSlots : RULES.ageAtMostSlots;
  if (reserveSol < reserveFloor || reserveSol > RULES.reserveAtMostSol) return null;
  if (ageSlots < RULES.ageAtLeastSlots || ageSlots > ageCeiling) return null;

  const tradesNeeded = pacing ? RULES.pacingTradesAtLeast : RULES.tradesAtLeast;
  const buyersNeeded = pacing ? RULES.pacingBuyersAtLeast : RULES.buyersAtLeast;
  if (ledger.tradeTotal < tradesNeeded) return null;
  if (ledger.buyerWallets.size < buyersNeeded) return null;

  const lifetimeVolume = ledger.totalBoughtSol + ledger.totalSoldSol;
  const buyShareNeeded = pacing ? RULES.pacingBuyShareAtLeast : RULES.buyShareAtLeast;
  if (lifetimeVolume <= 0) return null;
  if (ledger.totalBoughtSol / lifetimeVolume < buyShareNeeded) return null;
  if (ledger.biggestSingleBuySol > RULES.largestBuyerShareAtMost * ledger.totalBoughtSol) {
    return null;
  }
  if (ledger.creatorSoldOut && !pacing) return null;
  if (
    ledger.peakPriceSeen > 0 &&
    priceNow < ledger.peakPriceSeen * (1 - RULES.pullbackFromPeakAtMost)
  ) {
    return null;
  }

  const flow = recentFlowOf(ledger);
  const netNeeded = pacing ? RULES.pacingRecentNetAtLeastSol : RULES.recentNetAtLeastSol;
  const buysNeeded = pacing ? RULES.pacingRecentBuysAtLeast : RULES.recentBuysAtLeast;
  if (flow.netSol < netNeeded || flow.buys < buysNeeded) return null;
  // Even with net inflow, strict entries avoid coins where sellers already
  // account for most of the recent tape: that is distribution, not demand.
  if (!pacing && flow.sellShare > RULES.recentSellShareAtMost) return null;

  const momentum = priceMomentum(ledger, slot, priceNow);
  if (momentum === null) {
    if (!pacing) return null;
  } else {
    const momentumFloor = pacing ? RULES.pacingMomentumAtLeast : RULES.momentumAtLeast;
    if (momentum < momentumFloor || momentum > RULES.momentumAtMost) return null;
  }

  // Breadth dominates the ranking, fresh inflow next, then a preference for
  // mid-sized reserves, with momentum as a tie-breaking bonus.
  const reserveFit = 1 - Math.min(1, Math.abs(Math.log10(reserveSol / 18)));
  return (
    Math.min(ledger.buyerWallets.size, 60) +
    Math.min(flow.netSol, 8) * 6 +
    Math.min(flow.buys, 40) * 0.8 +
    reserveFit * 12 +
    (momentum === null ? 0 : Math.min(momentum, 0.8) * 10)
  );
}

function recordFor(mint: string, slot: number): PositionRecord {
  const existing = positionRecords.get(mint);
  if (existing !== undefined) return existing;
  const created: PositionRecord = {
    pacingEntry: false,
    openedSlot: slot,
    reserveWhenOpenedSol: 0,
    peakExitValueSol: 0,
    lastSellOrderSlot: Number.NEGATIVE_INFINITY,
    halfAlreadyBanked: false,
  };
  positionRecords.set(mint, created);
  return created;
}

type ExitDecision = 'hold' | 'bank-half' | 'sell-all';

// Evaluate every exit guard for one holding. A full exit always outranks
// banking half, and the partial harvest happens at most once per position.
function decideExit(state: BotState, mint: string, slot: number): ExitDecision {
  const position = state.positions.get(mint);
  if (position === undefined) return 'hold';
  const record = recordFor(mint, slot);
  if (slot - record.lastSellOrderSlot < RULES.sellRetryAfterSlots) return 'hold';

  const costSol = Number(position.cost_lamports) / LAMPORTS_PER_SOL;
  const valueSol = sellAllValueSol(state, mint);
  if (valueSol > record.peakExitValueSol) record.peakExitValueSol = valueSol;

  const curve = state.curves.get(mint);
  const reserveSol = curve === undefined ? 0 : Number(curve.real_quote_reserves) / LAMPORTS_PER_SOL;
  const profitMultiple = record.pacingEntry ? RULES.pacingProfitMultiple : RULES.fullProfitMultiple;
  const stopMultiple = record.pacingEntry ? RULES.pacingStopLossMultiple : RULES.stopLossMultiple;
  const holdLimit = record.pacingEntry ? RULES.pacingHoldAtMostSlots : RULES.holdAtMostSlots;

  let sellAll = false;
  if (costSol > 0 && valueSol >= costSol * profitMultiple) sellAll = true;
  else if (
    costSol > 0 &&
    record.peakExitValueSol >= costSol * RULES.trailArmsAtMultiple &&
    valueSol <=
      record.peakExitValueSol *
        (record.halfAlreadyBanked
          ? RULES.trailKeepsFractionAfterPartial
          : RULES.trailKeepsFraction)
  ) {
    sellAll = true;
  } else if (costSol > 0 && valueSol <= costSol * stopMultiple) sellAll = true;
  else if (
    record.reserveWhenOpenedSol > 0 &&
    reserveSol < record.reserveWhenOpenedSol * RULES.reserveCollapseBelowFraction
  ) {
    sellAll = true;
  } else if (slot - record.openedSlot >= holdLimit) sellAll = true;
  else {
    const ledger = ledgers.get(mint);
    const quietForLong =
      ledger !== undefined && slot - ledger.mostRecentTradeSlot >= RULES.quietExitAfterSlots;
    if (quietForLong && costSol > 0 && valueSol < costSol) sellAll = true;
  }
  if (sellAll) return 'sell-all';

  const canBankHalf =
    !record.pacingEntry &&
    !record.halfAlreadyBanked &&
    costSol > 0 &&
    valueSol >= costSol * RULES.partialProfitMultiple &&
    position.token_amount > 1n;
  if (!canBankHalf) return 'hold';
  // The peak tracked so far values the whole position. After selling half,
  // comparing the remainder against that peak would trip the trailing stop
  // almost immediately, so rebase the peak to the remainder's own value and
  // let it ride on its own merits.
  record.peakExitValueSol = valueSol / 2;
  return 'bank-half';
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  if (replayStartSlot === null) replayStartSlot = batch.slot;
  recordBatch(state, batch);
  const slot = batch.slot;
  const batchOrderCap = state.hello.caps.max_orders_per_batch;
  const orders: OrderInput[] = [];

  const pendingMints = new Set<string>();
  for (const pending of state.pending.values()) pendingMints.add(pending.order.mint);

  // Exits first: a freed slot and banked proceeds beat a new entry decided
  // on the same slot.
  for (const [mint, position] of state.positions) {
    if (orders.length >= batchOrderCap) break;
    if (pendingMints.has(mint)) continue;
    const decision = decideExit(state, mint, slot);
    if (decision === 'hold') continue;
    const record = recordFor(mint, slot);
    record.lastSellOrderSlot = slot;
    if (decision === 'bank-half') record.halfAlreadyBanked = true;
    orders.push({
      side: 'sell',
      mint,
      token_amount: decision === 'bank-half' ? position.token_amount / 2n : position.token_amount,
      max_slippage_bps: RULES.sellSlippageBps,
    });
    pendingMints.add(mint);
  }

  // Drawdown brakes and the distinct-coin pace. The final window length is
  // not announced, so pacing targets one new coin per nine thousand slots.
  const equitySol = markedEquitySol(state);
  if (equitySol > equityHighWaterSol) equityHighWaterSol = equitySol;
  const drawdown = equityHighWaterSol > 0 ? 1 - equitySol / equityHighWaterSol : 0;
  const elapsedSlots = slot - replayStartSlot;
  const paceTarget = Math.min(
    RULES.distinctCoinTarget,
    Math.floor(elapsedSlots / RULES.slotsPerPacedCoin),
  );
  const pacingMode = elapsedSlots >= RULES.pacingStartsAfterSlots && everBought.size < paceTarget;
  if (drawdown >= RULES.haltEntriesAtDrawdown && !pacingMode) return orders;

  let openSlotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
  if (openSlotsLeft <= 0 || orders.length >= batchOrderCap) return orders;

  // Strict candidates must have traded in this batch. Pacing mode may also
  // reconsider every coin seen so far, best score first.
  const candidates: string[] = [];
  const alreadyListed = new Set<string>();
  for (const event of batch.events) {
    if (event.event !== 'TradeEvent' || alreadyListed.has(event.mint)) continue;
    alreadyListed.add(event.mint);
    candidates.push(event.mint);
  }
  if (pacingMode) {
    for (const mint of ledgers.keys()) {
      if (!alreadyListed.has(mint)) candidates.push(mint);
    }
  }

  // Two tiers: strict entries at full stake, and only when none qualify,
  // minimum-size pacing entries. Pacing never displaces a quality entry.
  let pacingTier = false;
  let shortlist: Array<{ score: number; mint: string }> = [];
  for (const pacing of pacingMode ? [false, true] : [false]) {
    shortlist = [];
    for (const mint of candidates) {
      if (everBought.has(mint) || pendingMints.has(mint)) continue;
      if (state.positions.has(mint)) continue;
      const attemptedAt = buyAttemptSlot.get(mint);
      if (attemptedAt !== undefined && slot - attemptedAt < RULES.buyRetryAfterSlots) continue;
      const score = scoreIfQualified(state, mint, slot, pacing);
      if (score !== null) shortlist.push({ score, mint });
    }
    pacingTier = pacing;
    if (shortlist.length > 0) break;
  }
  shortlist.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));

  let cashAvailableSol = Number(state.freeCashLamports()) / LAMPORTS_PER_SOL;
  const txFeeSol = Number(state.txFeeLamports()) / LAMPORTS_PER_SOL;
  for (const entry of shortlist) {
    if (openSlotsLeft <= 0 || orders.length >= batchOrderCap) break;
    const capSol = Number(state.maxBuyLamports(entry.mint)) / LAMPORTS_PER_SOL;
    let stakeSol = Math.min(RULES.stakeSol, capSol * 0.98);
    if (drawdown >= RULES.halveStakeAtDrawdown) {
      stakeSol = Math.min(stakeSol, RULES.stakeSol / 2);
    }
    // Pacing entries only satisfy the distinct-coin guardrail, so they stay
    // at the smallest size that still makes a round trip meaningful.
    if (pacingTier) stakeSol = Math.min(stakeSol, RULES.pacingStakeSol);
    const floorSol = pacingTier ? RULES.pacingStakeFloorSol : RULES.minimumStakeSol;
    if (stakeSol < floorSol) continue;
    if (cashAvailableSol < stakeSol + txFeeSol) continue;

    buyAttemptSlot.set(entry.mint, slot);
    if (pacingTier) pacingBuyMints.add(entry.mint);
    orders.push({
      side: 'buy',
      mint: entry.mint,
      quote_lamports: BigInt(Math.floor(stakeSol * LAMPORTS_PER_SOL)),
      max_slippage_bps: RULES.buySlippageBps,
    });
    cashAvailableSol -= stakeSol + txFeeSol;
    openSlotsLeft -= 1;
    pendingMints.add(entry.mint);
  }
  return orders;
}

await runBot({ onBatch });
