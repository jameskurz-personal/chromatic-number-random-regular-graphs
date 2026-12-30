module

public import ChiGnd.MasterCoupling
public import ChiGnd.FractionalLP
public import ChiGnd.ProtectedSwitching
public import ChiGnd.Transfers

/-!
# Root Library: Companion Lean 4.37.0 Core Formalization for *The Chromatic Number of Dense Random Regular Graphs*

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Imports the four zero-`sorry`, zero-`native_decide` Lean 4.37.0 modules:
1. `ChiGnd.MasterCoupling`: finite probability spaces (`FinProb`), Cauchy-Schwarz and Minkowski
   inequalities, standard-deviation stability `|sd(X) - sd(Y)| ≤ ‖X - Y‖₂`, conditional variance
   contraction `Var(E[X | e]) ≤ E[(X - M)^2]`, discrete Kantorovich-Rubinstein duality
   (`W₁ = ∑ |ΔCDF|`), integer `d_TV ≤ W₁`, sparse-certificate `A₁` and `A₂` mixed-difference
   bounds (Theorem 1(a)), `M`-step switching kernel density induction, exact per-pair and product
   unmasking identities (Lemma 2.3(c)), and six-pair deletion-before-addition telescope gap
   `u - v ∈ {1, 2, 3}` (Section 2.3).
2. `ChiGnd.FractionalLP`: fractional chromatic number `χ_f` and `b`-capped exact-cover `χ_f^(b)`,
   weak LP duality (`α · χ_f ≥ n` and `ω ≤ χ_f`), edge monotonicity, constructive hereditary
   exact-cover trimming, basic-solution LP certificate stability (`M2`, `A₂(φ ∘ χ_f^(b)) ≤ 5 b³`,
   Section 3.3), and exact kernel-verified finite-graph LP values (`C₅, K₄, C₄`).
3. `ChiGnd.ProtectedSwitching`: exact degree preservation, edge-count preservation, simplicity,
   and involution for protected red/blue 2-switches, alternating 6-cycles, and unit degree
   transfers; protected-switch ratio cancellation and mass contraction (Section 6.2); sublinear
   alternating-odds and two-sided binomial-sandwich algebra `p(1 ± 3 C₀ √(L/d))` (Theorem 3(a));
   fixed-ratio even-degree parity and rounding identities (Theorem 2(d)); exact mask-edge variance
   algebra (Proposition 4.3); and deterministic ceiling colouring lower bound (Theorem 2(a)-(b)).
4. `ChiGnd.Transfers`: quantitative Lévy / Kolmogorov-via-`W₁` smoothing inequality and full
   standardized CLT transfer (Corollaries 1.1-1.3), all-order concentration and anti-concentration
   interval transfers, exact exponent margins, integer TV event transfers (`U8`: `α(R)` vs `α(P)`),
   and monotone sandwich transfers (`U5`: `ch(R) - χ(R)`, `χ_DP(R) ≤ (200 + ε) χ(R)`, and
   sublinear concentration windows).

See `ChiGnd/Transfers.lean` for the explicit scope boundary distinguishing the Lean-4 verified
deterministic/probabilistic/LP/switching/transfer core from paper-only asymptotic random-graph
concentration estimates.
-/
