module

public import ChiGnd.MasterCoupling
public import ChiGnd.FractionalLP
public import ChiGnd.ProtectedSwitching
public import Mathlib.Tactic

/-!
# Distributional Transfers: Quantitative Kolmogorov-via-`W1` CLT, Integer TV, and Sandwich Bounds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Companion Lean 4.37.0 formalization for *The Chromatic Number of Dense Random Regular Graphs*
(Section 1 Corollaries 1.1-1.4, Section 5, and Theorem 3(b)).

## Contents
1. **Quantitative Lévy / Kolmogorov-via-`W1` smoothing inequality & CLT transfer**:
   - Explicit `1/η`-Lipschitz ramp test functions `ramp t η x` yielding two-sided CDF
     transfers `P(X ≤ t) ≤ P(Y ≤ t + η) + W / η` and `P(Y ≤ t - η) - W / η ≤ P(X ≤ t)`.
   - Quantitative Kolmogorov distance against any `L_Φ`-Lipschitz target CDF `Φ`:
     `|P(X ≤ t) - Φ(t)| ≤ ε + 2 √(L_Φ * W)` (optimized at `η = √(W / L_Φ)`).
   - Full standardized CLT preservation theorem: if `W_1(X_n, Y_n) / σ_n → 0` and
     `(Y_n - z_n) / σ_n` converges uniformly in CDF to a Lipschitz limit `Φ`, then
     `(X_n - z_n) / σ_n` converges uniformly in CDF to `Φ` (Corollaries 1.1-1.3).
   - Concentration and anti-concentration interval-width transfers (`|X - z| > R + Δ` and
     `sup_y P(y ≤ X ≤ y + L_int)`) via explicit Lipschitz tent functions.
   - Exact exponent margins for Corollaries 1.1-1.3 (`β_n ≥ 1/4`, `ϖ_n ≥ (1 - 2h)/4`,
     `C > 140 ⟹ C/16 - 15/4 > 5`).
2. **Total-variation transfer for integer-valued variables (`U8`: `α(R)` vs `α(P)`)**:
   - Arbitrary event and high-probability transfer `|P(A(X)) - P(A(Y))| ≤ d_TV ≤ E[|X - Y|]`.
3. **Monotone sandwich high-probability transfers (`U5`: `ch(R) - χ(R)`, `χ_DP(R)`)**:
   - List-chromatic gap transfer `0 ≤ ch(R) - χ(R) ≤ g + w` (Corollary 1.4(b)).
   - Correspondence-chromatic ratio transfer `χ_DP(R) ≤ (200 + ε) * χ(R)` (Corollary 1.4(a)).
   - Sublinear concentration-window transfer `χ(R) ∈ [a, b + w]` (Theorem 3(b)).

## Honest Scope Declaration
This Lean 4.37.0 library (`ChiGnd`) formally verifies in the Lean kernel (standard axioms
`[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`):
- **Verified in Lean 4**: finite probability space $L^2$/SD stability, conditional variance
  contraction `Var(E[X | e]) ≤ E[(X - M)^2]`, discrete Kantorovich-Rubinstein duality
  (`W_1 = ∑ |ΔCDF|`), integer `d_TV ≤ W_1`, sparse-certificate `A_1` and `A_2` mixed-difference
  bounds, `M`-step switching kernel density induction, exact per-pair & multi-pair unmasking
  identities, six-pair deletion-before-addition telescope gap `u - v ∈ {1, 2, 3}`;
  fractional chromatic weak LP duality, monotonicity, constructive hereditary trimming,
  basic-solution LP certificate stability (`M2`, `A_2(φ ∘ χ_f^(b)) ≤ 5 b^3`), and exact
  finite-graph LP values (`C_5, K_4, C_4`);
  exact degree preservation for protected 2-switches, alternating 6-cycles, and unit degree
  transfers, protected-switch ratio cancellation & mass contraction, sublinear alternating-odds
  and two-sided binomial-sandwich algebra, fixed-ratio parity/rounding identities, mask-edge
  variance algebra, and deterministic ceiling colouring bounds;
  quantitative Kolmogorov-via-`W_1` CLT transfer, interval concentration/anti-concentration
  transfers, integer TV event transfers, and monotone sandwich transfers for `ch(R) - χ(R)`
  and `χ_DP(R) ≤ (200 + ε) χ(R)`.
- **Paper-only (not formalized in Lean 4)**: asymptotic random-graph spectral/trace-moment
  concentration (Lemmas 2.1-2.2, 5.1, 7.1), dense degree-sequence enumeration (Liebenau-Wormald,
  McKay), independent-menu / Erdős-Rényi chromatic limit laws imported from prior preprints,
  peeling / hypercontractive fragment sampling in Sections 6.3-6.4 and Appendix A, and
  asymptotic sublinear colour repair / second-moment calculations in Section 7.2.
-/

@[expose] public section

namespace ChiGnd

open Finset BigOperators

/-! ## Section 1: Quantitative Kolmogorov-via-`W1` Smoothing and CLT Transfer -/

section W1Transfers

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]

/-- Two finite random variables `(μ₁, X)` and `(μ₂, Y)` have Kantorovich-Rubinstein (`W_1`)
distance bounded by `W` if `|E[φ(X)] - E[φ(Y)]| ≤ W` for every `1`-Lipschitz `φ : ℝ → ℝ`. -/
def HasW1Bound (μ₁ : FinProb Ω₁) (X : Ω₁ → ℝ) (μ₂ : FinProb Ω₂) (Y : Ω₂ → ℝ) (W : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, FinProb.IsOneLip φ →
    |μ₁.expect (fun ω₁ => φ (X ω₁)) - μ₂.expect (fun ω₂ => φ (Y ω₂))| ≤ W

/-- Any coupling `γ` of `μ₁, μ₂` certifies `HasW1Bound` with `W = E_γ[|X - Y|]`. -/
theorem hasW1Bound_of_coupling {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂}
    {γ : FinProb (Ω₁ × Ω₂)} (hγ : FinProb.IsCoupling μ₁ μ₂ γ)
    (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) :
    HasW1Bound μ₁ X μ₂ Y (γ.expect (fun p => |X p.1 - Y p.2|)) :=
  fun _ hφ => FinProb.kr_expect_diff_le_coupling hγ X Y hφ

/-- Affine scaling of `HasW1Bound`: shifting by `z` and dividing by `σ > 0` scales `W` to `W / σ`. -/
theorem hasW1Bound_affine {μ₁ : FinProb Ω₁} {X : Ω₁ → ℝ} {μ₂ : FinProb Ω₂} {Y : Ω₂ → ℝ}
    {W z σ : ℝ} (hσ : 0 < σ) (hW : HasW1Bound μ₁ X μ₂ Y W) :
    HasW1Bound μ₁ (fun ω₁ => (X ω₁ - z) / σ) μ₂ (fun ω₂ => (Y ω₂ - z) / σ) (W / σ) := by
  intro φ hφ
  let ψ : ℝ → ℝ := fun u => σ * φ ((u - z) / σ)
  have hψ : FinProb.IsOneLip ψ := by
    intro x y
    dsimp only [ψ]
    rw [← mul_sub, abs_mul, abs_of_pos hσ]
    have hl := hφ ((x - z) / σ) ((y - z) / σ)
    have hsub : (x - z) / σ - (y - z) / σ = (x - y) / σ := by ring
    rw [hsub, abs_div, abs_of_pos hσ] at hl
    have hmul := mul_le_mul_of_nonneg_left hl (le_of_lt hσ)
    rwa [mul_div_cancel₀ _ (ne_of_gt hσ)] at hmul
  have hbd := hW ψ hψ
  have hE1 : μ₁.expect (fun ω₁ => ψ (X ω₁)) = σ * μ₁.expect (fun ω₁ => φ ((X ω₁ - z) / σ)) := by
    simpa [ψ] using μ₁.expect_const_mul σ (fun ω₁ => φ ((X ω₁ - z) / σ))
  have hE2 : μ₂.expect (fun ω₂ => ψ (Y ω₂)) = σ * μ₂.expect (fun ω₂ => φ ((Y ω₂ - z) / σ)) := by
    simpa [ψ] using μ₂.expect_const_mul σ (fun ω₂ => φ ((Y ω₂ - z) / σ))
  rw [hE1, hE2, ← mul_sub, abs_mul, abs_of_pos hσ] at hbd
  rw [le_div_iff₀' hσ]
  exact hbd

/-- Explicit piecewise-linear ramp function equal to `1` on `(-∞, t]`, `0` on `[t + η, ∞)`,
and decreasing linearly with slope `-1/η` on `[t, t + η]`. -/
noncomputable def ramp (t η x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (x - t) / η))

lemma ramp_nonneg (t η x : ℝ) : 0 ≤ ramp t η x := le_max_left _ _

lemma ramp_le_one (t η x : ℝ) : ramp t η x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma ramp_eq_one_of_le {t η x : ℝ} (hη : 0 < η) (hx : x ≤ t) : ramp t η x = 1 := by
  unfold ramp
  have hdiv : (x - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη)
  have h1 : 1 ≤ 1 - (x - t) / η := by linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma ramp_eq_zero_of_ge {t η x : ℝ} (hη : 0 < η) (hx : t + η ≤ x) : ramp t η x = 0 := by
  unfold ramp
  have hdiv : 1 ≤ (x - t) / η := by rw [le_div_iff₀ hη]; linarith
  have h0 : 1 - (x - t) / η ≤ 0 := by linarith
  rw [min_eq_right (by linarith), max_eq_left h0]

lemma abs_max_sub_max_le (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

lemma abs_min_sub_min_le (a b c : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- `η * ramp t η` is `1`-Lipschitz for every `η > 0`. -/
lemma isOneLip_mul_ramp {t η : ℝ} (hη : 0 < η) :
    FinProb.IsOneLip (fun x => η * ramp t η x) := by
  intro x y
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_pos hη]
  have h1 : |ramp t η x - ramp t η y| ≤ |(1 - (x - t) / η) - (1 - (y - t) / η)| :=
    le_trans (abs_max_sub_max_le _ _ 0) (abs_min_sub_min_le _ _ 1)
  have h2 : |(1 - (x - t) / η) - (1 - (y - t) / η)| = |x - y| / η := by
    have hrew : (1 - (x - t) / η) - (1 - (y - t) / η) = -(x - y) / η := by ring
    rw [hrew, abs_div, abs_neg, abs_of_pos hη]
  rw [h2] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hη)
  rwa [mul_div_cancel₀ _ (ne_of_gt hη)] at hmul

/-- **CDF Upper Transfer via `W_1`**:
If `HasW1Bound μ₁ X μ₂ Y W`, then for ALL `t : ℝ` and `η > 0`:
`P(X ≤ t) ≤ P(Y ≤ t + η) + W / η`. -/
theorem cdf_upper_transfer_of_w1 {μ₁ : FinProb Ω₁} {X : Ω₁ → ℝ} {μ₂ : FinProb Ω₂} {Y : Ω₂ → ℝ}
    {W t η : ℝ} (hη : 0 < η) (hW : HasW1Bound μ₁ X μ₂ Y W) :
    μ₁.probEvent (fun ω₁ => X ω₁ ≤ t) ≤ μ₂.probEvent (fun ω₂ => Y ω₂ ≤ t + η) + W / η := by
  have h1 : μ₁.probEvent (fun ω₁ => X ω₁ ≤ t) ≤ μ₁.expect (fun ω₁ => ramp t η (X ω₁)) := by
    unfold FinProb.probEvent FinProb.expect
    refine Finset.sum_le_sum fun ω₁ _ => ?_
    dsimp only
    by_cases hx : X ω₁ ≤ t
    · rw [ite_eq_left hx, ramp_eq_one_of_le hη hx, mul_one]
    · rw [ite_eq_right hx]
      exact mul_nonneg (μ₁.nonneg ω₁) (ramp_nonneg t η (X ω₁))
  have h2 : μ₂.expect (fun ω₂ => ramp t η (Y ω₂)) ≤ μ₂.probEvent (fun ω₂ => Y ω₂ ≤ t + η) := by
    unfold FinProb.probEvent FinProb.expect
    refine Finset.sum_le_sum fun ω₂ _ => ?_
    dsimp only
    by_cases hy : Y ω₂ ≤ t + η
    · rw [ite_eq_left hy]
      nlinarith [μ₂.nonneg ω₂, ramp_le_one t η (Y ω₂)]
    · rw [ite_eq_right hy]
      have hge : t + η ≤ Y ω₂ := le_of_not_ge hy
      rw [ramp_eq_zero_of_ge hη hge, mul_zero]
  have hlip := hW (fun x => η * ramp t η x) (isOneLip_mul_ramp hη)
  rw [μ₁.expect_const_mul, μ₂.expect_const_mul, ← mul_sub, abs_mul, abs_of_pos hη] at hlip
  have hdiff : |μ₁.expect (fun ω₁ => ramp t η (X ω₁)) - μ₂.expect (fun ω₂ => ramp t η (Y ω₂))| ≤
      W / η := by
    rw [le_div_iff₀' hη]; exact hlip
  linarith [(abs_le.mp hdiff).2]

/-- **CDF Lower Transfer via `W_1`**:
If `HasW1Bound μ₁ X μ₂ Y W`, then for ALL `t : ℝ` and `η > 0`:
`P(Y ≤ t - η) - W / η ≤ P(X ≤ t)`. -/
theorem cdf_lower_transfer_of_w1 {μ₁ : FinProb Ω₁} {X : Ω₁ → ℝ} {μ₂ : FinProb Ω₂} {Y : Ω₂ → ℝ}
    {W t η : ℝ} (hη : 0 < η) (hW : HasW1Bound μ₁ X μ₂ Y W) :
    μ₂.probEvent (fun ω₂ => Y ω₂ ≤ t - η) - W / η ≤ μ₁.probEvent (fun ω₁ => X ω₁ ≤ t) := by
  have hsym : HasW1Bound μ₂ Y μ₁ X W := by
    intro φ hφ
    rw [abs_sub_comm]
    exact hW φ hφ
  have h := cdf_upper_transfer_of_w1 (t := t - η) hη hsym
  have hsimp : t - η + η = t := by ring
  rw [hsimp] at h
  linarith

/-- **Quantitative Kolmogorov-via-`W_1` Smoothing Inequality (parametric `η`)**:
If `F_Y` is within `ε` of an `L_Φ`-Lipschitz target CDF `Φ`, and `HasW1Bound μ₁ X μ₂ Y W`,
then for EVERY `t : ℝ` and EVERY `η > 0`:
`|P(X ≤ t) - Φ(t)| ≤ ε + L_Φ * η + W / η`. -/
theorem kolmogorov_le_of_w1_eta {μ₁ : FinProb Ω₁} {X : Ω₁ → ℝ} {μ₂ : FinProb Ω₂} {Y : Ω₂ → ℝ}
    {Φ : ℝ → ℝ} {L_Φ ε W η : ℝ} (hη : 0 < η)
    (hΦ_lip : ∀ s₁ s₂, |Φ s₁ - Φ s₂| ≤ L_Φ * |s₁ - s₂|)
    (hY_close : ∀ s, |μ₂.probEvent (fun ω₂ => Y ω₂ ≤ s) - Φ s| ≤ ε)
    (hW : HasW1Bound μ₁ X μ₂ Y W) (t : ℝ) :
    |μ₁.probEvent (fun ω₁ => X ω₁ ≤ t) - Φ t| ≤ ε + L_Φ * η + W / η := by
  have hup := cdf_upper_transfer_of_w1 (t := t) hη hW
  have hlo := cdf_lower_transfer_of_w1 (t := t) hη hW
  have hYp := abs_le.mp (hY_close (t + η))
  have hYm := abs_le.mp (hY_close (t - η))
  have hΦp : |Φ (t + η) - Φ t| ≤ L_Φ * η := by
    have := hΦ_lip (t + η) t
    have hsub : t + η - t = η := by ring
    rwa [hsub, abs_of_pos hη] at this
  have hΦm : |Φ (t - η) - Φ t| ≤ L_Φ * η := by
    have := hΦ_lip (t - η) t
    have hsub : t - η - t = -η := by ring
    rwa [hsub, abs_neg, abs_of_pos hη] at this
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp hΦm).1, hYm.1, hlo]
  · linarith [(abs_le.mp hΦp).2, hYp.2, hup]

/-- **Sharp Square-Root Kolmogorov-via-`W_1` Inequality**:
Optimizing `η = √(W / L_Φ)` yields, for all `t : ℝ`,
`|P(X ≤ t) - Φ(t)| ≤ ε + 2 √(L_Φ * W)`. -/
theorem kolmogorov_le_sqrt_w1 {μ₁ : FinProb Ω₁} {X : Ω₁ → ℝ} {μ₂ : FinProb Ω₂} {Y : Ω₂ → ℝ}
    {Φ : ℝ → ℝ} {L_Φ ε W : ℝ} (hL : 0 < L_Φ) (hW0 : 0 ≤ W)
    (hΦ_lip : ∀ s₁ s₂, |Φ s₁ - Φ s₂| ≤ L_Φ * |s₁ - s₂|)
    (hY_close : ∀ s, |μ₂.probEvent (fun ω₂ => Y ω₂ ≤ s) - Φ s| ≤ ε)
    (hW : HasW1Bound μ₁ X μ₂ Y W) (t : ℝ) :
    |μ₁.probEvent (fun ω₁ => X ω₁ ≤ t) - Φ t| ≤ ε + 2 * Real.sqrt (L_Φ * W) := by
  rcases eq_or_lt_of_le hW0 with rfl | hWpos
  · -- W = 0: let η > 0 be arbitrary, so |...| ≤ ε + L_Φ * η for every η > 0
    rw [mul_zero, Real.sqrt_zero, mul_zero, add_zero]
    by_contra hgt
    push Not at hgt
    set gap := |μ₁.probEvent (fun ω₁ => X ω₁ ≤ t) - Φ t| - ε
    have hgap : 0 < gap := by linarith
    have hηpos : 0 < gap / (2 * L_Φ) := by positivity
    have hbd := kolmogorov_le_of_w1_eta hηpos hΦ_lip hY_close hW t
    rw [zero_div, add_zero] at hbd
    have hsimp : L_Φ * (gap / (2 * L_Φ)) = gap / 2 := by field_simp [ne_of_gt hL]
    linarith
  · set η := Real.sqrt (W / L_Φ)
    have hηpos : 0 < η := Real.sqrt_pos.mpr (div_pos hWpos hL)
    have hbd := kolmogorov_le_of_w1_eta hηpos hΦ_lip hY_close hW t
    have h1 : L_Φ * η = Real.sqrt (L_Φ * W) := by
      have hsqL : L_Φ = Real.sqrt (L_Φ ^ 2) := (Real.sqrt_sq (le_of_lt hL)).symm
      calc
        L_Φ * Real.sqrt (W / L_Φ) = Real.sqrt (L_Φ ^ 2) * Real.sqrt (W / L_Φ) := by rw [← hsqL]
        _ = Real.sqrt (L_Φ ^ 2 * (W / L_Φ)) := (Real.sqrt_mul (sq_nonneg L_Φ) _).symm
        _ = Real.sqrt (L_Φ * W) := by congr 1; field_simp [ne_of_gt hL]
    have h2 : W / η = Real.sqrt (L_Φ * W) := by
      have hsqW : W = Real.sqrt (W ^ 2) := (Real.sqrt_sq (le_of_lt hWpos)).symm
      calc
        W / Real.sqrt (W / L_Φ) = Real.sqrt (W ^ 2) / Real.sqrt (W / L_Φ) := by rw [← hsqW]
        _ = Real.sqrt (W ^ 2 / (W / L_Φ)) := (Real.sqrt_div (sq_nonneg W) _).symm
        _ = Real.sqrt (L_Φ * W) := by congr 1; field_simp [ne_of_gt hL, ne_of_gt hWpos]
    linarith

/-- **Standardized CLT Transfer Theorem (Corollaries 1.1–1.3)**:
Given sequences of finite probability spaces and variables `X_n, Y_n`, centers `z_n`, scales
`σ_n > 0`, and `W_1` bounds `W_n ≥ 0` with `W_n / σ_n → 0`:
if `(Y_n - z_n) / σ_n` converges uniformly in CDF to an `L_Φ`-Lipschitz limit `Φ`, then
`(X_n - z_n) / σ_n` converges uniformly in CDF to `Φ`. -/
theorem standardized_clt_transfer_of_w1
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, Fintype (Ω₁ n)] [∀ n, Fintype (Ω₂ n)]
    (μ₁ : ∀ n, FinProb (Ω₁ n)) (X : ∀ n, Ω₁ n → ℝ)
    (μ₂ : ∀ n, FinProb (Ω₂ n)) (Y : ∀ n, Ω₂ n → ℝ)
    (z σ W : ℕ → ℝ) (Φ : ℝ → ℝ) (L_Φ : ℝ)
    (hL : 0 < L_Φ) (hσ : ∀ n, 0 < σ n) (hW0 : ∀ n, 0 ≤ W n)
    (hΦ_lip : ∀ s₁ s₂, |Φ s₁ - Φ s₂| ≤ L_Φ * |s₁ - s₂|)
    (hW : ∀ n, HasW1Bound (μ₁ n) (X n) (μ₂ n) (Y n) (W n))
    (hW_ratio : ∀ δ > 0, ∃ N₁, ∀ n ≥ N₁, W n / σ n < δ)
    (hY_clt : ∀ δ > 0, ∃ N₂, ∀ n ≥ N₂, ∀ t : ℝ,
      |(μ₂ n).probEvent (fun ω => (Y n ω - z n) / σ n ≤ t) - Φ t| < δ) :
    ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ t : ℝ,
      |(μ₁ n).probEvent (fun ω => (X n ω - z n) / σ n ≤ t) - Φ t| < δ := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by linarith
  have hw_thresh : 0 < (δ / 4) ^ 2 / L_Φ := by positivity
  rcases hW_ratio ((δ / 4) ^ 2 / L_Φ) hw_thresh with ⟨N₁, hN₁⟩
  rcases hY_clt (δ / 2) hδ2 with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn t => ?_⟩
  have hn1 : n ≥ N₁ := le_trans (le_max_left N₁ N₂) hn
  have hn2 : n ≥ N₂ := le_trans (le_max_right N₁ N₂) hn
  have hW_std := hasW1Bound_affine (z := z n) (hσ n) (hW n)
  have hY_le : ∀ s, |(μ₂ n).probEvent (fun ω => (Y n ω - z n) / σ n ≤ s) - Φ s| ≤ δ / 2 :=
    fun s => le_of_lt (hN₂ n hn2 s)
  have hK := kolmogorov_le_sqrt_w1 hL (div_nonneg (hW0 n) (le_of_lt (hσ n))) hΦ_lip hY_le hW_std t
  have hprod : L_Φ * (W n / σ n) < (δ / 4) ^ 2 := by
    have hlt := hN₁ n hn1
    have hmul := mul_lt_mul_of_pos_left hlt hL
    rwa [mul_div_cancel₀ _ (ne_of_gt hL)] at hmul
  have hsqrt : Real.sqrt (L_Φ * (W n / σ n)) < δ / 4 := by
    have hnn : 0 ≤ L_Φ * (W n / σ n) := mul_nonneg (le_of_lt hL) (div_nonneg (hW0 n) (le_of_lt (hσ n)))
    calc
      Real.sqrt (L_Φ * (W n / σ n)) < Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_lt_sqrt hnn hprod
      _ = δ / 4 := Real.sqrt_sq (by linarith)
  linarith

/-- Symmetric `1/Δ`-Lipschitz interval tent equal to `1` on `[a, b]` and `0` outside
`[a - Δ, b + Δ]`. -/
noncomputable def intervalTent (a b Δ x : ℝ) : ℝ :=
  min (ramp b Δ x) (ramp (-a) Δ (-x))

lemma intervalTent_nonneg (a b Δ x : ℝ) : 0 ≤ intervalTent a b Δ x :=
  le_min (ramp_nonneg _ _ _) (ramp_nonneg _ _ _)

lemma intervalTent_le_one (a b Δ x : ℝ) : intervalTent a b Δ x ≤ 1 :=
  le_trans (min_le_left _ _) (ramp_le_one _ _ _)

lemma intervalTent_eq_one_of_mem {a b Δ x : ℝ} (hΔ : 0 < Δ) (ha : a ≤ x) (hb : x ≤ b) :
    intervalTent a b Δ x = 1 := by
  unfold intervalTent
  rw [ramp_eq_one_of_le hΔ hb, ramp_eq_one_of_le hΔ (by linarith), min_self]

lemma intervalTent_eq_zero_of_outside {a b Δ x : ℝ} (hΔ : 0 < Δ)
    (hout : x ≤ a - Δ ∨ b + Δ ≤ x) : intervalTent a b Δ x = 0 := by
  unfold intervalTent
  rcases hout with hlo | hhi
  · rw [ramp_eq_zero_of_ge hΔ (by linarith : -a + Δ ≤ -x), min_eq_right (ramp_nonneg _ _ _)]
  · rw [ramp_eq_zero_of_ge hΔ hhi, min_eq_left (ramp_nonneg _ _ _)]

lemma isOneLip_mul_intervalTent {a b Δ : ℝ} (hΔ : 0 < Δ) :
    FinProb.IsOneLip (fun x => Δ * intervalTent a b Δ x) := by
  intro x y
  dsimp only [intervalTent]
  have hL1 := isOneLip_mul_ramp (t := b) hΔ x y
  have hL2 := isOneLip_mul_ramp (t := -a) hΔ (-x) (-y)
  have hneg : |-x - -y| = |x - y| := by rw [show -x - -y = -(x - y) by ring, abs_neg]
  rw [hneg] at hL2
  have hmul_min : ∀ u v : ℝ, Δ * min u v = min (Δ * u) (Δ * v) := fun u v =>
    mul_min_of_nonneg u v (le_of_lt hΔ)
  rw [hmul_min, hmul_min]
  -- |min u₁ v₁ - min u₂ v₂| ≤ max |u₁ - u₂| |v₁ - v₂|
  have hmin_lip : ∀ u₁ v₁ u₂ v₂ : ℝ, |min u₁ v₁ - min u₂ v₂| ≤ max |u₁ - u₂| |v₁ - v₂| := by
    intro u₁ v₁ u₂ v₂
    have hu := abs_le.mp (le_max_left |u₁ - u₂| |v₁ - v₂|)
    have hv := abs_le.mp (le_max_right |u₁ - u₂| |v₁ - v₂|)
    rcases le_total u₁ v₁ with h1 | h1 <;> rcases le_total u₂ v₂ with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact le_max_left _ _
    · rw [min_eq_left h1, min_eq_right h2, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h1, min_eq_left h2, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h1, min_eq_right h2]; exact le_max_right _ _
  exact le_trans (hmin_lip _ _ _ _) (max_le hL1 hL2)

/-- **All-order anti-concentration interval transfer (Corollaries 1.1(b) & 1.3(a))**:
Enlarging `[a, b]` by `Δ > 0` on both ends gives
`P(a ≤ X ≤ b) ≤ P(a - Δ ≤ Y ≤ b + Δ) + W / Δ`. -/
theorem anticoncentration_transfer_of_w1
    {μ₁ : FinProb Ω₁} {X : Ω₁ → ℝ} {μ₂ : FinProb Ω₂} {Y : Ω₂ → ℝ}
    {W a b Δ : ℝ} (hΔ : 0 < Δ) (hW : HasW1Bound μ₁ X μ₂ Y W) :
    μ₁.probEvent (fun ω₁ => a ≤ X ω₁ ∧ X ω₁ ≤ b) ≤
      μ₂.probEvent (fun ω₂ => a - Δ ≤ Y ω₂ ∧ Y ω₂ ≤ b + Δ) + W / Δ := by
  have h1 : μ₁.probEvent (fun ω₁ => a ≤ X ω₁ ∧ X ω₁ ≤ b) ≤
      μ₁.expect (fun ω₁ => intervalTent a b Δ (X ω₁)) := by
    unfold FinProb.probEvent FinProb.expect
    refine Finset.sum_le_sum fun ω₁ _ => ?_
    dsimp only
    by_cases hx : a ≤ X ω₁ ∧ X ω₁ ≤ b
    · rw [ite_eq_left hx, intervalTent_eq_one_of_mem hΔ hx.1 hx.2, mul_one]
    · rw [ite_eq_right hx]
      exact mul_nonneg (μ₁.nonneg ω₁) (intervalTent_nonneg _ _ _ _)
  have h2 : μ₂.expect (fun ω₂ => intervalTent a b Δ (Y ω₂)) ≤
      μ₂.probEvent (fun ω₂ => a - Δ ≤ Y ω₂ ∧ Y ω₂ ≤ b + Δ) := by
    unfold FinProb.probEvent FinProb.expect
    refine Finset.sum_le_sum fun ω₂ _ => ?_
    dsimp only
    by_cases hy : a - Δ ≤ Y ω₂ ∧ Y ω₂ ≤ b + Δ
    · rw [ite_eq_left hy]
      nlinarith [μ₂.nonneg ω₂, intervalTent_le_one a b Δ (Y ω₂)]
    · rw [ite_eq_right hy]
      have hout : Y ω₂ ≤ a - Δ ∨ b + Δ ≤ Y ω₂ := by
        by_contra hcon; push Not at hcon
        exact hy ⟨le_of_lt hcon.1, le_of_lt hcon.2⟩
      rw [intervalTent_eq_zero_of_outside hΔ hout, mul_zero]
  have hlip := hW (fun x => Δ * intervalTent a b Δ x) (isOneLip_mul_intervalTent hΔ)
  rw [μ₁.expect_const_mul, μ₂.expect_const_mul, ← mul_sub, abs_mul, abs_of_pos hΔ] at hlip
  have hdiff : |μ₁.expect (fun ω₁ => intervalTent a b Δ (X ω₁)) -
      μ₂.expect (fun ω₂ => intervalTent a b Δ (Y ω₂))| ≤ W / Δ := by
    rw [le_div_iff₀' hΔ]; exact hlip
  linarith [(abs_le.mp hdiff).2]

/-- **All-order concentration tail transfer (Corollaries 1.1(b) & 1.3(a))**:
`P(|X - z| > R + Δ) ≤ P(|Y - z| > R) + W / Δ` for any `R ≥ 0`, `Δ > 0`. -/
theorem concentration_transfer_of_w1
    {μ₁ : FinProb Ω₁} {X : Ω₁ → ℝ} {μ₂ : FinProb Ω₂} {Y : Ω₂ → ℝ}
    {W z R Δ : ℝ} (hΔ : 0 < Δ) (hW : HasW1Bound μ₁ X μ₂ Y W) :
    μ₁.probEvent (fun ω₁ => R + Δ < |X ω₁ - z|) ≤
      μ₂.probEvent (fun ω₂ => R < |Y ω₂ - z|) + W / Δ := by
  have hsym : HasW1Bound μ₂ Y μ₁ X W := fun φ hφ => by rw [abs_sub_comm]; exact hW φ hφ
  have h := anticoncentration_transfer_of_w1 (a := z - R) (b := z + R) hΔ hsym
  have hA : μ₂.probEvent (fun ω₂ => z - R ≤ Y ω₂ ∧ Y ω₂ ≤ z + R) =
      1 - μ₂.probEvent (fun ω₂ => R < |Y ω₂ - z|) := by
    rw [← μ₂.probEvent_compl (fun ω₂ => R < |Y ω₂ - z|)]
    unfold FinProb.probEvent
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have hiff : (z - R ≤ Y ω₂ ∧ Y ω₂ ≤ z + R) ↔ ¬ (R < |Y ω₂ - z|) := by
      rw [not_lt, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hp : R < |Y ω₂ - z|
    · have hn : ¬ (z - R ≤ Y ω₂ ∧ Y ω₂ ≤ z + R) := fun hc => (hiff.mp hc) hp
      rw [ite_eq_right hn, ite_eq_right (not_not.mpr hp)]
    · have hc : z - R ≤ Y ω₂ ∧ Y ω₂ ≤ z + R := hiff.mpr hp
      rw [ite_eq_left hc, ite_eq_left hp]
  have hB : μ₁.probEvent (fun ω₁ => z - R - Δ ≤ X ω₁ ∧ X ω₁ ≤ z + R + Δ) =
      1 - μ₁.probEvent (fun ω₁ => R + Δ < |X ω₁ - z|) := by
    rw [← μ₁.probEvent_compl (fun ω₁ => R + Δ < |X ω₁ - z|)]
    unfold FinProb.probEvent
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have hiff : (z - R - Δ ≤ X ω₁ ∧ X ω₁ ≤ z + R + Δ) ↔ ¬ (R + Δ < |X ω₁ - z|) := by
      rw [not_lt, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hp : R + Δ < |X ω₁ - z|
    · have hn : ¬ (z - R - Δ ≤ X ω₁ ∧ X ω₁ ≤ z + R + Δ) := fun hc => (hiff.mp hc) hp
      rw [ite_eq_right hn, ite_eq_right (not_not.mpr hp)]
    · have hc : z - R - Δ ≤ X ω₁ ∧ X ω₁ ≤ z + R + Δ := hiff.mpr hp
      rw [ite_eq_left hc, ite_eq_left hp]
  rw [hA, hB] at h
  linarith

end W1Transfers

/-! ## Section 2: Exact Exponent Margins for Corollaries 1.1–1.3 -/

section ExponentMargins

/-- Corollary 1.1(b): along every order `n`, `β_n = max(x_n, 1 - x_n) / 2 ≥ 1 / 4`. -/
theorem interior_beta_ge_quarter (x : ℝ) :
    (1 / 4 : ℝ) ≤ max x (1 - x) / 2 := by
  have h1 : x ≤ max x (1 - x) := le_max_left _ _
  have h2 : 1 - x ≤ max x (1 - x) := le_max_right _ _
  linarith

/-- Corollary 1.3(a) (`verify_chi_gnd.py` line 538):
For all `x ≤ 1` and `h ≤ 1 / 2`,
`ϖ = max(min(x, 2 - 2h - x), 1 - 2h - x) / 2 ≥ (1 - 2h) / 4`. -/
theorem sublinear_varpi_ge {x h : ℝ} (hx1 : x ≤ 1) (hh : h ≤ 1 / 2) :
    (1 - 2 * h) / 4 ≤ max (min x (2 - 2 * h - x)) (1 - 2 * h - x) / 2 := by
  by_cases hx : x ≤ (1 - 2 * h) / 2
  · have h2 : 1 - 2 * h - x ≤ max (min x (2 - 2 * h - x)) (1 - 2 * h - x) := le_max_right _ _
    linarith
  · push Not at hx
    have h1 : min x (2 - 2 * h - x) ≤ max (min x (2 - 2 * h - x)) (1 - 2 * h - x) := le_max_left _ _
    have hmin : (1 - 2 * h) / 2 ≤ min x (2 - 2 * h - x) :=
      le_min (le_of_lt hx) (by linarith)
    linarith

/-- Corollary 1.3(c) (`verify_chi_gnd.py` line 540):
For every fixed `C > 140`, the sublinear exponent margin `C / 16 - 15 / 4` strictly exceeds `5`. -/
theorem sublinear_C140_cutoff {C : ℝ} (hC : 140 < C) :
    5 < C / 16 - 15 / 4 := by
  linarith

/-- Jammed-phase strict exponent margins (Theorem 2(b), Section 6):
For `0 < x < 3 / 10`, both `3 * x < 1` and `x < (1 - x) / 2`. -/
theorem jammed_exponent_margins {x : ℝ} (hx1 : x < 3 / 10) :
    3 * x < 1 ∧ x < (1 - x) / 2 := by
  constructor <;> linarith

end ExponentMargins

/-! ## Section 3: Integer Total-Variation Transfer (`U8`: `α(R)` vs `α(P)`) -/

section IntegerTVTransfer

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]

lemma probEvent_pushforward {Ω : Type*} [Fintype Ω] {N : ℕ}
    (μ : FinProb Ω) (Z : Ω → Fin (N + 1)) (A : Fin (N + 1) → Prop) [DecidablePred A] :
    (μ.pushforward Z).probEvent A = μ.probEvent (fun ω => A (Z ω)) := by
  unfold FinProb.probEvent FinProb.pushforward
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := Z)
    (f := fun ω => if A (Z ω) then μ.pmf ω else 0) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : A k
  · rw [ite_eq_left hk]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hZk : Z ω = k := (Finset.mem_filter.mp hω).2
    simp [hZk, hk]
  · rw [ite_eq_right hk]
    symm
    refine Finset.sum_eq_zero fun ω hω => ?_
    have hZk : Z ω = k := (Finset.mem_filter.mp hω).2
    simp [hZk, hk]

/-- **Integer TV event transfer (`U8`, Theorem 1(d))**:
For integer-valued variables `X, Y : Ω → Fin (N + 1)` under any coupling `γ` and ANY predicate
`A : Fin (N + 1) → Prop`, `|P(A(X)) - P(A(Y))| ≤ E_γ[|X - Y|]`. -/
theorem int_event_transfer_of_coupling {N : ℕ}
    {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂} {γ : FinProb (Ω₁ × Ω₂)}
    (hγ : FinProb.IsCoupling μ₁ μ₂ γ)
    (X : Ω₁ → Fin (N + 1)) (Y : Ω₂ → Fin (N + 1))
    (A : Fin (N + 1) → Prop) [DecidablePred A] :
    |μ₁.probEvent (fun ω₁ => A (X ω₁)) - μ₂.probEvent (fun ω₂ => A (Y ω₂))| ≤
      γ.expect (fun p => |((X p.1 : ℕ) : ℝ) - ((Y p.2 : ℕ) : ℝ)|) := by
  rw [← probEvent_pushforward μ₁ X A, ← probEvent_pushforward μ₂ Y A]
  exact le_trans (FinProb.abs_probEvent_sub_le_dTV _ _ A) (FinProb.dTV_le_w1_of_int hγ X Y)

/-- High-probability event transfer for integer-valued variables (`α(R)` vs `α(P)`):
if `P(A(Y)) ≥ 1 - δ` and `E_γ[|X - Y|] ≤ ε`, then `P(A(X)) ≥ 1 - (δ + ε)`. -/
theorem int_whp_transfer_of_coupling {N : ℕ}
    {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂} {γ : FinProb (Ω₁ × Ω₂)}
    (hγ : FinProb.IsCoupling μ₁ μ₂ γ)
    (X : Ω₁ → Fin (N + 1)) (Y : Ω₂ → Fin (N + 1))
    (A : Fin (N + 1) → Prop) [DecidablePred A] {δ ε : ℝ}
    (hY : 1 - δ ≤ μ₂.probEvent (fun ω₂ => A (Y ω₂)))
    (hW : γ.expect (fun p => |((X p.1 : ℕ) : ℝ) - ((Y p.2 : ℕ) : ℝ)|) ≤ ε) :
    1 - (δ + ε) ≤ μ₁.probEvent (fun ω₁ => A (X ω₁)) := by
  have htv := int_event_transfer_of_coupling hγ X Y A
  linarith [(abs_le.mp htv).1]

end IntegerTVTransfer

/-! ## Section 4: Monotone Sandwich High-Probability Transfers (`U5`, Corollary 1.4 & Theorem 3(b)) -/

section SandwichTransfers

variable {Ω : Type*} [Fintype Ω]

/-- **List-chromatic gap sandwich transfer (`U5`, Corollary 1.4(b))**:
Given a coupling probability space `γ` on graph triples `(G⁻, R, G⁺)` and monotone graph
invariants `χ ≤ ch`, if `G⁻ ⊆ R ⊆ G⁺` fails with prob `≤ δ_sand`, `ch(G⁺) - χ(G⁺) > g` fails
with prob `≤ δ_gap`, and `χ(G⁺) - χ(G⁻) > w` fails with prob `≤ δ_win`, then
`P(0 ≤ ch(R) - χ(R) ∧ ch(R) - χ(R) ≤ g + w) ≥ 1 - (δ_sand + δ_gap + δ_win)`. -/
theorem list_gap_sandwich_transfer {n : ℕ} (γ : FinProb Ω)
    (G_minus R G_plus : Ω → Finset (Sym2 (Fin n)))
    (chi ch : Finset (Sym2 (Fin n)) → ℝ)
    (hchi_mono : ∀ G₁ G₂, G₁ ⊆ G₂ → chi G₁ ≤ chi G₂)
    (hch_mono : ∀ G₁ G₂, G₁ ⊆ G₂ → ch G₁ ≤ ch G₂)
    (hchi_le_ch : ∀ G, chi G ≤ ch G)
    {g w δ_sand δ_gap δ_win : ℝ}
    (hsand : γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω)) ≤ δ_sand)
    (hgap : γ.probEvent (fun ω => g < ch (G_plus ω) - chi (G_plus ω)) ≤ δ_gap)
    (hwin : γ.probEvent (fun ω => w < chi (G_plus ω) - chi (G_minus ω)) ≤ δ_win) :
    1 - (δ_sand + δ_gap + δ_win) ≤
      γ.probEvent (fun ω => 0 ≤ ch (R ω) - chi (R ω) ∧ ch (R ω) - chi (R ω) ≤ g + w) := by
  have hbad : γ.probEvent (fun ω => ¬ (0 ≤ ch (R ω) - chi (R ω) ∧ ch (R ω) - chi (R ω) ≤ g + w)) ≤
      δ_sand + δ_gap + δ_win := by
    have himp : ∀ ω, ¬ (0 ≤ ch (R ω) - chi (R ω) ∧ ch (R ω) - chi (R ω) ≤ g + w) →
        (¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω) ∨
         (g < ch (G_plus ω) - chi (G_plus ω) ∨ w < chi (G_plus ω) - chi (G_minus ω))) := by
      intro ω hfail
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨⟨h1, h2⟩, hg, hw⟩
      have hch_le : ch (R ω) ≤ ch (G_plus ω) := hch_mono _ _ h2
      have hchi_ge : chi (G_minus ω) ≤ chi (R ω) := hchi_mono _ _ h1
      have h0 : 0 ≤ ch (R ω) - chi (R ω) := by linarith [hchi_le_ch (R ω)]
      have hle : ch (R ω) - chi (R ω) ≤ g + w := by linarith
      exact hfail ⟨h0, hle⟩
    calc
      γ.probEvent (fun ω => ¬ (0 ≤ ch (R ω) - chi (R ω) ∧ ch (R ω) - chi (R ω) ≤ g + w))
          ≤ γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω) ∨
              (g < ch (G_plus ω) - chi (G_plus ω) ∨ w < chi (G_plus ω) - chi (G_minus ω))) :=
        γ.probEvent_mono himp
      _ ≤ γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω)) +
          γ.probEvent (fun ω => g < ch (G_plus ω) - chi (G_plus ω) ∨
            w < chi (G_plus ω) - chi (G_minus ω)) :=
        γ.probEvent_union_le _ _
      _ ≤ γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω)) +
          (γ.probEvent (fun ω => g < ch (G_plus ω) - chi (G_plus ω)) +
           γ.probEvent (fun ω => w < chi (G_plus ω) - chi (G_minus ω))) := by
        linarith [γ.probEvent_union_le
          (fun ω => g < ch (G_plus ω) - chi (G_plus ω))
          (fun ω => w < chi (G_plus ω) - chi (G_minus ω))]
      _ ≤ δ_sand + δ_gap + δ_win := by linarith
  have hcompl := γ.probEvent_compl
    (fun ω => 0 ≤ ch (R ω) - chi (R ω) ∧ ch (R ω) - chi (R ω) ≤ g + w)
  linarith

/-- **Correspondence-chromatic ratio sandwich transfer (`U5`, Corollary 1.4(a))**:
If `R ⊆ G⁺` fails with prob `≤ δ_sand`, `χ_DP(G⁺) > C₁ * S` fails with prob `≤ δ₁`, and
`χ(R) < C₂ * S` fails with prob `≤ δ₂` (with `C₁ ≥ 0, C₂ > 0`), then
`P(χ_DP(R) ≤ (C₁ / C₂) * χ(R)) ≥ 1 - (δ_sand + δ₁ + δ₂)`. -/
theorem dp_ratio_sandwich_transfer {n : ℕ} (γ : FinProb Ω)
    (R G_plus : Ω → Finset (Sym2 (Fin n)))
    (chi chi_DP : Finset (Sym2 (Fin n)) → ℝ)
    (hDP_mono : ∀ G₁ G₂, G₁ ⊆ G₂ → chi_DP G₁ ≤ chi_DP G₂)
    {C₁ C₂ S δ_sand δ₁ δ₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hsand : γ.probEvent (fun ω => ¬ (R ω ⊆ G_plus ω)) ≤ δ_sand)
    (hup : γ.probEvent (fun ω => C₁ * S < chi_DP (G_plus ω)) ≤ δ₁)
    (hlo : γ.probEvent (fun ω => chi (R ω) < C₂ * S) ≤ δ₂) :
    1 - (δ_sand + δ₁ + δ₂) ≤
      γ.probEvent (fun ω => chi_DP (R ω) ≤ (C₁ / C₂) * chi (R ω)) := by
  have hbad : γ.probEvent (fun ω => ¬ (chi_DP (R ω) ≤ (C₁ / C₂) * chi (R ω))) ≤
      δ_sand + δ₁ + δ₂ := by
    have himp : ∀ ω, ¬ (chi_DP (R ω) ≤ (C₁ / C₂) * chi (R ω)) →
        (¬ (R ω ⊆ G_plus ω) ∨ (C₁ * S < chi_DP (G_plus ω) ∨ chi (R ω) < C₂ * S)) := by
      intro ω hfail
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨hsub, h1, h2⟩
      have hDP_le : chi_DP (R ω) ≤ C₁ * S := le_trans (hDP_mono _ _ hsub) h1
      have hmul : (C₁ / C₂) * (C₂ * S) ≤ (C₁ / C₂) * chi (R ω) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hC₁ (le_of_lt hC₂))
      have hcancel : (C₁ / C₂) * (C₂ * S) = C₁ * S := by field_simp [ne_of_gt hC₂]
      exact hfail (by linarith)
    calc
      γ.probEvent (fun ω => ¬ (chi_DP (R ω) ≤ (C₁ / C₂) * chi (R ω)))
          ≤ γ.probEvent (fun ω => ¬ (R ω ⊆ G_plus ω) ∨
              (C₁ * S < chi_DP (G_plus ω) ∨ chi (R ω) < C₂ * S)) :=
        γ.probEvent_mono himp
      _ ≤ γ.probEvent (fun ω => ¬ (R ω ⊆ G_plus ω)) +
          γ.probEvent (fun ω => C₁ * S < chi_DP (G_plus ω) ∨ chi (R ω) < C₂ * S) :=
        γ.probEvent_union_le _ _
      _ ≤ γ.probEvent (fun ω => ¬ (R ω ⊆ G_plus ω)) +
          (γ.probEvent (fun ω => C₁ * S < chi_DP (G_plus ω)) +
           γ.probEvent (fun ω => chi (R ω) < C₂ * S)) := by
        linarith [γ.probEvent_union_le
          (fun ω => C₁ * S < chi_DP (G_plus ω))
          (fun ω => chi (R ω) < C₂ * S)]
      _ ≤ δ_sand + δ₁ + δ₂ := by linarith
  have hcompl := γ.probEvent_compl (fun ω => chi_DP (R ω) ≤ (C₁ / C₂) * chi (R ω))
  linarith

/-- Concrete `(200 + ε)` constant verification for Corollary 1.4(a):
for `λ > 0` and `0 < ε < 100`, taking `C₁ = (100 + ε / 4) * λ` and `C₂ = (1 / 2 - ε / 1600) * λ`
yields `C₁ / C₂ ≤ 200 + ε`. -/
theorem dp_200_ratio_const {lam ε : ℝ} (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε < 100) :
    ((100 + ε / 4) * lam) / ((1 / 2 - ε / 1600) * lam) ≤ 200 + ε := by
  rw [mul_div_mul_right _ _ (ne_of_gt hlam)]
  have hden : 0 < 1 / 2 - ε / 1600 := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

/-- **Sublinear concentration-window sandwich transfer (Theorem 3(b))**:
If `G⁻ ⊆ R ⊆ G⁺` fails with prob `≤ δ_sand`, `χ(G⁺) - χ(G⁻) > w` fails with prob `≤ δ_w`, and
`χ(G⁻) ∉ [a, b]` fails with prob `≤ δ_c`, then `P(a ≤ χ(R) ∧ χ(R) ≤ b + w) ≥ 1 - (δ_sand + δ_w + δ_c)`. -/
theorem window_sandwich_transfer {n : ℕ} (γ : FinProb Ω)
    (G_minus R G_plus : Ω → Finset (Sym2 (Fin n)))
    (chi : Finset (Sym2 (Fin n)) → ℝ)
    (hchi_mono : ∀ G₁ G₂, G₁ ⊆ G₂ → chi G₁ ≤ chi G₂)
    {a b w δ_sand δ_w δ_c : ℝ}
    (hsand : γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω)) ≤ δ_sand)
    (hwin : γ.probEvent (fun ω => w < chi (G_plus ω) - chi (G_minus ω)) ≤ δ_w)
    (hconc : γ.probEvent (fun ω => ¬ (a ≤ chi (G_minus ω) ∧ chi (G_minus ω) ≤ b)) ≤ δ_c) :
    1 - (δ_sand + δ_w + δ_c) ≤
      γ.probEvent (fun ω => a ≤ chi (R ω) ∧ chi (R ω) ≤ b + w) := by
  have hbad : γ.probEvent (fun ω => ¬ (a ≤ chi (R ω) ∧ chi (R ω) ≤ b + w)) ≤
      δ_sand + δ_w + δ_c := by
    have himp : ∀ ω, ¬ (a ≤ chi (R ω) ∧ chi (R ω) ≤ b + w) →
        (¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω) ∨
         (w < chi (G_plus ω) - chi (G_minus ω) ∨ ¬ (a ≤ chi (G_minus ω) ∧ chi (G_minus ω) ≤ b))) := by
      intro ω hfail
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨⟨h1, h2⟩, hw, ha, hb⟩
      have hlo : a ≤ chi (R ω) := le_trans ha (hchi_mono _ _ h1)
      have hhi : chi (R ω) ≤ b + w := by linarith [hchi_mono _ _ h2]
      exact hfail ⟨hlo, hhi⟩
    calc
      γ.probEvent (fun ω => ¬ (a ≤ chi (R ω) ∧ chi (R ω) ≤ b + w))
          ≤ γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω) ∨
              (w < chi (G_plus ω) - chi (G_minus ω) ∨ ¬ (a ≤ chi (G_minus ω) ∧ chi (G_minus ω) ≤ b))) :=
        γ.probEvent_mono himp
      _ ≤ γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω)) +
          γ.probEvent (fun ω => w < chi (G_plus ω) - chi (G_minus ω) ∨
            ¬ (a ≤ chi (G_minus ω) ∧ chi (G_minus ω) ≤ b)) :=
        γ.probEvent_union_le _ _
      _ ≤ γ.probEvent (fun ω => ¬ (G_minus ω ⊆ R ω ∧ R ω ⊆ G_plus ω)) +
          (γ.probEvent (fun ω => w < chi (G_plus ω) - chi (G_minus ω)) +
           γ.probEvent (fun ω => ¬ (a ≤ chi (G_minus ω) ∧ chi (G_minus ω) ≤ b))) := by
        linarith [γ.probEvent_union_le
          (fun ω => w < chi (G_plus ω) - chi (G_minus ω))
          (fun ω => ¬ (a ≤ chi (G_minus ω) ∧ chi (G_minus ω) ≤ b))]
      _ ≤ δ_sand + δ_w + δ_c := by linarith
  have hcompl := γ.probEvent_compl (fun ω => a ≤ chi (R ω) ∧ chi (R ω) ≤ b + w)
  linarith

end SandwichTransfers

end ChiGnd
