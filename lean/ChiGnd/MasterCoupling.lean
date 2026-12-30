module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic

/-!
# Master Coupling, Kantorovich-Rubinstein Duality, and Certificate Bounds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Companion Lean 4.37.0 formalization for *The Chromatic Number of Dense Random Regular Graphs*
(Sections 1-3: Theorem 1(a)-(b), Lemma 2.3, and Section 2.3).

## Contents
1. **Finite probability spaces & moments (`FinProb`)**: expectation, variance, standard
   deviation, $L^2$ coupling distance, Cauchy-Schwarz and Minkowski inequalities,
   standard-deviation stability `|sd(X) - sd(Y)| ≤ E[(X - Y)^2]^(1/2)`, and conditional
   variance contraction `Var(E[X | e]) ≤ E[(X - M)^2]` (Eq. (1.5)).
2. **Wasserstein-1 (`W1`) and Total Variation (`dTV`)**: 1-Lipschitz coupling transfer,
   exact discrete Kantorovich-Rubinstein duality on `Fin (N + 1)` (`W1 = ∑ |CDF_p - CDF_q|`,
   attained by an explicit `±1`-step 1-Lipschitz test function), integer bound `dTV ≤ W1`,
   and triangle inequalities for reference-density shifts `p_0 = p + O(1/n)`.
3. **Sparse-certificate first and mixed second differences (Theorem 1(a))**:
   support characterization of `∂_e f` and `∂_{eh} f` inside `W(X) ∪ W(X + e)`,
   quantitative `A_1(φ ∘ f) ≤ w` and `A_2(φ ∘ f) ≤ 2(8 w δ / n + 4 w^2 / n^2)` bounds,
   initial-interval certificate comparison `|f(R) - f(X_0)| ≤ |D_+ ∩ W(R)| + |D_- ∩ W(X_0)|`,
   and square-test difference bounds for standard-deviation interpolation.
4. **Sequential switching kernel induction & unmasking (Lemma 2.3 & Section 2.3)**:
   one-step and `M`-step Markov kernel pushforward density induction `(T_i ν_{i-1})`,
   exact per-pair and product unmasking identity `Pr(Y = y) * (p / q)^(u - y) = Pr(R = u)`,
   and the six-pair deletion-before-addition telescope gap `u - v ∈ {1, 2, 3}`.
-/

@[expose] public section

namespace ChiGnd

open Finset BigOperators

/-! ## Section 1: Finite Probability Spaces, Moments, and SD Stability -/

/-- A probability distribution on a finite sample space `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  pmf : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ pmf ω
  sum_eq_one : ∑ ω, pmf ω = 1

namespace FinProb

variable {Ω Ω₁ Ω₂ α ι : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

/-- Expectation of a real random variable under `μ`. -/
def expect (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω, μ.pmf ω * X ω

/-- Probability of a decidable event `P` under `μ`. -/
def probEvent (μ : FinProb Ω) (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ∑ ω, if P ω then μ.pmf ω else 0

/-- Variance `Var_μ(X) = E_μ[(X - E_μ X)^2]`. -/
def variance (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  μ.expect (fun ω => (X ω - μ.expect X) ^ 2)

/-- Standard deviation `sd_μ(X) = sqrt(Var_μ(X))`. -/
noncomputable def sd (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  Real.sqrt (μ.variance X)

/-- $L^2$ norm `‖X‖_2 = sqrt(E_μ[X^2])`. -/
noncomputable def l2Norm (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  Real.sqrt (μ.expect (fun ω => (X ω) ^ 2))

/-- $L^2$ distance between two random variables on the same finite probability space. -/
noncomputable def l2Dist (μ : FinProb Ω) (X Y : Ω → ℝ) : ℝ :=
  μ.l2Norm (fun ω => X ω - Y ω)

lemma expect_const (μ : FinProb Ω) (c : ℝ) : μ.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, μ.sum_eq_one]

lemma expect_add (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω + Y ω) = μ.expect X + μ.expect Y := by
  simp [expect, mul_add, Finset.sum_add_distrib]

lemma expect_sub (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω - Y ω) = μ.expect X - μ.expect Y := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

lemma expect_const_mul (μ : FinProb Ω) (c : ℝ) (X : Ω → ℝ) :
    μ.expect (fun ω => c * X ω) = c * μ.expect X := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma expect_nonneg (μ : FinProb Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ μ.expect X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hX ω)

lemma expect_mono (μ : FinProb Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    μ.expect X ≤ μ.expect Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

lemma abs_expect_le_expect_abs (μ : FinProb Ω) (X : Ω → ℝ) :
    |μ.expect X| ≤ μ.expect (fun ω => |X ω|) := by
  calc
    |μ.expect X| = |∑ ω, μ.pmf ω * X ω| := rfl
    _ ≤ ∑ ω, |μ.pmf ω * X ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, μ.pmf ω * |X ω| := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [abs_mul, abs_of_nonneg (μ.nonneg ω)]

lemma probEvent_nonneg (μ : FinProb Ω) (P : Ω → Prop) [DecidablePred P] :
    0 ≤ μ.probEvent P :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact μ.nonneg ω; exact le_rfl]

lemma probEvent_le_one (μ : FinProb Ω) (P : Ω → Prop) [DecidablePred P] :
    μ.probEvent P ≤ 1 := by
  calc
    μ.probEvent P ≤ ∑ ω, μ.pmf ω := Finset.sum_le_sum fun ω _ => by
      split_ifs <;> [exact le_rfl; exact μ.nonneg ω]
    _ = 1 := μ.sum_eq_one

lemma probEvent_compl (μ : FinProb Ω) (P : Ω → Prop) [DecidablePred P] :
    μ.probEvent (fun ω => ¬ P ω) = 1 - μ.probEvent P := by
  have hsum : μ.probEvent P + μ.probEvent (fun ω => ¬ P ω) = 1 := by
    rw [probEvent, probEvent, ← Finset.sum_add_distrib, ← μ.sum_eq_one]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : P ω <;> simp [h]
  linarith

lemma probEvent_mono (μ : FinProb Ω) {P Q : Ω → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, P ω → Q ω) : μ.probEvent P ≤ μ.probEvent Q := by
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hP : P ω
  · simp [hP, h ω hP]
  · by_cases hQ : Q ω <;> simp [hP, hQ, μ.nonneg ω]

lemma probEvent_union_le (μ : FinProb Ω) (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.probEvent (fun ω => P ω ∨ Q ω) ≤ μ.probEvent P + μ.probEvent Q := by
  rw [probEvent, probEvent, probEvent, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ, μ.nonneg ω]

lemma variance_nonneg (μ : FinProb Ω) (X : Ω → ℝ) : 0 ≤ μ.variance X :=
  μ.expect_nonneg fun _ => sq_nonneg _

lemma expect_sq_nonneg (μ : FinProb Ω) (X : Ω → ℝ) : 0 ≤ μ.expect (fun ω => (X ω) ^ 2) :=
  μ.expect_nonneg fun _ => sq_nonneg _

/-- Exact bias-variance identity: `E[(X - z)^2] = Var(X) + (E[X] - z)^2`. -/
theorem expect_sub_sq_eq_variance_add (μ : FinProb Ω) (X : Ω → ℝ) (z : ℝ) :
    μ.expect (fun ω => (X ω - z) ^ 2) = μ.variance X + (μ.expect X - z) ^ 2 := by
  set m := μ.expect X
  have h0 : μ.expect (fun ω => X ω - m) = 0 := by
    rw [μ.expect_sub, μ.expect_const]; ring
  have hexp : ∀ ω, (X ω - z) ^ 2 = (X ω - m) ^ 2 + 2 * (m - z) * (X ω - m) + (m - z) ^ 2 := by
    intro ω; ring
  simp_rw [hexp]
  rw [μ.expect_add, μ.expect_add, μ.expect_const_mul, μ.expect_const, h0]
  unfold variance
  ring

/-- The variance minimizes `E[(X - z)^2]` over all `z ∈ ℝ`. -/
theorem variance_le_expect_sub_sq (μ : FinProb Ω) (X : Ω → ℝ) (z : ℝ) :
    μ.variance X ≤ μ.expect (fun ω => (X ω - z) ^ 2) := by
  rw [μ.expect_sub_sq_eq_variance_add X z]
  linarith [sq_nonneg (μ.expect X - z)]

/-- Cauchy-Schwarz inequality on a finite probability space. -/
theorem expect_mul_sq_le (μ : FinProb Ω) (X Y : Ω → ℝ) :
    (μ.expect (fun ω => X ω * Y ω)) ^ 2 ≤
      μ.expect (fun ω => (X ω) ^ 2) * μ.expect (fun ω => (Y ω) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun ω => Real.sqrt (μ.pmf ω) * X ω)
    (g := fun ω => Real.sqrt (μ.pmf ω) * Y ω)
  have hL : (∑ ω : Ω, (Real.sqrt (μ.pmf ω) * X ω) * (Real.sqrt (μ.pmf ω) * Y ω)) =
      μ.expect (fun ω => X ω * Y ω) := by
    unfold expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hsq : Real.sqrt (μ.pmf ω) * Real.sqrt (μ.pmf ω) = μ.pmf ω :=
      Real.mul_self_sqrt (μ.nonneg ω)
    calc
      (Real.sqrt (μ.pmf ω) * X ω) * (Real.sqrt (μ.pmf ω) * Y ω)
          = (Real.sqrt (μ.pmf ω) * Real.sqrt (μ.pmf ω)) * (X ω * Y ω) := by ring
      _ = μ.pmf ω * (X ω * Y ω) := by rw [hsq]
  have hR1 : (∑ ω : Ω, (Real.sqrt (μ.pmf ω) * X ω) ^ 2) = μ.expect (fun ω => (X ω) ^ 2) := by
    unfold expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (μ.nonneg ω)]
  have hR2 : (∑ ω : Ω, (Real.sqrt (μ.pmf ω) * Y ω) ^ 2) = μ.expect (fun ω => (Y ω) ^ 2) := by
    unfold expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (μ.nonneg ω)]
  rw [hL, hR1, hR2] at hcs
  exact hcs

/-- $L^1 \le L^2$ on a finite probability space. -/
theorem expect_abs_le_l2Norm (μ : FinProb Ω) (X : Ω → ℝ) :
    μ.expect (fun ω => |X ω|) ≤ μ.l2Norm X := by
  have hcs := μ.expect_mul_sq_le (fun ω => |X ω|) (fun _ => (1 : ℝ))
  have h1 : μ.expect (fun ω => |X ω| * (1 : ℝ)) = μ.expect (fun ω => |X ω|) := by
    simp [expect]
  have h2 : μ.expect (fun ω => |X ω| ^ 2) = μ.expect (fun ω => (X ω) ^ 2) := by
    simp [expect, sq_abs]
  have h3 : μ.expect (fun _ => (1 : ℝ) ^ 2) = 1 := by
    simpa using μ.expect_const (1 : ℝ)
  rw [h1, h2, h3, mul_one] at hcs
  unfold l2Norm
  exact Real.le_sqrt_of_sq_le hcs

/-- Triangle (Minkowski) inequality for the $L^2$ norm. -/
theorem l2Norm_add_le (μ : FinProb Ω) (X Y : Ω → ℝ) :
    μ.l2Norm (fun ω => X ω + Y ω) ≤ μ.l2Norm X + μ.l2Norm Y := by
  unfold l2Norm
  have hcs := μ.expect_mul_sq_le X Y
  have hXY_nonneg : 0 ≤ μ.expect (fun ω => (X ω) ^ 2) * μ.expect (fun ω => (Y ω) ^ 2) :=
    mul_nonneg (μ.expect_sq_nonneg X) (μ.expect_sq_nonneg Y)
  have hcross : μ.expect (fun ω => X ω * Y ω) ≤
      Real.sqrt (μ.expect (fun ω => (X ω) ^ 2)) * Real.sqrt (μ.expect (fun ω => (Y ω) ^ 2)) := by
    rw [← Real.sqrt_mul (μ.expect_sq_nonneg X)]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : μ.expect (fun ω => (X ω + Y ω) ^ 2) =
      μ.expect (fun ω => (X ω) ^ 2) + 2 * μ.expect (fun ω => X ω * Y ω) +
        μ.expect (fun ω => (Y ω) ^ 2) := by
    have hpt : ∀ ω, (X ω + Y ω) ^ 2 = (X ω) ^ 2 + 2 * (X ω * Y ω) + (Y ω) ^ 2 := fun ω => by ring
    simp_rw [hpt]
    rw [μ.expect_add, μ.expect_add, μ.expect_const_mul]
  have hrhs_nonneg : 0 ≤ Real.sqrt (μ.expect (fun ω => (X ω) ^ 2)) +
      Real.sqrt (μ.expect (fun ω => (Y ω) ^ 2)) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  rw [hexp]
  have hsq : (Real.sqrt (μ.expect (fun ω => (X ω) ^ 2)) +
      Real.sqrt (μ.expect (fun ω => (Y ω) ^ 2))) ^ 2 =
      μ.expect (fun ω => (X ω) ^ 2) +
        2 * (Real.sqrt (μ.expect (fun ω => (X ω) ^ 2)) *
          Real.sqrt (μ.expect (fun ω => (Y ω) ^ 2))) +
        μ.expect (fun ω => (Y ω) ^ 2) := by
    rw [add_sq, Real.sq_sqrt (μ.expect_sq_nonneg X), Real.sq_sqrt (μ.expect_sq_nonneg Y)]
    ring
  linarith

/-- **Standard-deviation stability inequality** (Theorem 1(a) / Section 3.1):
`|sd(X) - sd(Y)| ≤ (E[(X - Y)^2])^(1/2)` for any coupled `X, Y`. -/
theorem abs_sd_sub_sd_le_l2Dist (μ : FinProb Ω) (X Y : Ω → ℝ) :
    |μ.sd X - μ.sd Y| ≤ μ.l2Dist X Y := by
  have h_one_side : ∀ A B : Ω → ℝ, μ.sd A - μ.sd B ≤ μ.l2Dist A B := by
    intro A B
    have h1 : μ.sd A ≤ μ.l2Norm (fun ω => A ω - μ.expect B) :=
      Real.sqrt_le_sqrt (μ.variance_le_expect_sub_sq A (μ.expect B))
    have hsplit : (fun ω => A ω - μ.expect B) =
        (fun ω => (A ω - B ω) + (B ω - μ.expect B)) := by
      funext ω; ring
    have h2 : μ.l2Norm (fun ω => A ω - μ.expect B) ≤
        μ.l2Dist A B + μ.sd B := by
      rw [hsplit]
      simpa [l2Dist, sd, variance, l2Norm] using
        μ.l2Norm_add_le (fun ω => A ω - B ω) (fun ω => B ω - μ.expect B)
    linarith
  have hsym : μ.l2Dist Y X = μ.l2Dist X Y := by
    unfold l2Dist l2Norm
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [abs_le]
  constructor
  · linarith [h_one_side Y X, hsym]
  · exact h_one_side X Y

/-- Fiber mass `P(e = k)` for a finite discrete statistic `e : Ω → ι`. -/
def fiberMass [Fintype ι] [DecidableEq ι] (μ : FinProb Ω) (e : Ω → ι) (k : ι) : ℝ :=
  ∑ ω with e ω = k, μ.pmf ω

lemma fiberMass_nonneg [Fintype ι] [DecidableEq ι] (μ : FinProb Ω) (e : Ω → ι) (k : ι) :
    0 ≤ μ.fiberMass e k :=
  Finset.sum_nonneg fun ω _ => μ.nonneg ω

/-- Conditional expectation `E[X | e]` evaluated at sample point `ω`. -/
noncomputable def condExpect [Fintype ι] [DecidableEq ι]
    (μ : FinProb Ω) (e : Ω → ι) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if μ.fiberMass e (e ω) = 0 then 0
  else (∑ ω' with e ω' = e ω, μ.pmf ω' * X ω') / μ.fiberMass e (e ω)

/-- Law of total expectation: `E[E[X | e]] = E[X]`. -/
theorem expect_condExpect [Fintype ι] [DecidableEq ι]
    (μ : FinProb Ω) (e : Ω → ι) (X : Ω → ℝ) :
    μ.expect (μ.condExpect e X) = μ.expect X := by
  unfold expect
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
  symm
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ ω ∈ Finset.univ.filter (fun ω => e ω = k),
      μ.condExpect e X ω =
        if μ.fiberMass e k = 0 then 0
        else (∑ ω' with e ω' = k, μ.pmf ω' * X ω') / μ.fiberMass e k := by
    intro ω hω
    have hek : e ω = k := (Finset.mem_filter.mp hω).2
    simp [condExpect, hek]
  rw [Finset.sum_congr rfl (fun ω hω => by rw [hconst ω hω])]
  rw [← Finset.sum_mul]
  change μ.fiberMass e k * _ = _
  by_cases h0 : μ.fiberMass e k = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun ω hω => ?_
    have hpmf0 : μ.pmf ω = 0 := by
      have hle : μ.pmf ω ≤ μ.fiberMass e k := by
        unfold fiberMass
        exact Finset.single_le_sum (fun x _ => μ.nonneg x) hω
      linarith [μ.nonneg ω]
    simp [hpmf0]
  · simp only [h0, ↓reduceIte]
    exact mul_div_cancel₀ _ h0

/-- Conditional Jensen contraction in $L^2$: `E[(E[X | e])^2] ≤ E[X^2]`. -/
theorem expect_condExpect_sq_le [Fintype ι] [DecidableEq ι]
    (μ : FinProb Ω) (e : Ω → ι) (X : Ω → ℝ) :
    μ.expect (fun ω => (μ.condExpect e X ω) ^ 2) ≤ μ.expect (fun ω => (X ω) ^ 2) := by
  unfold expect
  have hLfib : ∑ k : ι, ∑ ω with e ω = k, μ.pmf ω * (μ.condExpect e X ω) ^ 2 =
      ∑ ω : Ω, μ.pmf ω * (μ.condExpect e X ω) ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (g := e) (t := Finset.univ)
      (f := fun ω => μ.pmf ω * (μ.condExpect e X ω) ^ 2) (fun _ _ => Finset.mem_univ _)
  have hRfib : ∑ k : ι, ∑ ω with e ω = k, μ.pmf ω * (X ω) ^ 2 =
      ∑ ω : Ω, μ.pmf ω * (X ω) ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (g := e) (t := Finset.univ)
      (f := fun ω => μ.pmf ω * (X ω) ^ 2) (fun _ _ => Finset.mem_univ _)
  dsimp only
  rw [← hLfib, ← hRfib]
  refine Finset.sum_le_sum fun k _ => ?_
  set S := Finset.univ.filter (fun ω => e ω = k)
  have hconst : ∀ ω ∈ S,
      (μ.condExpect e X ω) ^ 2 =
        (if μ.fiberMass e k = 0 then 0
        else (∑ ω' ∈ S, μ.pmf ω' * X ω') / μ.fiberMass e k) ^ 2 := by
    intro ω hω
    have hek : e ω = k := (Finset.mem_filter.mp hω).2
    simp [condExpect, hek, S]
  rw [Finset.sum_congr rfl (fun ω hω => by rw [hconst ω hω])]
  rw [← Finset.sum_mul]
  change μ.fiberMass e k * _ ≤ ∑ ω ∈ S, μ.pmf ω * (X ω) ^ 2
  by_cases h0 : μ.fiberMass e k = 0
  · simp only [h0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (sq_nonneg _)
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < μ.fiberMass e k := lt_of_le_of_ne (μ.fiberMass_nonneg e k) (Ne.symm h0)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := S)
      (f := fun ω => Real.sqrt (μ.pmf ω))
      (g := fun ω => Real.sqrt (μ.pmf ω) * X ω)
    have hL : ∑ ω ∈ S, Real.sqrt (μ.pmf ω) * (Real.sqrt (μ.pmf ω) * X ω) =
        ∑ ω ∈ S, μ.pmf ω * X ω := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (μ.nonneg ω)]
    have hR1 : ∑ ω ∈ S, (Real.sqrt (μ.pmf ω)) ^ 2 = μ.fiberMass e k := by
      unfold fiberMass
      refine Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (μ.nonneg ω)
    have hR2 : ∑ ω ∈ S, (Real.sqrt (μ.pmf ω) * X ω) ^ 2 = ∑ ω ∈ S, μ.pmf ω * (X ω) ^ 2 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (μ.nonneg ω)]
    rw [hL, hR1, hR2] at hcs
    rw [div_pow]
    have hdiv : μ.fiberMass e k * ((∑ ω ∈ S, μ.pmf ω * X ω) ^ 2 / (μ.fiberMass e k) ^ 2) =
        (∑ ω ∈ S, μ.pmf ω * X ω) ^ 2 / μ.fiberMass e k := by
      field_simp [h0]
    rw [hdiv, div_le_iff₀ hpos]
    linarith

/-- **Conditional variance decomposition / edge-count slice bound (Theorem 1(b), Eq. (1.5))**:
If `M` is coupled with `X` and has constant conditional expectation `c` on every positive-mass
fiber of `e`, then `Var(E[X | e]) ≤ E[(E[X - M | e])^2] ≤ E[(X - M)^2]`. -/
theorem cond_expect_var_le_l2 [Fintype ι] [DecidableEq ι]
    (μ : FinProb Ω) (e : Ω → ι) (X M : Ω → ℝ) (c : ℝ)
    (hM_indep : ∀ ω, μ.fiberMass e (e ω) ≠ 0 → μ.condExpect e M ω = c) :
    μ.variance (μ.condExpect e X) ≤ μ.expect (fun ω => (X ω - M ω) ^ 2) := by
  have h1 : μ.variance (μ.condExpect e X) ≤ μ.expect (fun ω => (μ.condExpect e X ω - c) ^ 2) :=
    μ.variance_le_expect_sub_sq (μ.condExpect e X) c
  have h2 : μ.expect (fun ω => (μ.condExpect e X ω - c) ^ 2) =
      μ.expect (fun ω => (μ.condExpect e (fun ω' => X ω' - M ω') ω) ^ 2) := by
    unfold expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : μ.fiberMass e (e ω) = 0
    · have hpmf0 : μ.pmf ω = 0 := by
        have hle : μ.pmf ω ≤ μ.fiberMass e (e ω) := by
          unfold fiberMass
          exact Finset.single_le_sum (fun x _ => μ.nonneg x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        linarith [μ.nonneg ω]
      simp [hpmf0]
    · have hsub : μ.condExpect e (fun ω' => X ω' - M ω') ω =
          μ.condExpect e X ω - μ.condExpect e M ω := by
        simp only [condExpect, h0, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, sub_div]
      dsimp only
      rw [hsub, hM_indep ω h0]
  have h3 := μ.expect_condExpect_sq_le e (fun ω => X ω - M ω)
  linarith

/-! ## Section 2: Couplings, 1-Wasserstein Duality, and Total Variation -/

/-- A joint distribution `γ` on `Ω₁ × Ω₂` is a coupling of `μ₁` and `μ₂` if its marginals
equal `μ₁` and `μ₂`. -/
structure IsCoupling (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (γ : FinProb (Ω₁ × Ω₂)) : Prop where
  fst_marginal : ∀ ω₁, ∑ ω₂, γ.pmf (ω₁, ω₂) = μ₁.pmf ω₁
  snd_marginal : ∀ ω₂, ∑ ω₁, γ.pmf (ω₁, ω₂) = μ₂.pmf ω₂

/-- A real function `φ` is `1`-Lipschitz. -/
def IsOneLip (φ : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, |φ x - φ y| ≤ |x - y|

/-- Coupling expectation of a function depending only on the first coordinate. -/
lemma IsCoupling.expect_fst {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂} {γ : FinProb (Ω₁ × Ω₂)}
    (hγ : IsCoupling μ₁ μ₂ γ) (f : Ω₁ → ℝ) :
    γ.expect (fun p => f p.1) = μ₁.expect f := by
  unfold expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  dsimp only
  rw [← Finset.sum_mul, hγ.fst_marginal ω₁]

/-- Coupling expectation of a function depending only on the second coordinate. -/
lemma IsCoupling.expect_snd {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂} {γ : FinProb (Ω₁ × Ω₂)}
    (hγ : IsCoupling μ₁ μ₂ γ) (g : Ω₂ → ℝ) :
    γ.expect (fun p => g p.2) = μ₂.expect g := by
  unfold expect
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  dsimp only
  rw [← Finset.sum_mul, hγ.snd_marginal ω₂]

/-- **Kantorovich-Rubinstein coupling bound**: for any coupling `γ` of `μ₁, μ₂` and any
`1`-Lipschitz test function `φ`, `|E[φ(X)] - E[φ(Y)]| ≤ E_γ[|X - Y|]`. -/
theorem kr_expect_diff_le_coupling {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂} {γ : FinProb (Ω₁ × Ω₂)}
    (hγ : IsCoupling μ₁ μ₂ γ) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ)
    {φ : ℝ → ℝ} (hφ : IsOneLip φ) :
    |μ₁.expect (fun ω₁ => φ (X ω₁)) - μ₂.expect (fun ω₂ => φ (Y ω₂))| ≤
      γ.expect (fun p => |X p.1 - Y p.2|) := by
  rw [← hγ.expect_fst (fun ω₁ => φ (X ω₁)), ← hγ.expect_snd (fun ω₂ => φ (Y ω₂)),
      ← γ.expect_sub]
  calc
    |γ.expect (fun p => φ (X p.1) - φ (Y p.2))|
        ≤ γ.expect (fun p => |φ (X p.1) - φ (Y p.2)|) := γ.abs_expect_le_expect_abs _
    _ ≤ γ.expect (fun p => |X p.1 - Y p.2|) := γ.expect_mono fun p => hφ (X p.1) (Y p.2)

/-- Pushforward distribution of `μ` along a map `X : Ω → α`. -/
def pushforward [Fintype α] [DecidableEq α] (μ : FinProb Ω) (X : Ω → α) : FinProb α where
  pmf a := ∑ ω with X ω = a, μ.pmf ω
  nonneg a := Finset.sum_nonneg fun ω _ => μ.nonneg ω
  sum_eq_one := by
    rw [Finset.sum_fiberwise_of_maps_to (g := X) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
    exact μ.sum_eq_one

/-- Total variation distance `d_TV(p, q) = (1/2) ∑_x |p(x) - q(x)|` on a finite space. -/
noncomputable def dTV [Fintype α] (p q : FinProb α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |p.pmf a - q.pmf a|

lemma dTV_nonneg [Fintype α] (p q : FinProb α) : 0 ≤ dTV p q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total variation controls every event difference: `|P_p(A) - P_q(A)| ≤ d_TV(p, q)`. -/
theorem abs_probEvent_sub_le_dTV [Fintype α] (p q : FinProb α)
    (A : α → Prop) [DecidablePred A] :
    |p.probEvent A - q.probEvent A| ≤ dTV p q := by
  have hcompl : p.probEvent (fun a => ¬ A a) - q.probEvent (fun a => ¬ A a) =
      -(p.probEvent A - q.probEvent A) := by
    rw [p.probEvent_compl A, q.probEvent_compl A]; ring
  have h1 : |p.probEvent A - q.probEvent A| ≤
      ∑ a, if A a then |p.pmf a - q.pmf a| else 0 := by
    have hdiff : p.probEvent A - q.probEvent A =
        ∑ a, if A a then p.pmf a - q.pmf a else 0 := by
      rw [probEvent, probEvent, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hdiff]
    calc
      |∑ a, if A a then p.pmf a - q.pmf a else 0|
          ≤ ∑ a, |if A a then p.pmf a - q.pmf a else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, if A a then |p.pmf a - q.pmf a| else 0 := by
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have h2 : |p.probEvent A - q.probEvent A| ≤
      ∑ a, if ¬ A a then |p.pmf a - q.pmf a| else 0 := by
    have hdiff : -(p.probEvent A - q.probEvent A) =
        ∑ a, if ¬ A a then p.pmf a - q.pmf a else 0 := by
      rw [← hcompl, probEvent, probEvent, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [← abs_neg, hdiff]
    calc
      |∑ a, if ¬ A a then p.pmf a - q.pmf a else 0|
          ≤ ∑ a, |if ¬ A a then p.pmf a - q.pmf a else 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, if ¬ A a then |p.pmf a - q.pmf a| else 0 := by
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have hsum : (∑ a, if A a then |p.pmf a - q.pmf a| else 0) +
      (∑ a, if ¬ A a then |p.pmf a - q.pmf a| else 0) =
      ∑ a, |p.pmf a - q.pmf a| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by by_cases h : A a <;> simp [h]
  unfold dTV
  linarith

/-- Coupling inequality for total variation: `d_TV(law X, law Y) ≤ P_γ(X ≠ Y)`. -/
theorem dTV_pushforward_le_coupling_ne [Fintype α] [DecidableEq α]
    {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂} {γ : FinProb (Ω₁ × Ω₂)}
    (hγ : IsCoupling μ₁ μ₂ γ) (X : Ω₁ → α) (Y : Ω₂ → α) :
    dTV (μ₁.pushforward X) (μ₂.pushforward Y) ≤ γ.probEvent (fun p => X p.1 ≠ Y p.2) := by
  have hpt : ∀ a : α, |(μ₁.pushforward X).pmf a - (μ₂.pushforward Y).pmf a| ≤
      (∑ p : Ω₁ × Ω₂, if X p.1 = a ∧ Y p.2 ≠ a then γ.pmf p else 0) +
      (∑ p : Ω₁ × Ω₂, if X p.1 ≠ a ∧ Y p.2 = a then γ.pmf p else 0) := by
    intro a
    have hX : (μ₁.pushforward X).pmf a =
        ∑ p : Ω₁ × Ω₂, if X p.1 = a then γ.pmf p else 0 := by
      simp only [pushforward]
      rw [Fintype.sum_prod_type]
      trans (∑ ω₁ : Ω₁, if X ω₁ = a then ∑ ω₂ : Ω₂, γ.pmf (ω₁, ω₂) else 0)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω₁ _ => ?_
        split_ifs
        · exact (hγ.fst_marginal ω₁).symm
        · rfl
      · refine Finset.sum_congr rfl fun ω₁ _ => ?_
        split_ifs <;> simp
    have hY : (μ₂.pushforward Y).pmf a =
        ∑ p : Ω₁ × Ω₂, if Y p.2 = a then γ.pmf p else 0 := by
      simp only [pushforward]
      rw [Fintype.sum_prod_type_right]
      trans (∑ ω₂ : Ω₂, if Y ω₂ = a then ∑ ω₁ : Ω₁, γ.pmf (ω₁, ω₂) else 0)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        split_ifs
        · exact (hγ.snd_marginal ω₂).symm
        · rfl
      · refine Finset.sum_congr rfl fun ω₂ _ => ?_
        split_ifs <;> simp
    rw [hX, hY, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc
      |∑ p : Ω₁ × Ω₂, ((if X p.1 = a then γ.pmf p else 0) -
          (if Y p.2 = a then γ.pmf p else 0))|
          ≤ ∑ p : Ω₁ × Ω₂, |(if X p.1 = a then γ.pmf p else 0) -
              (if Y p.2 = a then γ.pmf p else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : Ω₁ × Ω₂, ((if X p.1 = a ∧ Y p.2 ≠ a then γ.pmf p else 0) +
            (if X p.1 ≠ a ∧ Y p.2 = a then γ.pmf p else 0)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : X p.1 = a <;> by_cases h2 : Y p.2 = a <;>
          simp [h1, h2, abs_of_nonneg (γ.nonneg p)]
  have hsum : ∑ a : α, |(μ₁.pushforward X).pmf a - (μ₂.pushforward Y).pmf a| ≤
      2 * γ.probEvent (fun p => X p.1 ≠ Y p.2) := by
    calc
      ∑ a : α, |(μ₁.pushforward X).pmf a - (μ₂.pushforward Y).pmf a|
          ≤ ∑ a : α, ((∑ p : Ω₁ × Ω₂, if X p.1 = a ∧ Y p.2 ≠ a then γ.pmf p else 0) +
              (∑ p : Ω₁ × Ω₂, if X p.1 ≠ a ∧ Y p.2 = a then γ.pmf p else 0)) :=
        Finset.sum_le_sum fun a _ => hpt a
      _ = (∑ p : Ω₁ × Ω₂, ∑ a : α, if X p.1 = a ∧ Y p.2 ≠ a then γ.pmf p else 0) +
          (∑ p : Ω₁ × Ω₂, ∑ a : α, if X p.1 ≠ a ∧ Y p.2 = a then γ.pmf p else 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_comm
        · exact Finset.sum_comm
      _ = γ.probEvent (fun p => X p.1 ≠ Y p.2) + γ.probEvent (fun p => X p.1 ≠ Y p.2) := by
        congr 1
        · unfold probEvent
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hne : X p.1 ≠ Y p.2
          · dsimp only
            rw [ite_eq_left hne]
            have hsing : (∑ a : α, if X p.1 = a ∧ Y p.2 ≠ a then γ.pmf p else 0) =
                if X p.1 = X p.1 ∧ Y p.2 ≠ X p.1 then γ.pmf p else 0 := by
              refine Finset.sum_eq_single (X p.1) ?_ ?_
              · intro a _ ha
                simp [Ne.symm ha]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hsing, ite_eq_left ⟨rfl, Ne.symm hne⟩]
          · dsimp only
            rw [ite_eq_right hne]
            push Not at hne
            refine Finset.sum_eq_zero fun a _ => ?_
            simp [hne]
        · unfold probEvent
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hne : X p.1 ≠ Y p.2
          · dsimp only
            rw [ite_eq_left hne]
            have hsing : (∑ a : α, if X p.1 ≠ a ∧ Y p.2 = a then γ.pmf p else 0) =
                if X p.1 ≠ Y p.2 ∧ Y p.2 = Y p.2 then γ.pmf p else 0 := by
              refine Finset.sum_eq_single (Y p.2) ?_ ?_
              · intro a _ ha
                simp [Ne.symm ha]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hsing, ite_eq_left ⟨hne, rfl⟩]
          · dsimp only
            rw [ite_eq_right hne]
            push Not at hne
            refine Finset.sum_eq_zero fun a _ => ?_
            simp [hne]
      _ = 2 * γ.probEvent (fun p => X p.1 ≠ Y p.2) := by ring
  unfold dTV
  linarith

/-- **Integer `d_TV ≤ W_1` bound (Theorem 1(a) & 1(d))**: for integer-valued variables
`X, Y`, total variation is bounded by the $L^1$ coupling expectation `E_γ[|X - Y|]`. -/
theorem dTV_le_w1_of_int {N : ℕ}
    {μ₁ : FinProb Ω₁} {μ₂ : FinProb Ω₂} {γ : FinProb (Ω₁ × Ω₂)}
    (hγ : IsCoupling μ₁ μ₂ γ) (X : Ω₁ → Fin (N + 1)) (Y : Ω₂ → Fin (N + 1)) :
    dTV (μ₁.pushforward X) (μ₂.pushforward Y) ≤
      γ.expect (fun p => |((X p.1 : ℕ) : ℝ) - ((Y p.2 : ℕ) : ℝ)|) := by
  refine le_trans (dTV_pushforward_le_coupling_ne hγ X Y) ?_
  unfold probEvent expect
  refine Finset.sum_le_sum fun p _ => ?_
  dsimp only
  by_cases h : X p.1 ≠ Y p.2
  · rw [ite_eq_left h]
    have hval : (X p.1 : ℕ) ≠ (Y p.2 : ℕ) := fun heq => h (Fin.ext heq)
    have habs : (1 : ℝ) ≤ |((X p.1 : ℕ) : ℝ) - ((Y p.2 : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have hle : ((X p.1 : ℕ) : ℝ) + 1 ≤ ((Y p.2 : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : ((Y p.2 : ℕ) : ℝ) + 1 ≤ ((X p.1 : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    nlinarith [γ.nonneg p]
  · rw [ite_eq_right h]
    exact mul_nonneg (γ.nonneg p) (abs_nonneg _)

/-- Cumulative distribution function on `Fin (N + 1)`. -/
def cdf {N : ℕ} (p : FinProb (Fin (N + 1))) (k : Fin (N + 1)) : ℝ :=
  ∑ j : Fin (N + 1) with j ≤ k, p.pmf j

/-- Exact Abel summation by parts on `Fin (N + 1)` for zero-sum signed measures `p - q`:
`∑_k (p k - q k) φ k = - ∑_{k < N} (F_p(k) - F_q(k)) (φ(k+1) - φ(k))`. -/
theorem abel_summation_finProb {N : ℕ} (p q : FinProb (Fin (N + 1))) (φ : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), (p.pmf k - q.pmf k) * φ k =
      - ∑ k : Fin N, (p.cdf k.castSucc - q.cdf k.castSucc) * (φ k.succ - φ k.castSucc) := by
  have hdiff : ∀ (f : Fin (N + 1) → ℝ),
      (∑ k : Fin (N + 1), f k = 0) →
      ∑ k : Fin (N + 1), f k * φ k =
        - ∑ k : Fin N, (∑ j : Fin (N + 1) with j ≤ k.castSucc, f j) *
            (φ k.succ - φ k.castSucc) := by
    intro f hsum0
    -- Define prefix sum S k = ∑ j ≤ k, f j
    let S : Fin (N + 1) → ℝ := fun k => ∑ j : Fin (N + 1) with j ≤ k, f j
    have hS0 : S 0 = f 0 := by
      simp only [S]
      have : Finset.univ.filter (fun j : Fin (N + 1) => j ≤ 0) = {0} := by
        ext j; simp
      rw [this, Finset.sum_singleton]
    have hSlast : S (Fin.last N) = 0 := by
      simp only [S]
      have : Finset.univ.filter (fun j : Fin (N + 1) => j ≤ Fin.last N) = Finset.univ := by
        ext j; simp [Fin.le_last]
      rw [this]
      exact hsum0
    have hSstep : ∀ k : Fin N, S k.succ - S k.castSucc = f k.succ := by
      intro k
      simp only [S]
      have hset : Finset.univ.filter (fun j : Fin (N + 1) => j ≤ k.succ) =
          insert k.succ (Finset.univ.filter (fun j : Fin (N + 1) => j ≤ k.castSucc)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      have hnotmem : k.succ ∉ Finset.univ.filter (fun j : Fin (N + 1) => j ≤ k.castSucc) := by
        simp [Fin.le_iff_val_le_val]
      rw [hset, Finset.sum_insert hnotmem]
      ring
    -- Split LHS at 0 and rewrite f(k.succ) = S(k.succ) - S(k.castSucc)
    rw [Fin.sum_univ_succ]
    have h1 : f 0 * φ 0 = S 0 * φ 0 := by rw [hS0]
    rw [h1]
    have h2 : ∑ i : Fin N, f i.succ * φ i.succ =
        ∑ i : Fin N, (S i.succ * φ i.succ - S i.castSucc * φ i.succ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hSstep i]; ring
    rw [h2, Finset.sum_sub_distrib]
    have hshift : S 0 * φ 0 + ∑ i : Fin N, S i.succ * φ i.succ =
        (∑ i : Fin N, S i.castSucc * φ i.castSucc) + S (Fin.last N) * φ (Fin.last N) := by
      have hL := Fin.sum_univ_succ (f := fun j : Fin (N + 1) => S j * φ j)
      have hR := Fin.sum_univ_castSucc (f := fun j : Fin (N + 1) => S j * φ j)
      linarith
    have hRHS : - ∑ k : Fin N, S k.castSucc * (φ k.succ - φ k.castSucc) =
        (∑ k : Fin N, S k.castSucc * φ k.castSucc) - ∑ k : Fin N, S k.castSucc * φ k.succ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hRHS]
    rw [hSlast, zero_mul, add_zero] at hshift
    linarith
  have h0 : ∑ k : Fin (N + 1), (p.pmf k - q.pmf k) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self]
  have hmain := hdiff (fun k => p.pmf k - q.pmf k) h0
  convert hmain using 2
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold cdf
  rw [Finset.sum_sub_distrib]

/-- Discrete 1-Lipschitz predicate on `Fin (N + 1)`: successive steps differ by at most `1`. -/
def IsDiscreteOneLip {N : ℕ} (φ : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : Fin N, |φ k.succ - φ k.castSucc| ≤ 1

/-- **Discrete Kantorovich-Rubinstein Duality (Upper Bound)** (`paper.tex` Section 3.1 &
`verify_chi_gnd.py` block `[1]`): for every 1-Lipschitz test `φ` on `Fin (N + 1)`,
`|E_p[φ] - E_q[φ]| ≤ ∑_{k < N} |F_p(k) - F_q(k)|`. -/
theorem kr_duality_fin_le {N : ℕ} (p q : FinProb (Fin (N + 1)))
    {φ : Fin (N + 1) → ℝ} (hφ : IsDiscreteOneLip φ) :
    |∑ k : Fin (N + 1), (p.pmf k - q.pmf k) * φ k| ≤
      ∑ k : Fin N, |p.cdf k.castSucc - q.cdf k.castSucc| := by
  rw [abel_summation_finProb p q φ, abs_neg]
  calc
    |∑ k : Fin N, (p.cdf k.castSucc - q.cdf k.castSucc) * (φ k.succ - φ k.castSucc)|
        ≤ ∑ k : Fin N, |(p.cdf k.castSucc - q.cdf k.castSucc) * (φ k.succ - φ k.castSucc)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, |p.cdf k.castSucc - q.cdf k.castSucc| := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      nlinarith [abs_nonneg (p.cdf k.castSucc - q.cdf k.castSucc), hφ k]

/-- **Discrete Kantorovich-Rubinstein Duality (Attainment)**: there exists an explicit
`±1`-step 1-Lipschitz test `φ*` on `Fin (N + 1)` attaining exact equality with the $L^1$ CDF
distance `∑_{k < N} |F_p(k) - F_q(k)|`. -/
theorem kr_duality_fin_attained {N : ℕ} (p q : FinProb (Fin (N + 1))) :
    ∃ φ : Fin (N + 1) → ℝ, IsDiscreteOneLip φ ∧
      ∑ k : Fin (N + 1), (p.pmf k - q.pmf k) * φ k =
        ∑ k : Fin N, |p.cdf k.castSucc - q.cdf k.castSucc| := by
  let s : Fin N → ℝ := fun k =>
    if p.cdf k.castSucc ≤ q.cdf k.castSucc then 1 else -1
  let φ : Fin (N + 1) → ℝ := fun j =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => (k : ℕ) < (j : ℕ)), s k
  have hstep : ∀ k : Fin N, φ k.succ - φ k.castSucc = s k := by
    intro k
    simp only [φ]
    have hset : Finset.univ.filter (fun i : Fin N => (i : ℕ) < (k.succ : ℕ)) =
        insert k (Finset.univ.filter (fun i : Fin N => (i : ℕ) < (k.castSucc : ℕ))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnotmem : k ∉ Finset.univ.filter (fun i : Fin N => (i : ℕ) < (k.castSucc : ℕ)) := by
      simp
    rw [hset, Finset.sum_insert hnotmem]
    ring
  refine ⟨φ, ?_, ?_⟩
  · intro k
    rw [hstep k]
    simp only [s]
    split_ifs <;> norm_num
  · rw [abel_summation_finProb p q φ]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hstep k]
    simp only [s]
    by_cases hle : p.cdf k.castSucc ≤ q.cdf k.castSucc
    · simp only [hle, ↓reduceIte, mul_one, abs_of_nonpos (by linarith : p.cdf k.castSucc - q.cdf k.castSucc ≤ 0)]
    · simp only [hle, ↓reduceIte, abs_of_pos (by linarith : 0 < p.cdf k.castSucc - q.cdf k.castSucc)]
      ring

/-- **Reference-density shift transfer (`p_0 = p + O(1/n)` in Theorem 1(b))**:
Given a regular-to-binomial Kantorovich-Rubinstein + SD bound `(B₁, C₁)` between `(μ_R, X_R)`
and `(μ_P, X_P)`, and a binomial-to-reference $L^2$ coupling `γ` between `(μ_P, X_P)` and
`(μ_0, X_0)` with `‖X_P - X_0‖_{L^2(γ)} ≤ B₂`, we obtain simultaneously for every `1`-Lipschitz
`φ` and for standard deviations:
`|E_R[φ(X_R)] - E_0[φ(X_0)]| ≤ B₁ + B₂` and `|sd_R(X_R) - sd_0(X_0)| ≤ C₁ + B₂`. -/
theorem w1_sd_reference_shift {Ω₃ : Type*} [Fintype Ω₃]
    {μ_R : FinProb Ω₁} {X_R : Ω₁ → ℝ}
    {μ_P : FinProb Ω₂} {X_P : Ω₂ → ℝ}
    {μ_0 : FinProb Ω₃} {X_0 : Ω₃ → ℝ}
    {γ : FinProb (Ω₂ × Ω₃)} (hγ : IsCoupling μ_P μ_0 γ)
    {B₁ C₁ B₂ : ℝ}
    (hKR_RP : ∀ φ : ℝ → ℝ, IsOneLip φ →
      |μ_R.expect (fun ω => φ (X_R ω)) - μ_P.expect (fun ω => φ (X_P ω))| ≤ B₁)
    (hsd_RP : |μ_R.sd X_R - μ_P.sd X_P| ≤ C₁)
    (hl2_P0 : γ.l2Dist (fun p => X_P p.1) (fun p => X_0 p.2) ≤ B₂) :
    (∀ φ : ℝ → ℝ, IsOneLip φ →
      |μ_R.expect (fun ω => φ (X_R ω)) - μ_0.expect (fun ω => φ (X_0 ω))| ≤ B₁ + B₂) ∧
    |μ_R.sd X_R - μ_0.sd X_0| ≤ C₁ + B₂ := by
  have hL1_P0 : γ.expect (fun p => |X_P p.1 - X_0 p.2|) ≤ B₂ :=
    le_trans (γ.expect_abs_le_l2Norm (fun p => X_P p.1 - X_0 p.2)) hl2_P0
  have hsd_fst : γ.sd (fun p => X_P p.1) = μ_P.sd X_P := by
    unfold sd variance
    congr 1
    rw [hγ.expect_fst X_P]
    exact hγ.expect_fst (fun ω => (X_P ω - μ_P.expect X_P) ^ 2)
  have hsd_snd : γ.sd (fun p => X_0 p.2) = μ_0.sd X_0 := by
    unfold sd variance
    congr 1
    rw [hγ.expect_snd X_0]
    exact hγ.expect_snd (fun ω => (X_0 ω - μ_0.expect X_0) ^ 2)
  have hsd_P0 : |μ_P.sd X_P - μ_0.sd X_0| ≤ B₂ := by
    rw [← hsd_fst, ← hsd_snd]
    exact le_trans (γ.abs_sd_sub_sd_le_l2Dist (fun p => X_P p.1) (fun p => X_0 p.2)) hl2_P0
  constructor
  · intro φ hφ
    have h1 := hKR_RP φ hφ
    have h2 := le_trans (kr_expect_diff_le_coupling hγ X_P X_0 hφ) hL1_P0
    have htri : |μ_R.expect (fun ω => φ (X_R ω)) - μ_0.expect (fun ω => φ (X_0 ω))| ≤
        |μ_R.expect (fun ω => φ (X_R ω)) - μ_P.expect (fun ω => φ (X_P ω))| +
        |μ_P.expect (fun ω => φ (X_P ω)) - μ_0.expect (fun ω => φ (X_0 ω))| := by
      have : μ_R.expect (fun ω => φ (X_R ω)) - μ_0.expect (fun ω => φ (X_0 ω)) =
          (μ_R.expect (fun ω => φ (X_R ω)) - μ_P.expect (fun ω => φ (X_P ω))) +
          (μ_P.expect (fun ω => φ (X_P ω)) - μ_0.expect (fun ω => φ (X_0 ω))) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  · have htri : |μ_R.sd X_R - μ_0.sd X_0| ≤ |μ_R.sd X_R - μ_P.sd X_P| + |μ_P.sd X_P - μ_0.sd X_0| := by
      have : μ_R.sd X_R - μ_0.sd X_0 = (μ_R.sd X_R - μ_P.sd X_P) + (μ_P.sd X_P - μ_0.sd X_0) := by
        ring
      rw [this]
      exact abs_add_le _ _
    linarith

end FinProb

/-! ## Section 3: Sparse-Certificate Differences and Master Theorem 1(a) Bounds -/

section SparseCertificates

/-- All unordered pairs of distinct vertices in `Fin n`. -/
def allPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e : Sym2 (Fin n) => ¬ e.IsDiag)

/-- Discrete first difference `∂_e f(X) = f(X + e) - f(X)`. -/
def partialDiff {n : ℕ} (f : Finset (Sym2 (Fin n)) → ℝ)
    (X : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : ℝ :=
  f (insert e X) - f X

/-- Four-term mixed second difference
`∂_{eh} f(X) = f(X + e + h) - f(X + e) - f(X + h) + f(X)`. -/
def mixedDiff {n : ℕ} (f : Finset (Sym2 (Fin n)) → ℝ)
    (X : Finset (Sym2 (Fin n))) (e h : Sym2 (Fin n)) : ℝ :=
  f (insert e (insert h X)) - f (insert e X) - f (insert h X) + f X

/-- Degree of vertex `v` in a pair set `W`. -/
def pairSetDeg {n : ℕ} (W : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  (W.filter (fun e => v ∈ e)).card

/-- Whether two pairs share a vertex. -/
def pairsShareVertex {n : ℕ} (e h : Sym2 (Fin n)) : Prop :=
  ∃ v : Fin n, v ∈ e ∧ v ∈ h

instance {n : ℕ} (e h : Sym2 (Fin n)) : Decidable (pairsShareVertex e h) :=
  inferInstanceAs (Decidable (∃ v : Fin n, v ∈ e ∧ v ∈ h))

/-- Weight `w_{eh}` from Eq. (2.1) of the paper: `1/n` if `e ∩ h ≠ ∅`, `1/n^2` if disjoint. -/
noncomputable def pairWeight (n : ℕ) (e h : Sym2 (Fin n)) : ℝ :=
  if pairsShareVertex e h then (1 : ℝ) / n else (1 : ℝ) / (n : ℝ) ^ 2

/-- First-difference functional `A_1(f, X) = ∑_{e ∉ X} |∂_e f(X)|` (Eq. (2.1)). -/
noncomputable def A1Func (n : ℕ) (f : Finset (Sym2 (Fin n)) → ℝ)
    (X : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ allPairs n \ X, |partialDiff f X e|

/-- Second-difference functional `A_2(f, X) = ∑_{e ≠ h, e,h ∉ X} w_{eh} |∂_{eh} f(X)|` (Eq. (2.1)). -/
noncomputable def A2Func (n : ℕ) (f : Finset (Sym2 (Fin n)) → ℝ)
    (X : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
    pairWeight n e h * |mixedDiff f X e h|

/-- **Sparse Certificate Hypothesis (Theorem 1(a), Eq. (1.1))**:
`f` is nondecreasing under edge addition, and every graph `X` admits a certificate `W(X)` of
missing pairs of size `≤ w` and max degree `≤ δ` such that `|f(X ∪ D') - f(X)| ≤ |D' ∩ W(X)|`. -/
structure HasSparseCert (n : ℕ) (f : Finset (Sym2 (Fin n)) → ℝ)
    (W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))) (w δ : ℕ) : Prop where
  mono : ∀ X Y, X ⊆ Y → f X ≤ f Y
  subset_missing : ∀ X, W X ⊆ allPairs n \ X
  card_le : ∀ X, (W X).card ≤ w
  deg_le : ∀ X v, pairSetDeg (W X) v ≤ δ
  cert_bound : ∀ X D', D' ⊆ allPairs n \ X →
    |f (X ∪ D') - f X| ≤ ((D' ∩ W X).card : ℝ)

lemma insert_eq_union_singleton {α : Type*} [DecidableEq α] (e : α) (X : Finset α) :
    insert e X = X ∪ {e} := by
  ext x; simp

/-- Adding a missing pair outside `W(X)` does not change `f`. -/
theorem partialDiff_eq_zero_of_not_mem_cert {n : ℕ}
    {f : Finset (Sym2 (Fin n)) → ℝ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))}
    {w δ : ℕ} (hc : HasSparseCert n f W w δ)
    (X : Finset (Sym2 (Fin n))) {e : Sym2 (Fin n)}
    (he : e ∈ allPairs n \ X) (hnot : e ∉ W X) :
    partialDiff f X e = 0 := by
  have hsub : ({e} : Finset (Sym2 (Fin n))) ⊆ allPairs n \ X :=
    Finset.singleton_subset_iff.mpr he
  have hbd := hc.cert_bound X {e} hsub
  have hinter : ({e} ∩ W X : Finset (Sym2 (Fin n))) = ∅ := by
    ext x; simp [hnot]
  rw [hinter, Finset.card_empty, Nat.cast_zero, ← insert_eq_union_singleton] at hbd
  unfold partialDiff
  exact abs_nonpos_iff.mp hbd

/-- Unit-step bound: `0 ≤ ∂_e f(X) ≤ 1` for every missing pair `e`. -/
theorem partialDiff_bounds_of_cert {n : ℕ}
    {f : Finset (Sym2 (Fin n)) → ℝ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))}
    {w δ : ℕ} (hc : HasSparseCert n f W w δ)
    (X : Finset (Sym2 (Fin n))) {e : Sym2 (Fin n)} (he : e ∈ allPairs n \ X) :
    0 ≤ partialDiff f X e ∧ partialDiff f X e ≤ 1 := by
  unfold partialDiff
  constructor
  · linarith [hc.mono X (insert e X) (Finset.subset_insert e X)]
  · have hbd := hc.cert_bound X {e} (Finset.singleton_subset_iff.mpr he)
    rw [← insert_eq_union_singleton] at hbd
    have hcard : (({e} ∩ W X).card : ℝ) ≤ 1 := by
      have : ({e} ∩ W X).card ≤ ({e} : Finset _).card :=
        Finset.card_le_card Finset.inter_subset_left
      exact_mod_cast this
    linarith [(abs_le.mp hbd).2]

/-- **First-difference bound (Theorem 1(a))**: `A_1(φ ∘ f, X) ≤ w` for any 1-Lipschitz `φ`. -/
theorem A1_bound_of_cert {n : ℕ}
    {f : Finset (Sym2 (Fin n)) → ℝ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))}
    {w δ : ℕ} (hc : HasSparseCert n f W w δ)
    {φ : ℝ → ℝ} (hφ : FinProb.IsOneLip φ) (X : Finset (Sym2 (Fin n))) :
    A1Func n (fun G => φ (f G)) X ≤ w := by
  unfold A1Func
  calc
    ∑ e ∈ allPairs n \ X, |partialDiff (fun G => φ (f G)) X e|
        ≤ ∑ e ∈ allPairs n \ X, if e ∈ W X then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hlip : |partialDiff (fun G => φ (f G)) X e| ≤ |partialDiff f X e| :=
        hφ (f (insert e X)) (f X)
      by_cases hmem : e ∈ W X
      · simp only [hmem, ↓reduceIte]
        have ⟨h0, h1⟩ := partialDiff_bounds_of_cert hc X he
        rw [abs_of_nonneg h0] at hlip
        linarith
      · simp only [hmem, ↓reduceIte]
        have hz := partialDiff_eq_zero_of_not_mem_cert hc X he hmem
        rw [hz, abs_zero] at hlip
        linarith [abs_nonneg (partialDiff (fun G => φ (f G)) X e)]
    _ = ((allPairs n \ X ∩ W X).card : ℝ) := by
      simp
    _ ≤ (W X).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    _ ≤ w := by exact_mod_cast hc.card_le X

/-- **Two-certificate mixed-difference support lemma (Section 3.1 & `verify_chi_gnd.py` `[2]`)**:
If `∂_{eh}(φ ∘ f)(X) ≠ 0` for distinct missing pairs `e, h`, then either
`e ∈ W(X) ∧ h ∈ W(X) ∪ W(X + e)` OR `h ∈ W(X) ∧ e ∈ W(X) ∪ W(X + h)`. -/
theorem mixedDiff_support_of_cert {n : ℕ}
    {f : Finset (Sym2 (Fin n)) → ℝ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))}
    {w δ : ℕ} (hc : HasSparseCert n f W w δ)
    (φ : ℝ → ℝ) (X : Finset (Sym2 (Fin n))) {e h : Sym2 (Fin n)}
    (he : e ∈ allPairs n \ X) (hh : h ∈ allPairs n \ X) (hne : e ≠ h)
    (hnz : mixedDiff (fun G => φ (f G)) X e h ≠ 0) :
    (e ∈ W X ∧ h ∈ W X ∪ W (insert e X)) ∨
    (h ∈ W X ∧ e ∈ W X ∪ W (insert h X)) := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨hc1, hc2⟩
  apply hnz
  unfold mixedDiff
  dsimp only
  by_cases heW : e ∈ W X
  · have hhnot : h ∉ W X ∪ W (insert e X) := hc1 heW
    rw [Finset.mem_union, not_or] at hhnot
    have h1 : f (insert h X) = f X := by
      have := partialDiff_eq_zero_of_not_mem_cert hc X hh hhnot.1
      unfold partialDiff at this; linarith
    have hh_in_Xe : h ∈ allPairs n \ insert e X := by
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hh ⊢
      exact ⟨hh.1, Ne.symm hne, hh.2⟩
    have h2 : f (insert h (insert e X)) = f (insert e X) := by
      have := partialDiff_eq_zero_of_not_mem_cert hc (insert e X) hh_in_Xe hhnot.2
      unfold partialDiff at this; linarith
    rw [Finset.insert_comm e h X, h2, h1]; ring
  · by_cases hhW : h ∈ W X
    · have henot : e ∉ W X ∪ W (insert h X) := hc2 hhW
      rw [Finset.mem_union, not_or] at henot
      have h1 : f (insert e X) = f X := by
        have := partialDiff_eq_zero_of_not_mem_cert hc X he henot.1
        unfold partialDiff at this; linarith
      have he_in_Xh : e ∈ allPairs n \ insert h X := by
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at he ⊢
        exact ⟨he.1, hne, he.2⟩
      have h2 : f (insert e (insert h X)) = f (insert h X) := by
        have := partialDiff_eq_zero_of_not_mem_cert hc (insert h X) he_in_Xh henot.2
        unfold partialDiff at this; linarith
      rw [h2, h1]; ring
    · -- Neither e nor h is in W(X): all 4 values equal f(X)
      have h1 : f (insert e X) = f X := by
        have := partialDiff_eq_zero_of_not_mem_cert hc X he heW
        unfold partialDiff at this; linarith
      have h2 : f (insert h X) = f X := by
        have := partialDiff_eq_zero_of_not_mem_cert hc X hh hhW
        unfold partialDiff at this; linarith
      have hsub : ({e, h} : Finset (Sym2 (Fin n))) ⊆ allPairs n \ X := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hbd := hc.cert_bound X {e, h} hsub
      have hinter : ({e, h} ∩ W X : Finset (Sym2 (Fin n))) = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [hinter, Finset.card_empty, Nat.cast_zero] at hbd
      have hunion : X ∪ {e, h} = insert e (insert h X) := by
        ext x; simp
      rw [hunion] at hbd
      have h3 : f (insert e (insert h X)) = f X := sub_eq_zero.mp (abs_nonpos_iff.mp hbd)
      rw [h3, h1, h2]; ring

/-- Mixed second difference of a 1-Lipschitz composition with a unit-step function is `≤ 2`. -/
lemma abs_mixedDiff_le_two {n : ℕ}
    {f : Finset (Sym2 (Fin n)) → ℝ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))}
    {w δ : ℕ} (hc : HasSparseCert n f W w δ)
    {φ : ℝ → ℝ} (hφ : FinProb.IsOneLip φ)
    (X : Finset (Sym2 (Fin n))) {e h : Sym2 (Fin n)}
    (_he : e ∈ allPairs n \ X) (hh : h ∈ allPairs n \ X) (hne : e ≠ h) :
    |mixedDiff (fun G => φ (f G)) X e h| ≤ 2 := by
  have hh_Xe : h ∈ allPairs n \ insert e X := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hh ⊢
    exact ⟨hh.1, Ne.symm hne, hh.2⟩
  have h1 : |φ (f (insert e (insert h X))) - φ (f (insert e X))| ≤ 1 := by
    rw [Finset.insert_comm e h X]
    have ⟨h0, hle⟩ := partialDiff_bounds_of_cert hc (insert e X) hh_Xe
    have hlip := hφ (f (insert h (insert e X))) (f (insert e X))
    unfold partialDiff at h0 hle
    rw [abs_of_nonneg h0] at hlip
    linarith
  have h2 : |φ (f (insert h X)) - φ (f X)| ≤ 1 := by
    have ⟨h0, hle⟩ := partialDiff_bounds_of_cert hc X hh
    have hlip := hφ (f (insert h X)) (f X)
    unfold partialDiff at h0 hle
    rw [abs_of_nonneg h0] at hlip
    linarith
  unfold mixedDiff
  have hrew : φ (f (insert e (insert h X))) - φ (f (insert e X)) - φ (f (insert h X)) + φ (f X) =
      (φ (f (insert e (insert h X))) - φ (f (insert e X))) - (φ (f (insert h X)) - φ (f X)) := by
    ring
  rw [hrew]
  calc
    |(φ (f (insert e (insert h X))) - φ (f (insert e X))) - (φ (f (insert h X)) - φ (f X))|
        ≤ |φ (f (insert e (insert h X))) - φ (f (insert e X))| +
          |φ (f (insert h X)) - φ (f X)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- Every pair `e` in `Sym2 (Fin n)` shares a vertex with at most `2 * δ` pairs in any set `U`
of max vertex degree `≤ δ`. -/
lemma card_incident_le_two_mul_deg {n : ℕ} (e : Sym2 (Fin n)) (U : Finset (Sym2 (Fin n)))
    {δ : ℕ} (hdeg : ∀ v, pairSetDeg U v ≤ δ) :
    (U.filter (fun h => pairsShareVertex e h)).card ≤ 2 * δ := by
  induction e using Sym2.ind with
  | _ u v =>
    have hsub : U.filter (fun h => pairsShareVertex s(u, v) h) ⊆
        (U.filter (fun h => u ∈ h)) ∪ (U.filter (fun h => v ∈ h)) := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hU, ⟨x, hxe, hxh⟩⟩
      rw [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hU, hxh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hU, hxh⟩)
    calc
      (U.filter (fun h => pairsShareVertex s(u, v) h)).card
          ≤ ((U.filter (fun h => u ∈ h)) ∪ (U.filter (fun h => v ∈ h))).card :=
        Finset.card_le_card hsub
      _ ≤ (U.filter (fun h => u ∈ h)).card + (U.filter (fun h => v ∈ h)).card :=
        Finset.card_union_le _ _
      _ = pairSetDeg U u + pairSetDeg U v := rfl
      _ ≤ δ + δ := Nat.add_le_add (hdeg u) (hdeg v)
      _ = 2 * δ := by omega

/-- Weighted sum over a single pair set `U` of size `≤ w` and max degree `≤ δ`. -/
lemma sum_pairWeight_le {n : ℕ} (hn : 0 < n) (e : Sym2 (Fin n))
    (U : Finset (Sym2 (Fin n))) {w δ : ℕ}
    (hw : U.card ≤ w) (hdeg : ∀ v, pairSetDeg U v ≤ δ) :
    ∑ h ∈ U, pairWeight n e h ≤ (2 * (δ : ℝ)) / n + (w : ℝ) / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsplit : ∑ h ∈ U, pairWeight n e h =
      ∑ h ∈ U, (if pairsShareVertex e h then (1 : ℝ) / n else 0) +
      ∑ h ∈ U, (if ¬ pairsShareVertex e h then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold pairWeight
    by_cases hp : pairsShareVertex e h <;> simp [hp]
  rw [hsplit]
  have h1 : ∑ h ∈ U, (if pairsShareVertex e h then (1 : ℝ) / n else 0) ≤
      (2 * (δ : ℝ)) / n := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((U.filter (fun h => pairsShareVertex e h)).card : ℝ) ≤ 2 * (δ : ℝ) := by
      exact_mod_cast card_incident_le_two_mul_deg e U hdeg
    have hinv : (0 : ℝ) ≤ 1 / n := by positivity
    calc
      ((U.filter (fun h => pairsShareVertex e h)).card : ℝ) * (1 / n)
          ≤ (2 * (δ : ℝ)) * (1 / n) := mul_le_mul_of_nonneg_right hc hinv
      _ = (2 * (δ : ℝ)) / n := by ring
  have h2 : ∑ h ∈ U, (if ¬ pairsShareVertex e h then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤
      (w : ℝ) / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((U.filter (fun h => ¬ pairsShareVertex e h)).card : ℝ) ≤ w := by
      exact_mod_cast le_trans (Finset.card_filter_le _ _) hw
    have hinv : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    calc
      ((U.filter (fun h => ¬ pairsShareVertex e h)).card : ℝ) * (1 / (n : ℝ) ^ 2)
          ≤ (w : ℝ) * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hc hinv
      _ = (w : ℝ) / (n : ℝ) ^ 2 := by ring
  linarith

/-- **Second-difference bound (Theorem 1(a), Section 3.1)**:
For any sparse-certificate functional with `(w, δ)` and any 1-Lipschitz `φ`,
`A_2(φ ∘ f, X) ≤ 16 w δ / n + 8 w^2 / n^2`. -/
theorem A2_bound_of_cert {n : ℕ} (hn : 0 < n)
    {f : Finset (Sym2 (Fin n)) → ℝ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))}
    {w δ : ℕ} (hc : HasSparseCert n f W w δ)
    {φ : ℝ → ℝ} (hφ : FinProb.IsOneLip φ) (X : Finset (Sym2 (Fin n))) :
    A2Func n (fun G => φ (f G)) X ≤
      16 * (w : ℝ) * (δ : ℝ) / n + 8 * (w : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hpw_nonneg : ∀ e h, 0 ≤ pairWeight n e h := by
    intro e h; unfold pairWeight; split_ifs <;> positivity
  -- Bound each summand by 2 * w_{eh} * (1_{e ∈ W X, h ∈ W X ∪ W(X+e)} + 1_{h ∈ W X, e ∈ W X ∪ W(X+h)})
  have hpt : ∀ e ∈ allPairs n \ X, ∀ h ∈ (allPairs n \ X).erase e,
      pairWeight n e h * |mixedDiff (fun G => φ (f G)) X e h| ≤
        (if e ∈ W X ∧ h ∈ W X ∪ W (insert e X) then 2 * pairWeight n e h else 0) +
        (if h ∈ W X ∧ e ∈ W X ∪ W (insert h X) then 2 * pairWeight n e h else 0) := by
    intro e he h hh
    have hne : e ≠ h := Ne.symm (Finset.ne_of_mem_erase hh)
    have hh' : h ∈ allPairs n \ X := Finset.mem_of_mem_erase hh
    by_cases hnz : mixedDiff (fun G => φ (f G)) X e h = 0
    · rw [hnz, abs_zero, mul_zero]
      exact add_nonneg (by split_ifs <;> [nlinarith [hpw_nonneg e h]; exact le_rfl])
                       (by split_ifs <;> [nlinarith [hpw_nonneg e h]; exact le_rfl])
    · have hsupp := mixedDiff_support_of_cert hc φ X he hh' hne hnz
      have hle2 := abs_mixedDiff_le_two hc hφ X he hh' hne
      have hmul : pairWeight n e h * |mixedDiff (fun G => φ (f G)) X e h| ≤ 2 * pairWeight n e h := by
        nlinarith [hpw_nonneg e h]
      rcases hsupp with hA | hB
      · rw [ite_eq_left hA]
        have hB0 : 0 ≤ if h ∈ W X ∧ e ∈ W X ∪ W (insert h X) then 2 * pairWeight n e h else 0 := by
          split_ifs <;> [nlinarith [hpw_nonneg e h]; exact le_rfl]
        linarith
      · rw [ite_eq_left hB]
        have hA0 : 0 ≤ if e ∈ W X ∧ h ∈ W X ∪ W (insert e X) then 2 * pairWeight n e h else 0 := by
          split_ifs <;> [nlinarith [hpw_nonneg e h]; exact le_rfl]
        linarith
  have h1 : ∀ e ∈ W X, ∑ h ∈ W X ∪ W (insert e X), pairWeight n e h ≤
      (4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2 := by
    intro e _
    have hunion : ∑ h ∈ W X ∪ W (insert e X), pairWeight n e h ≤
        (∑ h ∈ W X, pairWeight n e h) + ∑ h ∈ W (insert e X), pairWeight n e h := by
      have hiu := Finset.sum_union_inter (f := fun h => pairWeight n e h)
        (s₁ := W X) (s₂ := W (insert e X))
      have hi0 : 0 ≤ ∑ h ∈ W X ∩ W (insert e X), pairWeight n e h :=
        Finset.sum_nonneg fun h _ => hpw_nonneg e h
      linarith
    have ha := sum_pairWeight_le hn e (W X) (hc.card_le X) (hc.deg_le X)
    have hb := sum_pairWeight_le hn e (W (insert e X)) (hc.card_le (insert e X)) (hc.deg_le (insert e X))
    have hsum : (2 * (δ : ℝ)) / n + (w : ℝ) / (n : ℝ) ^ 2 +
        ((2 * (δ : ℝ)) / n + (w : ℝ) / (n : ℝ) ^ 2) =
        (4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2 := by ring
    linarith
  -- Bound the first half
  have hhalf1 : ∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
      (if e ∈ W X ∧ h ∈ W X ∪ W (insert e X) then 2 * pairWeight n e h else 0) ≤
      2 * (w : ℝ) * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2) := by
    have hinner : ∀ e ∈ allPairs n \ X,
        ∑ h ∈ (allPairs n \ X).erase e,
          (if e ∈ W X ∧ h ∈ W X ∪ W (insert e X) then 2 * pairWeight n e h else 0) ≤
        if e ∈ W X then 2 * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2) else 0 := by
      intro e _
      by_cases heW : e ∈ W X
      · simp only [heW, true_and, ↓reduceIte]
        calc
          ∑ h ∈ (allPairs n \ X).erase e,
              (if h ∈ W X ∪ W (insert e X) then 2 * pairWeight n e h else 0)
              = ∑ h ∈ ((allPairs n \ X).erase e).filter (fun h => h ∈ W X ∪ W (insert e X)),
                  2 * pairWeight n e h := by
            rw [Finset.sum_filter]
          _ ≤ ∑ h ∈ W X ∪ W (insert e X), 2 * pairWeight n e h := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => by nlinarith [hpw_nonneg e h])
            intro h hh; exact (Finset.mem_filter.mp hh).2
          _ = 2 * ∑ h ∈ W X ∪ W (insert e X), pairWeight n e h := by rw [← Finset.mul_sum]
          _ ≤ 2 * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2) := by
            linarith [h1 e heW]
      · simp [heW]
    calc
      ∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
          (if e ∈ W X ∧ h ∈ W X ∪ W (insert e X) then 2 * pairWeight n e h else 0)
          ≤ ∑ e ∈ allPairs n \ X,
              if e ∈ W X then 2 * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2) else 0 :=
        Finset.sum_le_sum hinner
      _ = (((allPairs n \ X).filter (· ∈ W X)).card : ℝ) *
            (2 * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (w : ℝ) * (2 * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2)) := by
        have hcW : (((allPairs n \ X).filter (· ∈ W X)).card : ℝ) ≤ w := by
          exact_mod_cast le_trans (Finset.card_le_card (fun e he => (Finset.mem_filter.mp he).2))
            (hc.card_le X)
        exact mul_le_mul_of_nonneg_right hcW (by positivity)
      _ = 2 * (w : ℝ) * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2) := by ring
  -- Bound the second half by swapping (e, h)
  have hpw_symm : ∀ e h, pairWeight n e h = pairWeight n h e := by
    intro e h
    unfold pairWeight pairsShareVertex
    have hiff : (∃ v, v ∈ e ∧ v ∈ h) ↔ (∃ v, v ∈ h ∧ v ∈ e) :=
      ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
    simp [hiff]
  have hswap :
      ∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
        (if h ∈ W X ∧ e ∈ W X ∪ W (insert h X) then 2 * pairWeight n e h else 0) =
      ∑ h ∈ allPairs n \ X, ∑ e ∈ (allPairs n \ X).erase h,
        (if h ∈ W X ∧ e ∈ W X ∪ W (insert h X) then 2 * pairWeight n h e else 0) := by
    have hrew1 : ∀ s : Finset (Sym2 (Fin n)),
        ∑ e ∈ s, ∑ h ∈ s.erase e,
          (if h ∈ W X ∧ e ∈ W X ∪ W (insert h X) then 2 * pairWeight n e h else 0) =
        ∑ e ∈ s, ∑ h ∈ s,
          if h ≠ e ∧ h ∈ W X ∧ e ∈ W X ∪ W (insert h X) then 2 * pairWeight n e h else 0 := by
      intro s
      refine Finset.sum_congr rfl fun e _ => ?_
      have hfil : s.erase e = s.filter (fun h => h ≠ e) := by
        ext h; simp [Finset.mem_erase, and_comm]
      rw [hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hne : h ≠ e <;> simp [hne]
    rw [hrew1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hfil : (allPairs n \ X).filter (fun e => e ≠ h) = (allPairs n \ X).erase h := by
      ext e; simp [Finset.mem_erase, and_comm]
    rw [← hfil, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hne : e ≠ h
    · simp [hne, Ne.symm hne, hpw_symm e h]
    · simp [hne, show ¬ (h ≠ e) from fun h' => hne h'.symm]
  unfold A2Func
  calc
    ∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
        pairWeight n e h * |mixedDiff (fun G => φ (f G)) X e h|
        ≤ (∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
            if e ∈ W X ∧ h ∈ W X ∪ W (insert e X) then 2 * pairWeight n e h else 0) +
          (∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
            if h ∈ W X ∧ e ∈ W X ∪ W (insert h X) then 2 * pairWeight n e h else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun h hh => hpt e he h hh
    _ ≤ 2 * (w : ℝ) * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2) +
        2 * (w : ℝ) * ((4 * (δ : ℝ)) / n + (2 * (w : ℝ)) / (n : ℝ) ^ 2) := by
      rw [hswap]
      exact add_le_add hhalf1 hhalf1
    _ = 16 * (w : ℝ) * (δ : ℝ) / n + 8 * (w : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring

/-- **Initial-interval coupling comparison (Section 3.1)**:
For any two graphs `R, X₀ ⊆ allPairs n`, comparing through `R ∪ X₀` yields
`|f(R) - f(X₀)| ≤ |(X₀ \ R) ∩ W(R)| + |(R \ X₀) ∩ W(X₀)|`. -/
theorem initial_interval_cert_bound {n : ℕ}
    {f : Finset (Sym2 (Fin n)) → ℝ} {W : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n))}
    {w δ : ℕ} (hc : HasSparseCert n f W w δ)
    {R X₀ : Finset (Sym2 (Fin n))} (hR : R ⊆ allPairs n) (hX₀ : X₀ ⊆ allPairs n) :
    |f R - f X₀| ≤ (((X₀ \ R) ∩ W R).card : ℝ) + (((R \ X₀) ∩ W X₀).card : ℝ) := by
  have hDplus : X₀ \ R ⊆ allPairs n \ R := Finset.sdiff_subset_sdiff hX₀ (Finset.Subset.refl R)
  have hDminus : R \ X₀ ⊆ allPairs n \ X₀ := Finset.sdiff_subset_sdiff hR (Finset.Subset.refl X₀)
  have hU1 : R ∪ (X₀ \ R) = R ∪ X₀ := Finset.union_sdiff_self_eq_union
  have hU2 : X₀ ∪ (R \ X₀) = R ∪ X₀ := by rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
  have h1 := hc.cert_bound R (X₀ \ R) hDplus
  have h2 := hc.cert_bound X₀ (R \ X₀) hDminus
  rw [hU1] at h1
  rw [hU2] at h2
  have htri : |f R - f X₀| ≤ |f (R ∪ X₀) - f R| + |f (R ∪ X₀) - f X₀| := by
    have : f R - f X₀ = (f (R ∪ X₀) - f X₀) - (f (R ∪ X₀) - f R) := by ring
    rw [this]
    calc
      |(f (R ∪ X₀) - f X₀) - (f (R ∪ X₀) - f R)|
          ≤ |f (R ∪ X₀) - f X₀| + |f (R ∪ X₀) - f R| := abs_sub _ _
      _ = |f (R ∪ X₀) - f R| + |f (R ∪ X₀) - f X₀| := add_comm _ _
  linarith

/-- Square-test first-difference bound used for standard-deviation interpolation (Section 3.1):
if `0 ≤ b - a ≤ 1`, then `|(b - z)^2 - (a - z)^2| ≤ (1 + 2|a - z|) * (b - a)`. -/
theorem sq_test_first_diff_bound {a b z : ℝ} (h0 : 0 ≤ b - a) (h1 : b - a ≤ 1) :
    |(b - z) ^ 2 - (a - z) ^ 2| ≤ (1 + 2 * |a - z|) * (b - a) := by
  have hfac : (b - z) ^ 2 - (a - z) ^ 2 = (b - a) * (2 * (a - z) + (b - a)) := by ring
  rw [hfac, abs_mul, abs_of_nonneg h0]
  have htri : |2 * (a - z) + (b - a)| ≤ 2 * |a - z| + (b - a) := by
    calc
      |2 * (a - z) + (b - a)| ≤ |2 * (a - z)| + |b - a| := abs_add_le _ _
      _ = 2 * |a - z| + (b - a) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg h0]
  nlinarith

/-- Square-test mixed second-difference bound for standard-deviation interpolation (Section 3.1):
if `a ≤ b ≤ d`, `a ≤ c ≤ d`, `b - a ≤ 1`, `c - a ≤ 1`, `d - b ≤ 1`, `d - c ≤ 1`, then
`|(d - z)^2 - (b - z)^2 - (c - z)^2 + (a - z)^2| ≤ 4 + 4 * |a - z|`. -/
theorem sq_test_mixed_diff_bound {a b c d z : ℝ}
    (hb0 : 0 ≤ b - a) (hb1 : b - a ≤ 1)
    (hc0 : 0 ≤ c - a) (hc1 : c - a ≤ 1)
    (hd0 : 0 ≤ d - b) (hd1 : d - b ≤ 1) :
    |(d - z) ^ 2 - (b - z) ^ 2 - (c - z) ^ 2 + (a - z) ^ 2| ≤ 4 + 4 * |a - z| := by
  have h1 := sq_test_first_diff_bound (z := z) hd0 hd1
  have h2 := sq_test_first_diff_bound (z := z) hc0 hc1
  have hbz : |b - z| ≤ |a - z| + 1 := by
    have : b - z = (a - z) + (b - a) := by ring
    rw [this]
    calc
      |(a - z) + (b - a)| ≤ |a - z| + |b - a| := abs_add_le _ _
      _ ≤ |a - z| + 1 := by rw [abs_of_nonneg hb0]; linarith
  have hrew : (d - z) ^ 2 - (b - z) ^ 2 - (c - z) ^ 2 + (a - z) ^ 2 =
      ((d - z) ^ 2 - (b - z) ^ 2) - ((c - z) ^ 2 - (a - z) ^ 2) := by ring
  rw [hrew]
  calc
    |((d - z) ^ 2 - (b - z) ^ 2) - ((c - z) ^ 2 - (a - z) ^ 2)|
        ≤ |(d - z) ^ 2 - (b - z) ^ 2| + |(c - z) ^ 2 - (a - z) ^ 2| := abs_sub _ _
    _ ≤ (1 + 2 * |b - z|) * (d - b) + (1 + 2 * |a - z|) * (c - a) := add_le_add h1 h2
    _ ≤ (1 + 2 * (|a - z| + 1)) * 1 + (1 + 2 * |a - z|) * 1 := by
      have ha1 : (1 + 2 * |b - z|) * (d - b) ≤ (1 + 2 * (|a - z| + 1)) * 1 := by
        nlinarith [abs_nonneg (a - z), abs_nonneg (b - z)]
      have ha2 : (1 + 2 * |a - z|) * (c - a) ≤ (1 + 2 * |a - z|) * 1 := by
        nlinarith [abs_nonneg (a - z)]
      linarith
    _ = 4 + 4 * |a - z| := by ring

end SparseCertificates

/-! ## Section 4: Sequential Switching Kernel Induction, Unmasking, and Six-Pair Telescope -/

section SwitchingAndUnmasking

/-- **One-step Markov kernel pushforward bound (Lemma 2.3(a))**:
Given a bipartite incidence relation `step g g'` from `G_prev` to `G_next`, with forward degree
`fwd g ≥ lo > 0` on `G_prev` and reverse degree `rev g' ≤ hi` on `G_next`, pushing forward a
measure `ν` bounded by `M` yields density at most `M * (hi / lo)` on `G_next`. -/
theorem pushforward_step_bound {S : Type*} [Fintype S] [DecidableEq S]
    (G_prev G_next : Finset S)
    (step : S → S → Prop) [∀ g g', Decidable (step g g')]
    (ν : S → ℝ) (M lo hi : ℝ)
    (hlo : 0 < lo) (hM : 0 ≤ M)
    (_hν_nonneg : ∀ g ∈ G_prev, 0 ≤ ν g)
    (hν_le : ∀ g ∈ G_prev, ν g ≤ M)
    (hfwd : ∀ g ∈ G_prev, lo ≤ ((G_next.filter (fun g' => step g g')).card : ℝ))
    (hrev : ∀ g' ∈ G_next, ((G_prev.filter (fun g => step g g')).card : ℝ) ≤ hi) :
    ∀ g' ∈ G_next,
      (∑ g ∈ G_prev, if step g g' then ν g / ((G_next.filter (fun h => step g h)).card : ℝ) else 0)
        ≤ M * (hi / lo) := by
  intro g' hg'
  calc
    ∑ g ∈ G_prev, (if step g g' then ν g / ((G_next.filter (fun h => step g h)).card : ℝ) else 0)
        ≤ ∑ g ∈ G_prev, (if step g g' then M / lo else 0) := by
      refine Finset.sum_le_sum fun g hg => ?_
      split_ifs
      · have hfwd_g := hfwd g hg
        have hpos : 0 < ((G_next.filter (fun h => step g h)).card : ℝ) := lt_of_lt_of_le hlo hfwd_g
        calc
          ν g / ((G_next.filter (fun h => step g h)).card : ℝ)
              ≤ M / ((G_next.filter (fun h => step g h)).card : ℝ) :=
            div_le_div_of_nonneg_right (hν_le g hg) (le_of_lt hpos)
          _ ≤ M / lo := div_le_div_of_nonneg_left hM hlo hfwd_g
      · exact le_rfl
    _ = ((G_prev.filter (fun g => step g g')).card : ℝ) * (M / lo) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ hi * (M / lo) := mul_le_mul_of_nonneg_right (hrev g' hg') (div_nonneg hM (le_of_lt hlo))
    _ = M * (hi / lo) := by ring

/-- **`M`-step sequential switching induction (Lemma 2.3(a))**:
Composing `k` positive switching steps with per-step ratio bounds `r i ≥ 0` multiplies the
pointwise density bound by `∏ i : Fin k, r i`. -/
theorem pushforward_iter_bound {S : Type*} [Fintype S]
    (k : ℕ) (G : Fin (k + 1) → Finset S)
    (ν : Fin (k + 1) → S → ℝ) (r : Fin k → ℝ) (M₀ : ℝ)
    (hM₀ : 0 ≤ M₀)
    (hr : ∀ i : Fin k, 0 ≤ r i)
    (hinit : ∀ g ∈ G 0, ν 0 g ≤ M₀)
    (hstep : ∀ (i : Fin k) (B : ℝ), 0 ≤ B →
      (∀ g ∈ G i.castSucc, ν i.castSucc g ≤ B) →
      ∀ g' ∈ G i.succ, ν i.succ g' ≤ B * r i) :
    ∀ g ∈ G (Fin.last k), ν (Fin.last k) g ≤ M₀ * ∏ i : Fin k, r i := by
  induction k with
  | zero =>
    simpa using hinit
  | succ m ih =>
    have hprev := ih
      (fun j => G j.castSucc)
      (fun j => ν j.castSucc)
      (fun j => r j.castSucc)
      (fun j => hr j.castSucc) hinit
      (fun j B hB hBd => hstep j.castSucc B hB hBd)
    have hprod_nonneg : 0 ≤ M₀ * ∏ j : Fin m, r j.castSucc :=
      mul_nonneg hM₀ (Finset.prod_nonneg fun j _ => hr j.castSucc)
    have hlast := hstep (Fin.last m) (M₀ * ∏ j : Fin m, r j.castSucc) hprod_nonneg hprev
    intro g hg
    have hres := hlast g hg
    rwa [Fin.prod_univ_castSucc, ← mul_assoc]

/-- Bernoulli probability `Pr(B = b)` for `b : Bool`. -/
def bernoulliProb (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- **Exact per-pair unmasking identity (Lemma 2.3(c), Section 2.2)**:
For `p ∈ (0, 1)`, `q = 1 - p`, and ANY `u, y : Bool`,
`Pr(Y = y) * (p / q)^(u - y) = Pr(R = u)`. -/
theorem unmasking_identity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (u y : Bool) :
    bernoulliProb p y * (p / (1 - p)) ^ ((u.toNat : ℤ) - (y.toNat : ℤ)) =
      bernoulliProb p u := by
  have hq : 1 - p ≠ 0 := by linarith
  have hp : p ≠ 0 := ne_of_gt hp0
  cases u <;> cases y <;> simp [bernoulliProb] <;> field_simp [hp, hq]

/-- **Multi-pair unmasking product identity (Lemma 2.3(c))**:
Over any finite pair set `S`, multiplying fresh-bit probabilities by `(p / q)^(∑ (u_e - y_e))`
cancels `y` identically and recovers `∏_{e ∈ S} Pr(R_e = u_e)`. -/
theorem unmasking_prod_identity {α : Type*} [DecidableEq α]
    (S : Finset α) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (u y : α → Bool) :
    (∏ e ∈ S, bernoulliProb p (y e)) *
      (p / (1 - p)) ^ (∑ e ∈ S, (((u e).toNat : ℤ) - ((y e).toNat : ℤ))) =
    ∏ e ∈ S, bernoulliProb p (u e) := by
  have hpos : p / (1 - p) ≠ 0 := by
    apply div_ne_zero (ne_of_gt hp0)
    linarith
  have hpow : (p / (1 - p)) ^ (∑ e ∈ S, (((u e).toNat : ℤ) - ((y e).toNat : ℤ))) =
      ∏ e ∈ S, (p / (1 - p)) ^ (((u e).toNat : ℤ) - ((y e).toNat : ℤ)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hpos, ih]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => unmasking_identity hp0 hp1 (u e) (y e)

/-- The alternating 6-cycle base pattern `(1, 0, 1, 0, 1, 0)` on `Fin 6` from Section 2.3. -/
def sixCycleBase (i : Fin 6) : Bool :=
  (i : ℕ) % 2 == 0

/-- Target bit pattern on `S = {e, h₁, …, h₅}` at an intermediate step `h` of the six-pair
telescope: coordinates `0` (`e`), `h`, and all masked coordinates (`m i = true`) are set to `0`;
all other coordinates carry their current state `cur i`. -/
def sixCycleTarget (m cur : Fin 6 → Bool) (h i : Fin 6) : Bool :=
  if i = 0 ∨ i = h ∨ m i then false else cur i

/-- Number of ones in a Boolean pattern on `Fin 6`. -/
def sixCycleOnes (pat : Fin 6 → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin 6 => pat i = true)).card

/-- The base pattern `(1, 0, 1, 0, 1, 0)` has exactly `u = 3` ones. -/
theorem sixCycleBase_ones : sixCycleOnes sixCycleBase = 3 := by
  decide

/-- **Six-pair deletion-before-addition telescope gap (`paper.tex` Section 2.3 &
`verify_chi_gnd.py` `[3]`)**:
Starting from `base = (1, 0, 1, 0, 1, 0)` (`u = 3` ones), whenever we toggle unmasked path pairs
in deletion-before-addition order, at EVERY intermediate step `h ∈ {1, …, 5}` (with `m h = false`),
the target pattern has `v ≤ 2` ones, hence `1 ≤ u - v ≤ 3`.

Specifically:
- During the **deletion phase** (`base h = true`, no additions performed yet): every unmasked
  position `i` with `base i = false` still has `cur i = false`, while both `0` and `h` (which
  had `base = true`) are forced to `0`, leaving at most `1` one (`v ≤ 1`).
- During the **addition phase** (`base h = false`, all unmasked deletions completed): every
  unmasked position `i` with `base i = true` already has `cur i = false`, and `h` itself is
  forced to `0`, leaving at most the other two path-0 positions (`v ≤ 2`). -/
theorem six_pair_deletion_first_gap (m cur : Fin 6 → Bool) (h : Fin 6)
    (_hh0 : h ≠ 0) (_hmh : m h = false)
    (hphase :
      (sixCycleBase h = true ∧ ∀ i : Fin 6, sixCycleBase i = false → cur i = false) ∨
      (sixCycleBase h = false ∧ ∀ i : Fin 6, m i = false → sixCycleBase i = true → cur i = false)) :
    1 ≤ 3 - sixCycleOnes (sixCycleTarget m cur h) ∧
      3 - sixCycleOnes (sixCycleTarget m cur h) ≤ 3 := by
  have hv_le2 : sixCycleOnes (sixCycleTarget m cur h) ≤ 2 := by
    rcases hphase with ⟨hbase_h, hno_add⟩ | ⟨hbase_h, hall_del⟩
    · -- Deletion phase: surviving target 1s must be in {2, 4} \ {h} (so at most 1!)
      have hsub : Finset.univ.filter (fun i : Fin 6 => sixCycleTarget m cur h i = true) ⊆
          (Finset.univ.filter (fun i : Fin 6 => sixCycleBase i = true ∧ i ≠ 0)).erase h := by
        intro i hi
        have ht : sixCycleTarget m cur h i = true := (Finset.mem_filter.mp hi).2
        unfold sixCycleTarget at ht
        by_cases hcond : i = 0 ∨ i = h ∨ m i
        · simp [hcond] at ht
        · push Not at hcond
          have hcond' : ¬ (i = 0 ∨ i = h ∨ m i) := by tauto
          simp only [hcond', ↓reduceIte] at ht
          have hb : sixCycleBase i = true := by
            by_contra hbf
            have hbf' : sixCycleBase i = false := Bool.eq_false_iff.mpr hbf
            have := hno_add i hbf'
            rw [this] at ht
            exact Bool.false_ne_true ht
          exact Finset.mem_erase.mpr ⟨hcond.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hcond.1⟩⟩
      have hcard : ((Finset.univ.filter (fun i : Fin 6 => sixCycleBase i = true ∧ i ≠ 0)).erase h).card ≤ 2 := by
        have htot : (Finset.univ.filter (fun i : Fin 6 => sixCycleBase i = true ∧ i ≠ 0)).card = 2 := by
          decide
        exact le_trans (Finset.card_erase_le) (le_of_eq htot)
      exact le_trans (Finset.card_le_card hsub) hcard
    · -- Addition phase: surviving target 1s must be in {1, 3, 5} \ {h} (card 2 since h ∈ {1, 3, 5})
      have hsub : Finset.univ.filter (fun i : Fin 6 => sixCycleTarget m cur h i = true) ⊆
          (Finset.univ.filter (fun i : Fin 6 => sixCycleBase i = false)).erase h := by
        intro i hi
        have ht : sixCycleTarget m cur h i = true := (Finset.mem_filter.mp hi).2
        unfold sixCycleTarget at ht
        by_cases hcond : i = 0 ∨ i = h ∨ m i
        · simp [hcond] at ht
        · push Not at hcond
          have hcond' : ¬ (i = 0 ∨ i = h ∨ m i) := by tauto
          simp only [hcond', ↓reduceIte] at ht
          have hb : sixCycleBase i = false := by
            cases hbv : sixCycleBase i with
            | false => rfl
            | true =>
              have hmi : m i = false := Bool.eq_false_iff.mpr hcond.2.2
              have := hall_del i hmi hbv
              rw [this] at ht
              exact absurd ht Bool.false_ne_true
          exact Finset.mem_erase.mpr ⟨hcond.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
      have hh_mem : h ∈ Finset.univ.filter (fun i : Fin 6 => sixCycleBase i = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbase_h⟩
      have htot : (Finset.univ.filter (fun i : Fin 6 => sixCycleBase i = false)).card = 3 := by
        decide
      have hcard : ((Finset.univ.filter (fun i : Fin 6 => sixCycleBase i = false)).erase h).card = 2 := by
        rw [Finset.card_erase_of_mem hh_mem, htot]
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
  omega

end SwitchingAndUnmasking

end ChiGnd
