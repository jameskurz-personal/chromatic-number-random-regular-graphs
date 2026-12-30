module

public import ChiGnd.MasterCoupling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

/-!
# Fractional Chromatic Number and Basic-Solution LP Certificate Stability (`M2`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Companion Lean 4.37.0 formalization for *The Chromatic Number of Dense Random Regular Graphs*
(Section 3.3, Theorem 1(c), upgrade `M2`, and `verify_chi_gnd.py` block `[4]`).

## Contents
1. **Fractional coloring & `chi_f(G)`**: independent sets, cliques, fractional covers,
   `b`-capped exact covers, weak LP duality (`α(G) * chi_f(G) ≥ n` and `ω(G) ≤ chi_f(G)`),
   monotonicity under edge insertion/deletion, and constructive hereditary trimming from
   covering (`≥ 1`) to exact covering (`= 1`) without increasing total weight.
2. **Basic-Solution LP Certificate Stability Theorem (`M2`, Eq. (3.2))**:
   Given a basic optimal `b`-capped exact cover `w*` with support `|S(X)| ≤ n`, defines
   pair loads `u_e(X) = ∑_{I ∋ e} w*_I` and support `W(X) = {e ∉ X : u_e(X) > 0}`, and proves:
   - `|W(X)| ≤ n * choose b 2 ≤ n * b^2 / 2`
   - Exact vertex load identity `∑_{e ∋ v} u_e(X) = ∑_{I ∋ v} w*_I * (|I| - 1) ≤ b - 1`
   - Total load bound `∑_{e ∉ X} u_e(X) ≤ n * (b - 1) / 2`
   - Constructive edge-set perturbation bound `0 ≤ χ_f^(b)(X ∪ D') - χ_f^(b)(X) ≤ ∑_{e ∈ D'} u_e(X)`
   - Exact difference bounds `A_1(φ ∘ χ_f^(b), X) ≤ n * b / 2`, two-pair mixed-difference
     bound `|∂_{eh}(φ ∘ χ_f^(b))| ≤ u_h(X) + u_h(X + e)`, and `A_2(φ ∘ χ_f^(b), X) ≤ 5 * b^3`.
3. **Kernel-verified finite-graph LP sanity checks (`n = 4, 5`)**:
   Exact values `chi_f(C_5) = 5/2`, `chi_f(K_4) = 4`, `chi_f(C_4) = 2` and explicit basic
   optimal solution verification on `C_5` (`|S| = 5`, `|W| = 5`, `deg_u = 1`, `∑ u = 5/2`)
   verified purely in the Lean 4 kernel (zero `native_decide`).
-/

@[expose] public section

namespace ChiGnd

open Finset BigOperators

/-! ## Section 1: Independent Sets, Fractional Covers, Weak Duality, and Monotonicity -/

/-- A vertex subset `I ⊆ Fin n` is independent in edge set `G` if no edge of `G` has both
endpoints in `I`. -/
def IsIndepSet {n : ℕ} (G : Finset (Sym2 (Fin n))) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, s(u, v) ∉ G

instance {n : ℕ} (G : Finset (Sym2 (Fin n))) (I : Finset (Fin n)) :
    Decidable (IsIndepSet G I) :=
  inferInstanceAs (Decidable (∀ u ∈ I, ∀ v ∈ I, s(u, v) ∉ G))

/-- A vertex subset `K ⊆ Fin n` is a clique in `G` if every pair of distinct vertices in `K`
is an edge of `G`. -/
def IsClique {n : ℕ} (G : Finset (Sym2 (Fin n))) (K : Finset (Fin n)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → s(u, v) ∈ G

instance {n : ℕ} (G : Finset (Sym2 (Fin n))) (K : Finset (Fin n)) :
    Decidable (IsClique G K) :=
  inferInstanceAs (Decidable (∀ u ∈ K, ∀ v ∈ K, u ≠ v → s(u, v) ∈ G))

/-- Whether both endpoints of a pair `e : Sym2 (Fin n)` belong to `I`. -/
def pairInSet {n : ℕ} (e : Sym2 (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∈ e → v ∈ I

instance {n : ℕ} (e : Sym2 (Fin n)) (I : Finset (Fin n)) : Decidable (pairInSet e I) :=
  inferInstanceAs (Decidable (∀ v : Fin n, v ∈ e → v ∈ I))

/-- Subsets of an independent set remain independent (hereditary property). -/
lemma IsIndepSet.subset {n : ℕ} {G : Finset (Sym2 (Fin n))} {I J : Finset (Fin n)}
    (hI : IsIndepSet G I) (hJI : J ⊆ I) : IsIndepSet G J :=
  fun u hu v hv => hI u (hJI hu) v (hJI hv)

/-- Every independent set of a supergraph `G₂ ⊇ G₁` is independent in `G₁`. -/
lemma IsIndepSet.anti_graph {n : ℕ} {G₁ G₂ : Finset (Sym2 (Fin n))} {I : Finset (Fin n)}
    (hG : G₁ ⊆ G₂) (hI : IsIndepSet G₂ I) : IsIndepSet G₁ I :=
  fun u hu v hv hmem => hI u hu v hv (hG hmem)

/-- Every singleton `{v}` is independent in any loopless graph `G ⊆ allPairs n`. -/
lemma isIndepSet_singleton {n : ℕ} {G : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n)
    (v : Fin n) : IsIndepSet G {v} := by
  intro x hx y hy hmem
  rw [Finset.mem_singleton] at hx hy
  subst hx; subst hy
  have hnd := (Finset.mem_filter.mp (hG hmem)).2
  exact hnd (Sym2.mk_isDiag_iff.mpr rfl)

/-- The empty set is independent in every graph. -/
lemma isIndepSet_empty {n : ℕ} (G : Finset (Sym2 (Fin n))) : IsIndepSet G ∅ := by
  intro u hu; exact absurd hu (Finset.notMem_empty u)

/-- A fractional coloring (cover) of `G`: nonnegative weights on independent sets covering
every vertex with weight at least `1`. -/
structure IsFracCover {n : ℕ} (G : Finset (Sym2 (Fin n))) (w : Finset (Fin n) → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ w I
  indep : ∀ I, w I ≠ 0 → IsIndepSet G I
  cover : ∀ v : Fin n, 1 ≤ ∑ I : Finset (Fin n) with v ∈ I, w I

/-- A `b`-capped fractional cover (`|I| ≤ b` on support, coverage `≥ 1`). -/
structure IsCappedFracCover (b : ℕ) {n : ℕ} (G : Finset (Sym2 (Fin n)))
    (w : Finset (Fin n) → ℝ) : Prop extends IsFracCover G w where
  capped : ∀ I, w I ≠ 0 → I.card ≤ b

/-- A `b`-capped exact fractional cover (`|I| ≤ b` on support, coverage `= 1`). -/
structure IsExactCappedFracCover (b : ℕ) {n : ℕ} (G : Finset (Sym2 (Fin n)))
    (w : Finset (Fin n) → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ w I
  indep : ∀ I, w I ≠ 0 → IsIndepSet G I
  capped : ∀ I, w I ≠ 0 → I.card ≤ b
  exact_cover : ∀ v : Fin n, (∑ I : Finset (Fin n) with v ∈ I, w I) = 1

lemma IsExactCappedFracCover.toFracCover {b n : ℕ} {G : Finset (Sym2 (Fin n))}
    {w : Finset (Fin n) → ℝ} (hw : IsExactCappedFracCover b G w) : IsFracCover G w where
  nonneg := hw.nonneg
  indep := hw.indep
  cover v := le_of_eq (hw.exact_cover v).symm

/-- Total weight `∑_I w_I` of a fractional weight assignment. -/
def totalWeight {n : ℕ} (w : Finset (Fin n) → ℝ) : ℝ :=
  ∑ I : Finset (Fin n), w I

/-- Fractional chromatic number `χ_f(G)` as the infimum weight of fractional covers. -/
noncomputable def chiF {n : ℕ} (G : Finset (Sym2 (Fin n))) : ℝ :=
  sInf {t : ℝ | ∃ w, IsFracCover G w ∧ totalWeight w = t}

/-- `b`-capped fractional chromatic number `χ_f^(b)(G)` as the infimum weight of `b`-capped
exact fractional covers (Section 3.3). -/
noncomputable def chiFCapped (b : ℕ) {n : ℕ} (G : Finset (Sym2 (Fin n))) : ℝ :=
  sInf {t : ℝ | ∃ w, IsExactCappedFracCover b G w ∧ totalWeight w = t}

/-- Singleton unit weights `{v} ↦ 1` form an exact `b`-capped fractional cover of weight `n`
for any `b ≥ 1` and loopless graph `G ⊆ allPairs n`. -/
def singletonCover (n : ℕ) : Finset (Fin n) → ℝ :=
  fun I => if I.card = 1 then 1 else 0

lemma singletonCover_isExact {b n : ℕ} (hb : 1 ≤ b) {G : Finset (Sym2 (Fin n))}
    (hG : G ⊆ allPairs n) :
    IsExactCappedFracCover b G (singletonCover n) where
  nonneg I := by unfold singletonCover; split_ifs <;> norm_num
  indep I hne := by
    unfold singletonCover at hne
    have hc : I.card = 1 := by
      by_contra h
      simp [h] at hne
    rcases Finset.card_eq_one.mp hc with ⟨v, rfl⟩
    exact isIndepSet_singleton hG v
  capped I hne := by
    unfold singletonCover at hne
    have hc : I.card = 1 := by
      by_contra h
      simp [h] at hne
    omega
  exact_cover v := by
    unfold singletonCover
    have hsing : ∑ I : Finset (Fin n) with v ∈ I, (if I.card = 1 then (1 : ℝ) else 0) =
        if ({v} : Finset (Fin n)).card = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_eq_single ({v} : Finset (Fin n)) ?_ ?_
      · intro I hI hne
        have hvI : v ∈ I := (Finset.mem_filter.mp hI).2
        have hc : I.card ≠ 1 := by
          intro h1
          rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
          have huv : v = u := Finset.mem_singleton.mp hvI
          subst huv
          exact hne rfl
        simp [hc]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self v⟩)
    rw [hsing, Finset.card_singleton]
    norm_num

lemma totalWeight_singletonCover (n : ℕ) : totalWeight (singletonCover n) = n := by
  unfold totalWeight singletonCover
  have hcard : (Finset.univ.filter (fun I : Finset (Fin n) => I.card = 1)).card = n := by
    have hbij : Finset.univ.filter (fun I : Finset (Fin n) => I.card = 1) =
        Finset.univ.image (fun v : Fin n => ({v} : Finset (Fin n))) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.card_eq_one]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun u v h => Finset.singleton_injective h),
        Finset.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

lemma chiF_bddBelow {n : ℕ} (G : Finset (Sym2 (Fin n))) :
    BddBelow {t : ℝ | ∃ w, IsFracCover G w ∧ totalWeight w = t} :=
  ⟨0, fun _ ⟨w, hw, ht⟩ => by
    rw [← ht]
    exact Finset.sum_nonneg fun I _ => hw.nonneg I⟩

lemma chiFCapped_bddBelow (b : ℕ) {n : ℕ} (G : Finset (Sym2 (Fin n))) :
    BddBelow {t : ℝ | ∃ w, IsExactCappedFracCover b G w ∧ totalWeight w = t} :=
  ⟨0, fun _ ⟨w, hw, ht⟩ => by
    rw [← ht]
    exact Finset.sum_nonneg fun I _ => hw.nonneg I⟩

lemma chiF_nonempty {n : ℕ} {G : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n) :
    {t : ℝ | ∃ w, IsFracCover G w ∧ totalWeight w = t}.Nonempty :=
  ⟨n, singletonCover n, (singletonCover_isExact (b := 1) le_rfl hG).toFracCover,
    totalWeight_singletonCover n⟩

lemma chiFCapped_nonempty {b n : ℕ} (hb : 1 ≤ b) {G : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n) :
    {t : ℝ | ∃ w, IsExactCappedFracCover b G w ∧ totalWeight w = t}.Nonempty :=
  ⟨n, singletonCover n, singletonCover_isExact hb hG, totalWeight_singletonCover n⟩

lemma chiF_le_totalWeight {n : ℕ} {G : Finset (Sym2 (Fin n))} {w : Finset (Fin n) → ℝ}
    (hw : IsFracCover G w) : chiF G ≤ totalWeight w :=
  csInf_le (chiF_bddBelow G) ⟨w, hw, rfl⟩

lemma chiFCapped_le_totalWeight {b n : ℕ} {G : Finset (Sym2 (Fin n))} {w : Finset (Fin n) → ℝ}
    (hw : IsExactCappedFracCover b G w) : chiFCapped b G ≤ totalWeight w :=
  csInf_le (chiFCapped_bddBelow b G) ⟨w, hw, rfl⟩

/-- **Weak LP Duality (Independence Number Bound)**:
If every independent set of `G` has cardinality `≤ α`, then every fractional coloring `w`
satisfies `n ≤ α * totalWeight w`, and hence `n ≤ α * χ_f(G)`. -/
theorem alpha_mul_totalWeight_ge_card {n α : ℕ} {G : Finset (Sym2 (Fin n))}
    (hα : ∀ I : Finset (Fin n), IsIndepSet G I → I.card ≤ α)
    {w : Finset (Fin n) → ℝ} (hw : IsFracCover G w) :
    (n : ℝ) ≤ (α : ℝ) * totalWeight w := by
  have h1 : (n : ℝ) ≤ ∑ v : Fin n, ∑ I : Finset (Fin n) with v ∈ I, w I := by
    calc
      (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ v : Fin n, ∑ I : Finset (Fin n) with v ∈ I, w I :=
        Finset.sum_le_sum fun v _ => hw.cover v
  have h2 : ∑ v : Fin n, ∑ I : Finset (Fin n) with v ∈ I, w I =
      ∑ I : Finset (Fin n), (I.card : ℝ) * w I := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun v : Fin n => v ∈ I) = I := by
      ext v; simp
    rw [hfil, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ I : Finset (Fin n), (I.card : ℝ) * w I ≤ (α : ℝ) * totalWeight w := by
    unfold totalWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : w I = 0
    · simp [h0]
    · have hc : (I.card : ℝ) ≤ α := by exact_mod_cast hα I (hw.indep I h0)
      exact mul_le_mul_of_nonneg_right hc (hw.nonneg I)
  linarith

/-- Weak LP duality for `chiF`: `n ≤ α * χ_f(G)`. -/
theorem alpha_mul_chiF_ge_card {n α : ℕ} {G : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n)
    (hα : ∀ I : Finset (Fin n), IsIndepSet G I → I.card ≤ α) :
    (n : ℝ) ≤ (α : ℝ) * chiF G := by
  by_cases hα0 : α = 0
  · subst hα0
    have hle : ∀ t ∈ {t : ℝ | ∃ w, IsFracCover G w ∧ totalWeight w = t}, (n : ℝ) ≤ 0 := by
      rintro t ⟨w, hw, rfl⟩
      have := alpha_mul_totalWeight_ge_card hα hw
      simpa using this
    rcases chiF_nonempty hG with ⟨t, ht⟩
    have hn0 := hle t ht
    simp [hn0]
  · have hαpos : (0 : ℝ) < α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hα0)
    rw [← div_le_iff₀' hαpos]
    refine le_csInf (chiF_nonempty hG) ?_
    rintro t ⟨w, hw, rfl⟩
    rw [div_le_iff₀' hαpos]
    exact alpha_mul_totalWeight_ge_card hα hw

/-- **Weak LP Duality (Clique Lower Bound)**: any clique `K` in `G` satisfies `|K| ≤ χ_f(G)`. -/
theorem clique_le_chiF {n : ℕ} {G : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n)
    {K : Finset (Fin n)} (hK : IsClique G K) :
    (K.card : ℝ) ≤ chiF G := by
  refine le_csInf (chiF_nonempty hG) ?_
  rintro t ⟨w, hw, rfl⟩
  have h1 : (K.card : ℝ) ≤ ∑ v ∈ K, ∑ I : Finset (Fin n) with v ∈ I, w I := by
    calc
      (K.card : ℝ) = ∑ _v ∈ K, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ K, ∑ I : Finset (Fin n) with v ∈ I, w I :=
        Finset.sum_le_sum fun v _ => hw.cover v
  have h2 : ∑ v ∈ K, ∑ I : Finset (Fin n) with v ∈ I, w I =
      ∑ I : Finset (Fin n), ((K ∩ I).card : ℝ) * w I := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_filter]
    have hfil : K.filter (fun v => v ∈ I) = K ∩ I := by ext v; simp
    rw [hfil, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ I : Finset (Fin n), ((K ∩ I).card : ℝ) * w I ≤ totalWeight w := by
    unfold totalWeight
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : w I = 0
    · simp [h0]
    · have hind := hw.indep I h0
      have hcard1 : (K ∩ I).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro u hu v hv
        rcases Finset.mem_inter.mp hu with ⟨huK, huI⟩
        rcases Finset.mem_inter.mp hv with ⟨hvK, hvI⟩
        by_contra hne
        exact hind u huI v hvI (hK u huK v hvK hne)
      have hc : ((K ∩ I).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      nlinarith [hw.nonneg I]
  linarith

/-- **Monotonicity of `χ_f` under edge insertion**: `G₁ ⊆ G₂ → χ_f(G₁) ≤ χ_f(G₂)`. -/
theorem chiF_mono {n : ℕ} {G₁ G₂ : Finset (Sym2 (Fin n))}
    (hG₂ : G₂ ⊆ allPairs n) (hsub : G₁ ⊆ G₂) :
    chiF G₁ ≤ chiF G₂ := by
  refine le_csInf (chiF_nonempty hG₂) ?_
  rintro t ⟨w, hw, rfl⟩
  exact chiF_le_totalWeight ⟨hw.nonneg, fun I hne => (hw.indep I hne).anti_graph hsub, hw.cover⟩

/-- **Monotonicity of `χ_f^(b)` under edge insertion**: `G₁ ⊆ G₂ → χ_f^(b)(G₁) ≤ χ_f^(b)(G₂)`. -/
theorem chiFCapped_mono {b n : ℕ} (hb : 1 ≤ b) {G₁ G₂ : Finset (Sym2 (Fin n))}
    (hG₂ : G₂ ⊆ allPairs n) (hsub : G₁ ⊆ G₂) :
    chiFCapped b G₁ ≤ chiFCapped b G₂ := by
  refine le_csInf (chiFCapped_nonempty hb hG₂) ?_
  rintro t ⟨w, hw, rfl⟩
  exact chiFCapped_le_totalWeight
    ⟨hw.nonneg, fun I hne => (hw.indep I hne).anti_graph hsub, hw.capped, hw.exact_cover⟩

/-- **Constructive hereditary trimming (Section 3.3)**:
Every `b`-capped fractional cover (`≥ 1`) trims without increasing total weight to a
`b`-capped exact fractional cover (`= 1`). -/
theorem exact_cover_of_capped_cover {b n : ℕ} {G : Finset (Sym2 (Fin n))}
    {w : Finset (Fin n) → ℝ} (hw : IsCappedFracCover b G w) :
    ∃ w', IsExactCappedFracCover b G w' ∧ totalWeight w' ≤ totalWeight w := by
  -- Single-vertex trimming step: reduce vertex v's excess to 0 without altering any other vertex
  have htrim_one : ∀ (v : Fin n) (w₀ : Finset (Fin n) → ℝ),
      IsCappedFracCover b G w₀ →
      ∃ w₁, IsCappedFracCover b G w₁ ∧
        totalWeight w₁ ≤ totalWeight w₀ ∧
        (∑ I : Finset (Fin n) with v ∈ I, w₁ I) = 1 ∧
        ∀ u : Fin n, u ≠ v →
          (∑ I : Finset (Fin n) with u ∈ I, w₁ I) =
          (∑ I : Finset (Fin n) with u ∈ I, w₀ I) := by
    intro v w₀ hw₀
    set S := ∑ I : Finset (Fin n) with v ∈ I, w₀ I
    have hS1 : 1 ≤ S := hw₀.cover v
    have hSpos : 0 < S := by linarith
    set α : ℝ := 1 / S
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by
      rw [div_le_one hSpos]
      exact hS1
    -- Shift fraction (1 - α) of every set I ∋ v to I.erase v
    let w₁ : Finset (Fin n) → ℝ := fun J =>
      if v ∈ J then α * w₀ J
      else w₀ J + (1 - α) * w₀ (insert v J)
    have hw₁_nonneg : ∀ J, 0 ≤ w₁ J := by
      intro J
      dsimp only [w₁]
      split_ifs
      · exact mul_nonneg hα0 (hw₀.nonneg J)
      · exact add_nonneg (hw₀.nonneg J) (mul_nonneg (by linarith) (hw₀.nonneg _))
    have hw₁_indep : ∀ J, w₁ J ≠ 0 → IsIndepSet G J := by
      intro J hne
      dsimp only [w₁] at hne
      by_cases hv : v ∈ J
      · rw [ite_eq_left hv] at hne
        exact hw₀.indep J (right_ne_zero_of_mul hne)
      · rw [ite_eq_right hv] at hne
        by_cases h0 : w₀ J ≠ 0
        · exact hw₀.indep J h0
        · push Not at h0
          rw [h0, zero_add] at hne
          have hins : IsIndepSet G (insert v J) := hw₀.indep (insert v J) (right_ne_zero_of_mul hne)
          exact hins.subset (Finset.subset_insert v J)
    have hw₁_capped : ∀ J, w₁ J ≠ 0 → J.card ≤ b := by
      intro J hne
      dsimp only [w₁] at hne
      by_cases hv : v ∈ J
      · rw [ite_eq_left hv] at hne
        exact hw₀.capped J (right_ne_zero_of_mul hne)
      · rw [ite_eq_right hv] at hne
        by_cases h0 : w₀ J ≠ 0
        · exact hw₀.capped J h0
        · push Not at h0
          rw [h0, zero_add] at hne
          have hins : (insert v J).card ≤ b := hw₀.capped (insert v J) (right_ne_zero_of_mul hne)
          exact le_trans (Finset.card_le_card (Finset.subset_insert v J)) hins
    have hv_cov : ∑ I : Finset (Fin n) with v ∈ I, w₁ I = 1 := by
      have heq : ∑ I : Finset (Fin n) with v ∈ I, w₁ I =
          α * ∑ I : Finset (Fin n) with v ∈ I, w₀ I := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        have hvI : v ∈ I := (Finset.mem_filter.mp hI).2
        simp [w₁, hvI]
      rw [heq]
      change (1 / S) * S = 1
      field_simp [ne_of_gt hSpos]
    have hu_cov : ∀ u : Fin n, u ≠ v →
        (∑ I : Finset (Fin n) with u ∈ I, w₁ I) =
        (∑ I : Finset (Fin n) with u ∈ I, w₀ I) := by
      intro u huv
      have hsplit : ∀ (f : Finset (Fin n) → ℝ),
          ∑ I : Finset (Fin n) with u ∈ I, f I =
            (∑ I : Finset (Fin n) with u ∈ I ∧ v ∈ I, f I) +
            (∑ I : Finset (Fin n) with u ∈ I ∧ v ∉ I, f I) := by
        intro f
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp [hu, hv]
      rw [hsplit w₁, hsplit w₀]
      have hA : ∑ I : Finset (Fin n) with u ∈ I ∧ v ∈ I, w₁ I =
          α * ∑ I : Finset (Fin n) with u ∈ I ∧ v ∈ I, w₀ I := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        have hvI : v ∈ I := (Finset.mem_filter.mp hI).2.2
        simp [w₁, hvI]
      have hB : ∑ I : Finset (Fin n) with u ∈ I ∧ v ∉ I, w₁ I =
          (∑ I : Finset (Fin n) with u ∈ I ∧ v ∉ I, w₀ I) +
          (1 - α) * ∑ I : Finset (Fin n) with u ∈ I ∧ v ∉ I, w₀ (insert v I) := by
        have hcon : ∑ I : Finset (Fin n) with u ∈ I ∧ v ∉ I, w₁ I =
            ∑ I : Finset (Fin n) with u ∈ I ∧ v ∉ I, (w₀ I + (1 - α) * w₀ (insert v I)) := by
          refine Finset.sum_congr rfl fun I hI => ?_
          have hnv : v ∉ I := (Finset.mem_filter.mp hI).2.2
          simp [w₁, hnv]
        rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hbij : ∑ I : Finset (Fin n) with u ∈ I ∧ v ∉ I, w₀ (insert v I) =
          ∑ J : Finset (Fin n) with u ∈ J ∧ v ∈ J, w₀ J := by
        refine Finset.sum_nbij (fun I => insert v I) ?_ ?_ ?_ ?_
        · intro I hI
          rcases (Finset.mem_filter.mp hI).2 with ⟨huI, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem huI,
            Finset.mem_insert_self v I⟩
        · intro I₁ hI₁ I₂ hI₂ heq
          have hv1 : v ∉ I₁ := (Finset.mem_filter.mp hI₁).2.2
          have hv2 : v ∉ I₂ := (Finset.mem_filter.mp hI₂).2.2
          have := congrArg (fun s => s.erase v) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        · intro J hJ
          rcases (Finset.mem_filter.mp hJ).2 with ⟨huJ, hvJ⟩
          refine ⟨J.erase v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_erase.mpr ⟨huv, huJ⟩, Finset.notMem_erase v J⟩, ?_⟩
          exact Finset.insert_erase hvJ
        · intro _ _; rfl
      rw [hA, hB, hbij]
      ring
    have hwt : totalWeight w₁ = totalWeight w₀ := by
      unfold totalWeight
      have hsplit : ∀ (f : Finset (Fin n) → ℝ),
          ∑ I : Finset (Fin n), f I =
            (∑ I : Finset (Fin n) with v ∈ I, f I) +
            (∑ I : Finset (Fin n) with v ∉ I, f I) := by
        intro f
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hv : v ∈ I <;> simp [hv]
      rw [hsplit w₁, hsplit w₀]
      have hA : ∑ I : Finset (Fin n) with v ∈ I, w₁ I =
          α * ∑ I : Finset (Fin n) with v ∈ I, w₀ I := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        simp [w₁, (Finset.mem_filter.mp hI).2]
      have hB : ∑ I : Finset (Fin n) with v ∉ I, w₁ I =
          (∑ I : Finset (Fin n) with v ∉ I, w₀ I) +
          (1 - α) * ∑ I : Finset (Fin n) with v ∉ I, w₀ (insert v I) := by
        have hcon : ∑ I : Finset (Fin n) with v ∉ I, w₁ I =
            ∑ I : Finset (Fin n) with v ∉ I, (w₀ I + (1 - α) * w₀ (insert v I)) := by
          refine Finset.sum_congr rfl fun I hI => ?_
          simp [w₁, (Finset.mem_filter.mp hI).2]
        rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hbij : ∑ I : Finset (Fin n) with v ∉ I, w₀ (insert v I) =
          ∑ J : Finset (Fin n) with v ∈ J, w₀ J := by
        refine Finset.sum_nbij (fun I => insert v I) ?_ ?_ ?_ ?_
        · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v I⟩
        · intro I₁ hI₁ I₂ hI₂ heq
          have hv1 : v ∉ I₁ := (Finset.mem_filter.mp hI₁).2
          have hv2 : v ∉ I₂ := (Finset.mem_filter.mp hI₂).2
          have := congrArg (fun s => s.erase v) heq
          simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
        · intro J hJ
          have hvJ : v ∈ J := (Finset.mem_filter.mp hJ).2
          exact ⟨J.erase v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase v J⟩,
            Finset.insert_erase hvJ⟩
        · intro _ _; rfl
      rw [hA, hB, hbij]
      ring
    refine ⟨w₁, ⟨⟨hw₁_nonneg, hw₁_indep, fun u => ?_⟩, hw₁_capped⟩, le_of_eq hwt, hv_cov, hu_cov⟩
    by_cases huv : u = v
    · subst huv; exact le_of_eq hv_cov.symm
    · rw [hu_cov u huv]; exact hw₀.cover u
  -- Induct over all vertices in Finset.univ
  suffices hgen : ∀ (S : Finset (Fin n)),
      ∃ w', IsCappedFracCover b G w' ∧ totalWeight w' ≤ totalWeight w ∧
        ∀ v ∈ S, (∑ I : Finset (Fin n) with v ∈ I, w' I) = 1 by
    rcases hgen Finset.univ with ⟨w', hw', hwt, hexact⟩
    exact ⟨w', ⟨hw'.nonneg, hw'.indep, hw'.capped, fun v => hexact v (Finset.mem_univ v)⟩, hwt⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨w, hw, le_rfl, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
  | @insert v s _ ih =>
    rcases ih with ⟨w₀, hw₀, hwt₀, hex₀⟩
    rcases htrim_one v w₀ hw₀ with ⟨w₁, hw₁, hwt₁, hv₁, hu₁⟩
    refine ⟨w₁, hw₁, le_trans hwt₁ hwt₀, fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact hv₁
    · by_cases huv : u = v
      · subst huv; exact hv₁
      · rw [hu₁ u huv]; exact hex₀ u hus

/-! ## Section 2: Basic-Solution LP Certificate Stability Theorem (`M2`, Eq. (3.2)) -/

/-- Support `𝒮(w) = {I : w I ≠ 0}` of a fractional cover. -/
noncomputable def coverSupport {n : ℕ} (w : Finset (Fin n) → ℝ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun I => w I ≠ 0)

/-- Pair load `u_e(w) = ∑_{I : e ⊆ I} w I` from Section 3.3. -/
def pairLoad {n : ℕ} (w : Finset (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  ∑ I : Finset (Fin n), if pairInSet e I then w I else 0

/-- LP certificate pair set `W(G, w) = {e ∉ G : u_e(w) > 0}`. -/
noncomputable def lpCertSet {n : ℕ} (G : Finset (Sym2 (Fin n))) (w : Finset (Fin n) → ℝ) :
    Finset (Sym2 (Fin n)) :=
  (allPairs n \ G).filter (fun e => 0 < pairLoad w e)

/-- The set of non-diagonal pairs with both endpoints in `I`. -/
def internalPairs {n : ℕ} (I : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (allPairs n).filter (fun e => pairInSet e I)

lemma pairLoad_nonneg {n : ℕ} {w : Finset (Fin n) → ℝ} (hw : ∀ I, 0 ≤ w I) (e : Sym2 (Fin n)) :
    0 ≤ pairLoad w e :=
  Finset.sum_nonneg fun I _ => by split_ifs <;> [exact hw I; exact le_rfl]

/-- Cardinality of internal pairs of `I` equals `Nat.choose I.card 2`. -/
lemma card_internalPairs {n : ℕ} (I : Finset (Fin n)) :
    (internalPairs I).card = Nat.choose I.card 2 := by
  have hbij : (internalPairs I).card = (I.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hpair, hin⟩
      have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp hpair).2
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          intro h; subst h; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          rw [Sym2.mem_toFinset] at hx
          exact hin x hx
        · rw [Sym2.toFinset_mk_eq]
          exact Finset.card_pair huv
    · intro e₁ _ e₂ _ heq
      refine Sym2.ext fun x => ?_
      rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, heq]
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hsI, hscard⟩
      rcases Finset.card_eq_two.mp hscard with ⟨u, v, huv, rfl⟩
      refine ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Sym2.mk_isDiag_iff]; exact huv
      · intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with hxu | hxv
        · rw [hxu]; exact hsI (Finset.mem_insert_self u {v})
        · rw [hxv]; exact hsI (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      · exact Sym2.toFinset_mk_eq
  rw [hbij, Finset.card_powersetCard]

/-- **LP Certificate Bound 1 (Eq. (3.2))**:
If a `b`-capped exact fractional cover `w` is basic (`|support w| ≤ n`), then
`|W(G, w)| ≤ n * choose b 2`. -/
theorem lp_cert_card_le {b n : ℕ} {G : Finset (Sym2 (Fin n))} {w : Finset (Fin n) → ℝ}
    (hw : IsExactCappedFracCover b G w) (hbasic : (coverSupport w).card ≤ n) :
    (lpCertSet G w).card ≤ n * Nat.choose b 2 := by
  have hsub : lpCertSet G w ⊆ (coverSupport w).biUnion internalPairs := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hpairG, hpos⟩
    have hpair : e ∈ allPairs n := (Finset.mem_sdiff.mp hpairG).1
    -- Since pairLoad w e > 0, some I has pairInSet e I and w I ≠ 0
    have hex : ∃ I : Finset (Fin n), pairInSet e I ∧ w I ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hz : pairLoad w e = 0 := by
        unfold pairLoad
        refine Finset.sum_eq_zero fun I _ => ?_
        by_cases hin : pairInSet e I
        · simp [hin, hnone I hin]
        · simp [hin]
      linarith
    rcases hex with ⟨I, hin, hne⟩
    exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨hpair, hin⟩⟩
  calc
    (lpCertSet G w).card ≤ ((coverSupport w).biUnion internalPairs).card := Finset.card_le_card hsub
    _ ≤ ∑ I ∈ coverSupport w, (internalPairs I).card := Finset.card_biUnion_le
    _ ≤ ∑ _I ∈ coverSupport w, Nat.choose b 2 := by
      refine Finset.sum_le_sum fun I hI => ?_
      rw [card_internalPairs I]
      have hne : w I ≠ 0 := (Finset.mem_filter.mp hI).2
      exact Nat.choose_le_choose 2 (hw.capped I hne)
    _ = (coverSupport w).card * Nat.choose b 2 := by simp
    _ ≤ n * Nat.choose b 2 := Nat.mul_le_mul_right _ hbasic

lemma pair_mem_sdiff_of_indep {n : ℕ} {G : Finset (Sym2 (Fin n))} {I : Finset (Fin n)}
    (hI : IsIndepSet G I) {e : Sym2 (Fin n)} (he : e ∈ allPairs n) (hin : pairInSet e I) :
    e ∈ allPairs n \ G := by
  refine Finset.mem_sdiff.mpr ⟨he, ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    exact hI u (hin u (Sym2.mem_mk_left u v)) v (hin v (Sym2.mem_mk_right u v))

/-- **LP Certificate Bound 2 (Eq. (3.2) exact vertex load identity)**:
For every vertex `v`, `∑_{e ∉ G, v ∈ e} u_e(w) = ∑_{I ∋ v} w_I * (|I| - 1)`. -/
theorem lp_vertex_load_eq {b n : ℕ} {G : Finset (Sym2 (Fin n))} {w : Finset (Fin n) → ℝ}
    (hw : IsExactCappedFracCover b G w) (v : Fin n) :
    (∑ e ∈ allPairs n \ G, if v ∈ e then pairLoad w e else 0) =
      ∑ I : Finset (Fin n) with v ∈ I, w I * ((I.card - 1 : ℕ) : ℝ) := by
  have h1 : (∑ e ∈ allPairs n \ G, if v ∈ e then pairLoad w e else 0) =
      ∑ I : Finset (Fin n), ∑ e ∈ allPairs n \ G,
        if v ∈ e ∧ pairInSet e I then w I else 0 := by
    trans (∑ e ∈ allPairs n \ G, ∑ I : Finset (Fin n),
        if v ∈ e ∧ pairInSet e I then w I else 0)
    · refine Finset.sum_congr rfl fun e _ => ?_
      unfold pairLoad
      by_cases hv : v ∈ e
      · simp [hv]
      · simp [hv]
    · exact Finset.sum_comm
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h0 : w I = 0
  · simp [h0]
  · by_cases hvI : v ∈ I
    · simp only [hvI, ↓reduceIte]
      have hfil : (allPairs n \ G).filter (fun e => v ∈ e ∧ pairInSet e I) =
          (I.erase v).image (fun u => s(v, u)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨heG, hve, hin⟩
          have he : e ∈ allPairs n := (Finset.mem_sdiff.mp heG).1
          have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := by intro h; subst h; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
            rw [Sym2.mem_iff] at hve
            rcases hve with hvx | hvy
            · exact ⟨y, ⟨by rw [hvx]; exact Ne.symm hxy, hin y (Sym2.mem_mk_right x y)⟩, by rw [hvx]⟩
            · exact ⟨x, ⟨by rw [hvy]; exact hxy, hin x (Sym2.mem_mk_left x y)⟩, by rw [hvy, Sym2.eq_swap]⟩
        · rintro ⟨u, ⟨huv, huI⟩, rfl⟩
          have hnd : ¬ s(v, u).IsDiag := by rw [Sym2.mk_isDiag_iff]; exact Ne.symm huv
          have hpair : s(v, u) ∈ allPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩
          have hin : pairInSet s(v, u) I := by
            intro x hx
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact hvI
            · exact huI
          exact ⟨pair_mem_sdiff_of_indep (hw.indep I h0) hpair hin, Sym2.mem_mk_left v u, hin⟩
      rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]
      have hinj : Function.Injective (fun u : Fin n => s(v, u)) := by
        intro u₁ u₂ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hvI]
      ring
    · simp only [hvI, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with h
      · exact absurd (h.2 v h.1) hvI
      · rfl

/-- **LP Certificate Bound 2 (Inequality)**: for every vertex `v`,
`∑_{e ∉ G, v ∈ e} u_e(w) ≤ b - 1`. -/
theorem lp_vertex_load_le {b n : ℕ} {G : Finset (Sym2 (Fin n))} {w : Finset (Fin n) → ℝ}
    (hw : IsExactCappedFracCover b G w) (v : Fin n) :
    (∑ e ∈ allPairs n \ G, if v ∈ e then pairLoad w e else 0) ≤ ((b - 1 : ℕ) : ℝ) := by
  rw [lp_vertex_load_eq hw v]
  calc
    ∑ I : Finset (Fin n) with v ∈ I, w I * ((I.card - 1 : ℕ) : ℝ)
        ≤ ∑ I : Finset (Fin n) with v ∈ I, w I * ((b - 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun I _ => ?_
      by_cases h0 : w I = 0
      · simp [h0]
      · have hc : I.card - 1 ≤ b - 1 := Nat.sub_le_sub_right (hw.capped I h0) 1
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (hw.nonneg I)
    _ = (∑ I : Finset (Fin n) with v ∈ I, w I) * ((b - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_mul]
    _ = ((b - 1 : ℕ) : ℝ) := by rw [hw.exact_cover v, one_mul]

/-- **LP Certificate Bound 3 (Eq. (3.2) total load)**:
`∑_{e ∉ G} u_e(w) ≤ n * (b - 1) / 2`. -/
theorem lp_total_load_le {b n : ℕ} {G : Finset (Sym2 (Fin n))} {w : Finset (Fin n) → ℝ}
    (hw : IsExactCappedFracCover b G w) :
    ∑ e ∈ allPairs n \ G, pairLoad w e ≤ (n : ℝ) * ((b - 1 : ℕ) : ℝ) / 2 := by
  have hhandshake : 2 * ∑ e ∈ allPairs n \ G, pairLoad w e =
      ∑ v : Fin n, ∑ e ∈ allPairs n \ G, if v ∈ e then pairLoad w e else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by intro h; subst h; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun x : Fin n => x ∈ s(u, v)) = {u, v} := by
        ext x; simp [Sym2.mem_iff]
      rw [hfil, Finset.sum_const, Finset.card_pair huv, nsmul_eq_mul]
      ring
  have hsum_le : ∑ v : Fin n, ∑ e ∈ allPairs n \ G, (if v ∈ e then pairLoad w e else 0) ≤
      (n : ℝ) * ((b - 1 : ℕ) : ℝ) := by
    calc
      ∑ v : Fin n, ∑ e ∈ allPairs n \ G, (if v ∈ e then pairLoad w e else 0)
          ≤ ∑ _v : Fin n, ((b - 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun v _ => lp_vertex_load_le hw v
      _ = (n : ℝ) * ((b - 1 : ℕ) : ℝ) := by simp
  linarith

/-- Canonical endpoint representative of a non-diagonal pair `e : Sym2 (Fin n)`. -/
noncomputable def pairRep {n : ℕ} (e : Sym2 (Fin n)) : Fin n :=
  e.out.1

lemma pairRep_mem {n : ℕ} (e : Sym2 (Fin n)) : pairRep e ∈ e := by
  unfold pairRep
  have h : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
  exact Eq.subst (motive := fun x => (Quot.out e).1 ∈ x) h (Sym2.mem_mk_left (Quot.out e).1 (Quot.out e).2)

/-- **Constructive Edge-Set Perturbation Bound (`M2`, Section 3.3)**:
For any `b`-capped exact fractional cover `w` of `G` (`b ≥ 1`) and any missing pair set
`D' ⊆ allPairs n \ G`, splitting one endpoint off every monochromatic pair `e ∈ D' ∩ pairs(I)`
into a singleton class of weight `w_I` constructs an exact `b`-capped fractional cover of `G ∪ D'`
of total weight at most `totalWeight w + ∑_{e ∈ D'} pairLoad w e`. -/
theorem exists_exact_cover_insert_le {b n : ℕ} (hb : 1 ≤ b)
    {G D' : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n) (hD' : D' ⊆ allPairs n \ G)
    {w : Finset (Fin n) → ℝ} (hw : IsExactCappedFracCover b G w) :
    ∃ w', IsExactCappedFracCover b (G ∪ D') w' ∧
      totalWeight w' ≤ totalWeight w + ∑ e ∈ D', pairLoad w e := by
  -- For each set I, let splitVerts I be the canonical endpoints of pairs in D' lying inside I,
  -- and remSet I = I \ splitVerts I.
  let splitVerts : Finset (Fin n) → Finset (Fin n) := fun I =>
    (D'.filter (fun e => pairInSet e I)).image pairRep
  let remSet : Finset (Fin n) → Finset (Fin n) := fun I =>
    I \ splitVerts I
  have hsplit_sub : ∀ I, splitVerts I ⊆ I := by
    intro I v hv
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    exact (Finset.mem_filter.mp he).2 (pairRep e) (pairRep_mem e)
  have hrem_indep : ∀ I, IsIndepSet G I → IsIndepSet (G ∪ D') (remSet I) := by
    intro I hI u hu v hv hmem
    have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
    have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
    rcases Finset.mem_union.mp hmem with hGmem | hDmem
    · exact hI u huI v hvI hGmem
    · have hin : pairInSet s(u, v) I := by
        intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
      have hrep_in : pairRep s(u, v) ∈ splitVerts I :=
        Finset.mem_image.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨hDmem, hin⟩, rfl⟩
      have hrep_uv := pairRep_mem s(u, v)
      rw [Sym2.mem_iff] at hrep_uv
      rcases hrep_uv with hru | hrv
      · exact (Finset.mem_sdiff.mp hu).2 (hru ▸ hrep_in)
      · exact (Finset.mem_sdiff.mp hv).2 (hrv ▸ hrep_in)
  -- Construct w' J = (sum over I with remSet I = J of w I) + (if J = {u}, sum over I with u ∈ splitVerts I of w I)
  let w' : Finset (Fin n) → ℝ := fun J =>
    (∑ I : Finset (Fin n), if remSet I = J then w I else 0) +
    (if hJ : J.card = 1 then
       ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
     else 0)
  have hGUD : G ∪ D' ⊆ allPairs n :=
    Finset.union_subset hG (Finset.Subset.trans hD' Finset.sdiff_subset)
  have hw'_nonneg : ∀ J, 0 ≤ w' J := by
    intro J
    dsimp only [w']
    apply add_nonneg
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact hw.nonneg I; exact le_rfl]
    · split_ifs
      · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact hw.nonneg I; exact le_rfl]
      · exact le_rfl
  have hw'_indep : ∀ J, w' J ≠ 0 → IsIndepSet (G ∪ D') J := by
    intro J hne
    dsimp only [w'] at hne
    by_cases hJ1 : J.card = 1
    · rcases Finset.card_eq_one.mp hJ1 with ⟨u, rfl⟩
      exact isIndepSet_singleton hGUD u
    · simp only [hJ1, ↓reduceDIte, add_zero] at hne
      have hex : ∃ I : Finset (Fin n), remSet I = J ∧ w I ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hne
        refine Finset.sum_eq_zero fun I _ => ?_
        by_cases hr : remSet I = J <;> simp [hr, hnone]
      rcases hex with ⟨I, rfl, hI0⟩
      exact hrem_indep I (hw.indep I hI0)
  have hw'_capped : ∀ J, w' J ≠ 0 → J.card ≤ b := by
    intro J hne
    dsimp only [w'] at hne
    by_cases hJ1 : J.card = 1
    · omega
    · simp only [hJ1, ↓reduceDIte, add_zero] at hne
      have hex : ∃ I : Finset (Fin n), remSet I = J ∧ w I ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hne
        refine Finset.sum_eq_zero fun I _ => ?_
        by_cases hr : remSet I = J <;> simp [hr, hnone]
      rcases hex with ⟨I, rfl, hI0⟩
      exact le_trans (Finset.card_le_card Finset.sdiff_subset) (hw.capped I hI0)
  have hw'_exact : ∀ v : Fin n, (∑ J : Finset (Fin n) with v ∈ J, w' J) = 1 := by
    intro v
    have hsplit : ∑ J : Finset (Fin n) with v ∈ J, w' J =
        (∑ J : Finset (Fin n) with v ∈ J, ∑ I : Finset (Fin n), if remSet I = J then w I else 0) +
        (∑ J : Finset (Fin n) with v ∈ J,
          if hJ : J.card = 1 then
            ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
          else 0) := by
      simp only [w', Finset.sum_add_distrib]
    rw [hsplit]
    have hpart1 : (∑ J : Finset (Fin n) with v ∈ J,
        ∑ I : Finset (Fin n), if remSet I = J then w I else 0) =
        ∑ I : Finset (Fin n), if v ∈ remSet I then w I else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hvr : v ∈ remSet I
      · rw [ite_eq_left hvr]
        have hsing : (∑ J : Finset (Fin n) with v ∈ J, if remSet I = J then w I else 0) =
            if remSet I = remSet I then w I else 0 := by
          refine Finset.sum_eq_single (remSet I) ?_ ?_
          · intro J _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (remSet I), hvr⟩) hnot
        simp [hsing]
      · rw [ite_eq_right hvr]
        refine Finset.sum_eq_zero fun J hJ => ?_
        have hvJ : v ∈ J := (Finset.mem_filter.mp hJ).2
        have hne : remSet I ≠ J := fun heq => hvr (heq ▸ hvJ)
        simp [hne]
    have hpart2 : (∑ J : Finset (Fin n) with v ∈ J,
        if hJ : J.card = 1 then
          ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
        else 0) =
        ∑ I : Finset (Fin n), if v ∈ splitVerts I then w I else 0 := by
      have hsing : (∑ J : Finset (Fin n) with v ∈ J,
          if hJ : J.card = 1 then
            ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
          else 0) =
          if hJ : ({v} : Finset (Fin n)).card = 1 then
            ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
          else 0 := by
        refine Finset.sum_eq_single ({v} : Finset (Fin n)) ?_ ?_
        · intro J hJ hne
          have hvJ : v ∈ J := (Finset.mem_filter.mp hJ).2
          have hc : J.card ≠ 1 := by
            intro h1
            rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
            have huv : v = u := Finset.mem_singleton.mp hvJ
            subst huv
            exact hne rfl
          simp [hc]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ({v} : Finset (Fin n)), Finset.mem_singleton_self v⟩) hnot
      rw [hsing, dite_eq_left (Finset.card_singleton v)]
      have hch : (Finset.card_eq_one.mp (Finset.card_singleton v)).choose = v := by
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
        exact Finset.singleton_injective hspec.symm
      rw [hch]
    rw [hpart1, hpart2, ← Finset.sum_add_distrib, ← hw.exact_cover v, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hvI : v ∈ I
    · by_cases hvs : v ∈ splitVerts I
      · have hvr : v ∉ remSet I := fun hr => (Finset.mem_sdiff.mp hr).2 hvs
        simp [hvI, hvs, hvr]
      · have hvr : v ∈ remSet I := Finset.mem_sdiff.mpr ⟨hvI, hvs⟩
        simp [hvI, hvs, hvr]
    · have hvs : v ∉ splitVerts I := fun hs => hvI (hsplit_sub I hs)
      have hvr : v ∉ remSet I := fun hr => hvI (Finset.mem_sdiff.mp hr).1
      simp [hvI, hvs, hvr]
  have hw'_total : totalWeight w' ≤ totalWeight w + ∑ e ∈ D', pairLoad w e := by
    unfold totalWeight
    have hsplit : ∑ J : Finset (Fin n), w' J =
        (∑ J : Finset (Fin n), ∑ I : Finset (Fin n), if remSet I = J then w I else 0) +
        (∑ J : Finset (Fin n),
          if hJ : J.card = 1 then
            ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
          else 0) := by
      simp only [w', Finset.sum_add_distrib]
    rw [hsplit]
    have hA : (∑ J : Finset (Fin n), ∑ I : Finset (Fin n), if remSet I = J then w I else 0) =
        ∑ I : Finset (Fin n), w I := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp
    have hB : (∑ J : Finset (Fin n),
        if hJ : J.card = 1 then
          ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
        else 0) =
        ∑ I : Finset (Fin n), ((splitVerts I).card : ℝ) * w I := by
      trans (∑ u : Fin n, ∑ I : Finset (Fin n), if u ∈ splitVerts I then w I else 0)
      · have hfilt : (∑ J : Finset (Fin n),
            if hJ : J.card = 1 then
              ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
            else 0) =
            ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card = 1),
              if hJ : J.card = 1 then
                ∑ I : Finset (Fin n), if (Finset.card_eq_one.mp hJ).choose ∈ splitVerts I then w I else 0
              else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro J _ hnot
          have hc : J.card ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ J, h1⟩)
          simp [hc]
        rw [hfilt]
        have hbij : Finset.univ.filter (fun J : Finset (Fin n) => J.card = 1) =
            Finset.univ.image (fun u : Fin n => ({u} : Finset (Fin n))) := by
          ext J
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.card_eq_one]
          exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
        rw [hbij, Finset.sum_image (fun u _ v _ h => Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [dite_eq_left (Finset.card_singleton u)]
        have hch : (Finset.card_eq_one.mp (Finset.card_singleton u)).choose = u := by
          have hspec := (Finset.card_eq_one.mp (Finset.card_singleton u)).choose_spec
          exact Finset.singleton_injective hspec.symm
        rw [hch]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_filter]
        have hfil : Finset.univ.filter (fun u : Fin n => u ∈ splitVerts I) = splitVerts I := by
          ext u; simp
        rw [hfil, Finset.sum_const, nsmul_eq_mul]
    have hC : ∑ I : Finset (Fin n), ((splitVerts I).card : ℝ) * w I ≤
        ∑ e ∈ D', pairLoad w e := by
      have hload : ∑ e ∈ D', pairLoad w e =
          ∑ I : Finset (Fin n), ((D'.filter (fun e => pairInSet e I)).card : ℝ) * w I := by
        unfold pairLoad
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hload]
      refine Finset.sum_le_sum fun I _ => ?_
      have hcard : ((splitVerts I).card : ℝ) ≤ ((D'.filter (fun e => pairInSet e I)).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact mul_le_mul_of_nonneg_right hcard (hw.nonneg I)
    linarith
  exact ⟨w', ⟨hw'_nonneg, hw'_indep, hw'_capped, hw'_exact⟩, hw'_total⟩

/-- **Fractional Chromatic Perturbation Bound (Section 3.3)**:
If `w` is an optimal `b`-capped exact fractional cover of `G` (`totalWeight w = chiFCapped b G`),
then for ANY missing pair set `D' ⊆ allPairs n \ G`:
`0 ≤ χ_f^(b)(G ∪ D') - χ_f^(b)(G) ≤ ∑_{e ∈ D'} u_e(w)`. -/
theorem chiFCapped_insert_bounds {b n : ℕ} (hb : 1 ≤ b)
    {G D' : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n) (hD' : D' ⊆ allPairs n \ G)
    {w : Finset (Fin n) → ℝ} (hw : IsExactCappedFracCover b G w)
    (hopt : totalWeight w = chiFCapped b G) :
    0 ≤ chiFCapped b (G ∪ D') - chiFCapped b G ∧
      chiFCapped b (G ∪ D') - chiFCapped b G ≤ ∑ e ∈ D', pairLoad w e := by
  have hGUD : G ∪ D' ⊆ allPairs n :=
    Finset.union_subset hG (Finset.Subset.trans hD' Finset.sdiff_subset)
  constructor
  · linarith [chiFCapped_mono hb hGUD Finset.subset_union_left]
  · rcases exists_exact_cover_insert_le hb hG hD' hw with ⟨w', hw', hwt'⟩
    have hle := chiFCapped_le_totalWeight hw'
    linarith

/-- Single-edge perturbation bound for `χ_f^(b)`:
`0 ≤ ∂_e χ_f^(b)(G) ≤ u_e(w)`. -/
theorem chiFCapped_partialDiff_bounds {b n : ℕ} (hb : 1 ≤ b)
    {G : Finset (Sym2 (Fin n))} (hG : G ⊆ allPairs n) {e : Sym2 (Fin n)}
    (he : e ∈ allPairs n \ G)
    {w : Finset (Fin n) → ℝ} (hw : IsExactCappedFracCover b G w)
    (hopt : totalWeight w = chiFCapped b G) :
    0 ≤ partialDiff (chiFCapped b) G e ∧
      partialDiff (chiFCapped b) G e ≤ pairLoad w e := by
  have h := chiFCapped_insert_bounds hb hG (Finset.singleton_subset_iff.mpr he) hw hopt
  rw [← insert_eq_union_singleton, Finset.sum_singleton] at h
  exact h

/-- **Basic-Solution LP Oracle** for `b`-capped fractional chromatic number on `Fin n`:
assigns to every loopless graph `G ⊆ allPairs n` an optimal basic exact `b`-capped cover `w*(G)`
with support size `|S(G)| ≤ n`. -/
structure BasicLPOracle (b n : ℕ) where
  sol : Finset (Sym2 (Fin n)) → (Finset (Fin n) → ℝ)
  is_exact : ∀ G, G ⊆ allPairs n → IsExactCappedFracCover b G (sol G)
  is_opt : ∀ G, G ⊆ allPairs n → totalWeight (sol G) = chiFCapped b G
  is_basic : ∀ G, G ⊆ allPairs n → (coverSupport (sol G)).card ≤ n

/-- **`A_1` bound for `φ ∘ χ_f^(b)` (Section 3.3)**:
`A_1(φ ∘ χ_f^(b), X) ≤ n * b / 2` for any 1-Lipschitz `φ`. -/
theorem frac_A1_bound {b n : ℕ} (hb : 1 ≤ b) (oracle : BasicLPOracle b n)
    {φ : ℝ → ℝ} (hφ : FinProb.IsOneLip φ)
    {X : Finset (Sym2 (Fin n))} (hX : X ⊆ allPairs n) :
    A1Func n (fun G => φ (chiFCapped b G)) X ≤ (n : ℝ) * (b : ℝ) / 2 := by
  unfold A1Func
  calc
    ∑ e ∈ allPairs n \ X, |partialDiff (fun G => φ (chiFCapped b G)) X e|
        ≤ ∑ e ∈ allPairs n \ X, pairLoad (oracle.sol X) e := by
      refine Finset.sum_le_sum fun e he => ?_
      have ⟨h0, hle⟩ := chiFCapped_partialDiff_bounds hb hX he
        (oracle.is_exact X hX) (oracle.is_opt X hX)
      have hlip : |partialDiff (fun G => φ (chiFCapped b G)) X e| ≤
          |partialDiff (chiFCapped b) X e| := hφ _ _
      rw [abs_of_nonneg h0] at hlip
      linarith
    _ ≤ (n : ℝ) * ((b - 1 : ℕ) : ℝ) / 2 := lp_total_load_le (oracle.is_exact X hX)
    _ ≤ (n : ℝ) * (b : ℝ) / 2 := by
      have hbm : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

/-- **Two-pair mixed-difference bound for `φ ∘ χ_f^(b)` (Section 3.3)**:
1. If `e ∉ W(X)` and `h ∉ W(X)`, then `∂_{eh}(φ ∘ χ_f^(b))(X) = 0`.
2. For all distinct missing pairs `e, h`, `|∂_{eh}(φ ∘ χ_f^(b))(X)| ≤ u_h(X) + u_h(X + e)`. -/
theorem frac_mixedDiff_zero_outside {b n : ℕ} (hb : 1 ≤ b) (oracle : BasicLPOracle b n)
    (φ : ℝ → ℝ) {X : Finset (Sym2 (Fin n))} (hX : X ⊆ allPairs n)
    {e h : Sym2 (Fin n)} (he : e ∈ allPairs n \ X) (hh : h ∈ allPairs n \ X)
    (heW : e ∉ lpCertSet X (oracle.sol X)) (hhW : h ∉ lpCertSet X (oracle.sol X)) :
    mixedDiff (fun G => φ (chiFCapped b G)) X e h = 0 := by
  have hue0 : pairLoad (oracle.sol X) e = 0 := by
    have hnn := pairLoad_nonneg (oracle.is_exact X hX).nonneg e
    have hnp : ¬ (0 < pairLoad (oracle.sol X) e) := fun hp =>
      heW (Finset.mem_filter.mpr ⟨he, hp⟩)
    linarith
  have huh0 : pairLoad (oracle.sol X) h = 0 := by
    have hnn := pairLoad_nonneg (oracle.is_exact X hX).nonneg h
    have hnp : ¬ (0 < pairLoad (oracle.sol X) h) := fun hp =>
      hhW (Finset.mem_filter.mpr ⟨hh, hp⟩)
    linarith
  have h1 : chiFCapped b (insert e X) = chiFCapped b X := by
    have ⟨h0, hle⟩ := chiFCapped_partialDiff_bounds hb hX he
      (oracle.is_exact X hX) (oracle.is_opt X hX)
    unfold partialDiff at h0 hle; linarith
  have h2 : chiFCapped b (insert h X) = chiFCapped b X := by
    have ⟨h0, hle⟩ := chiFCapped_partialDiff_bounds hb hX hh
      (oracle.is_exact X hX) (oracle.is_opt X hX)
    unfold partialDiff at h0 hle; linarith
  have h3 : chiFCapped b (insert e (insert h X)) = chiFCapped b X := by
    have hsub : ({e, h} : Finset (Sym2 (Fin n))) ⊆ allPairs n \ X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have ⟨h0, hle⟩ := chiFCapped_insert_bounds hb hX hsub
      (oracle.is_exact X hX) (oracle.is_opt X hX)
    have hunion : X ∪ {e, h} = insert e (insert h X) := by ext x; simp
    rw [hunion] at h0 hle
    have hsum : ∑ x ∈ ({e, h} : Finset (Sym2 (Fin n))), pairLoad (oracle.sol X) x = 0 := by
      by_cases heh : e = h
      · subst heh; simp [hue0]
      · rw [Finset.sum_pair heh, hue0, huh0, add_zero]
    linarith
  unfold mixedDiff
  dsimp only
  rw [h3, h1, h2]
  ring

theorem frac_mixedDiff_le_loads {b n : ℕ} (hb : 1 ≤ b) (oracle : BasicLPOracle b n)
    {φ : ℝ → ℝ} (hφ : FinProb.IsOneLip φ)
    {X : Finset (Sym2 (Fin n))} (hX : X ⊆ allPairs n)
    {e h : Sym2 (Fin n)} (he : e ∈ allPairs n \ X) (hh : h ∈ allPairs n \ X) (hne : e ≠ h) :
    |mixedDiff (fun G => φ (chiFCapped b G)) X e h| ≤
      pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h := by
  have hXe : insert e X ⊆ allPairs n :=
    Finset.insert_subset (Finset.mem_sdiff.mp he).1 hX
  have hhXe : h ∈ allPairs n \ insert e X := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hh ⊢
    exact ⟨hh.1, Ne.symm hne, hh.2⟩
  have ⟨h10, h1le⟩ := chiFCapped_partialDiff_bounds hb hXe hhXe
    (oracle.is_exact (insert e X) hXe) (oracle.is_opt (insert e X) hXe)
  have ⟨h20, h2le⟩ := chiFCapped_partialDiff_bounds hb hX hh
    (oracle.is_exact X hX) (oracle.is_opt X hX)
  have hlip1 : |φ (chiFCapped b (insert e (insert h X))) - φ (chiFCapped b (insert e X))| ≤
      pairLoad (oracle.sol (insert e X)) h := by
    rw [Finset.insert_comm e h X]
    have hl := hφ (chiFCapped b (insert h (insert e X))) (chiFCapped b (insert e X))
    unfold partialDiff at h10 h1le
    rw [abs_of_nonneg h10] at hl
    linarith
  have hlip2 : |φ (chiFCapped b (insert h X)) - φ (chiFCapped b X)| ≤
      pairLoad (oracle.sol X) h := by
    have hl := hφ (chiFCapped b (insert h X)) (chiFCapped b X)
    unfold partialDiff at h20 h2le
    rw [abs_of_nonneg h20] at hl
    linarith
  unfold mixedDiff
  dsimp only
  have hrew : φ (chiFCapped b (insert e (insert h X))) - φ (chiFCapped b (insert e X)) -
      φ (chiFCapped b (insert h X)) + φ (chiFCapped b X) =
      (φ (chiFCapped b (insert e (insert h X))) - φ (chiFCapped b (insert e X))) -
      (φ (chiFCapped b (insert h X)) - φ (chiFCapped b X)) := by ring
  rw [hrew]
  calc
    |(φ (chiFCapped b (insert e (insert h X))) - φ (chiFCapped b (insert e X))) -
        (φ (chiFCapped b (insert h X)) - φ (chiFCapped b X))|
        ≤ |φ (chiFCapped b (insert e (insert h X))) - φ (chiFCapped b (insert e X))| +
          |φ (chiFCapped b (insert h X)) - φ (chiFCapped b X)| := abs_sub _ _
    _ ≤ pairLoad (oracle.sol (insert e X)) h + pairLoad (oracle.sol X) h := add_le_add hlip1 hlip2
    _ = pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h := add_comm _ _

/-- Weighted sum of pair loads for any exact `b`-capped cover `w`:
`∑_{h ∉ G} pairWeight n e h * u_h(w) ≤ 2 b / n + b / (2 n) = (5 / 2) * (b / n)`. -/
lemma sum_pairWeight_mul_pairLoad_le {b n : ℕ} (hn : 0 < n)
    {G : Finset (Sym2 (Fin n))} {w : Finset (Fin n) → ℝ}
    (hw : IsExactCappedFracCover b G w) (e : Sym2 (Fin n)) :
    ∑ h ∈ allPairs n \ G, pairWeight n e h * pairLoad w h ≤
      (2 * (b : ℝ)) / n + (b : ℝ) / (2 * n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbm : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
  have hsplit : ∑ h ∈ allPairs n \ G, pairWeight n e h * pairLoad w h =
      (∑ h ∈ allPairs n \ G, if pairsShareVertex e h then ((1 : ℝ) / n) * pairLoad w h else 0) +
      (∑ h ∈ allPairs n \ G, if ¬ pairsShareVertex e h then ((1 : ℝ) / (n : ℝ) ^ 2) * pairLoad w h else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    unfold pairWeight
    by_cases hp : pairsShareVertex e h <;> simp [hp]
  rw [hsplit]
  have h1 : (∑ h ∈ allPairs n \ G, if pairsShareVertex e h then ((1 : ℝ) / n) * pairLoad w h else 0) ≤
      (2 * (b : ℝ)) / n := by
    induction e using Sym2.ind with
    | _ u v =>
      have hpt : ∀ h ∈ allPairs n \ G,
          (if pairsShareVertex s(u, v) h then ((1 : ℝ) / n) * pairLoad w h else 0) ≤
            (if u ∈ h then ((1 : ℝ) / n) * pairLoad w h else 0) +
            (if v ∈ h then ((1 : ℝ) / n) * pairLoad w h else 0) := by
        intro h _
        have hnn : 0 ≤ ((1 : ℝ) / n) * pairLoad w h :=
          mul_nonneg (by positivity) (pairLoad_nonneg hw.nonneg h)
        by_cases hp : pairsShareVertex s(u, v) h
        · rw [ite_eq_left hp]
          rcases hp with ⟨x, hxe, hxh⟩
          rw [Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · rw [ite_eq_left hxh]
            have : 0 ≤ if v ∈ h then ((1 : ℝ) / n) * pairLoad w h else 0 := by
              split_ifs <;> [exact hnn; exact le_rfl]
            linarith
          · rw [ite_eq_left hxh]
            have : 0 ≤ if u ∈ h then ((1 : ℝ) / n) * pairLoad w h else 0 := by
              split_ifs <;> [exact hnn; exact le_rfl]
            linarith
        · rw [ite_eq_right hp]
          exact add_nonneg (by split_ifs <;> [exact hnn; exact le_rfl])
                           (by split_ifs <;> [exact hnn; exact le_rfl])
      calc
        ∑ h ∈ allPairs n \ G, (if pairsShareVertex s(u, v) h then ((1 : ℝ) / n) * pairLoad w h else 0)
            ≤ (∑ h ∈ allPairs n \ G, if u ∈ h then ((1 : ℝ) / n) * pairLoad w h else 0) +
              (∑ h ∈ allPairs n \ G, if v ∈ h then ((1 : ℝ) / n) * pairLoad w h else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hpt
        _ = ((1 : ℝ) / n) * (∑ h ∈ allPairs n \ G, if u ∈ h then pairLoad w h else 0) +
            ((1 : ℝ) / n) * (∑ h ∈ allPairs n \ G, if v ∈ h then pairLoad w h else 0) := by
          congr 1 <;> [rw [Finset.mul_sum]; rw [Finset.mul_sum]] <;>
            (refine Finset.sum_congr rfl fun h _ => ?_; split_ifs <;> ring)
        _ ≤ ((1 : ℝ) / n) * ((b - 1 : ℕ) : ℝ) + ((1 : ℝ) / n) * ((b - 1 : ℕ) : ℝ) := by
          have hu := lp_vertex_load_le hw u
          have hv := lp_vertex_load_le hw v
          have hinv : (0 : ℝ) ≤ 1 / n := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hu hinv) (mul_le_mul_of_nonneg_left hv hinv)
        _ ≤ (2 * (b : ℝ)) / n := by
          have hinv : (0 : ℝ) ≤ 1 / n := by positivity
          have : ((1 : ℝ) / n) * ((b - 1 : ℕ) : ℝ) + ((1 : ℝ) / n) * ((b - 1 : ℕ) : ℝ) ≤
              ((1 : ℝ) / n) * (b : ℝ) + ((1 : ℝ) / n) * (b : ℝ) := by
            nlinarith
          linarith [show ((1 : ℝ) / n) * (b : ℝ) + ((1 : ℝ) / n) * (b : ℝ) = (2 * (b : ℝ)) / n by ring]
  have h2 : (∑ h ∈ allPairs n \ G, if ¬ pairsShareVertex e h then ((1 : ℝ) / (n : ℝ) ^ 2) * pairLoad w h else 0) ≤
      (b : ℝ) / (2 * n) := by
    calc
      ∑ h ∈ allPairs n \ G, (if ¬ pairsShareVertex e h then ((1 : ℝ) / (n : ℝ) ^ 2) * pairLoad w h else 0)
          ≤ ∑ h ∈ allPairs n \ G, ((1 : ℝ) / (n : ℝ) ^ 2) * pairLoad w h := by
        refine Finset.sum_le_sum fun h _ => ?_
        have hnn : 0 ≤ ((1 : ℝ) / (n : ℝ) ^ 2) * pairLoad w h :=
          mul_nonneg (by positivity) (pairLoad_nonneg hw.nonneg h)
        split_ifs <;> [exact hnn; exact le_rfl]
      _ = ((1 : ℝ) / (n : ℝ) ^ 2) * ∑ h ∈ allPairs n \ G, pairLoad w h := by
        rw [← Finset.mul_sum]
      _ ≤ ((1 : ℝ) / (n : ℝ) ^ 2) * ((n : ℝ) * ((b - 1 : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (lp_total_load_le hw) (by positivity)
      _ ≤ ((1 : ℝ) / (n : ℝ) ^ 2) * ((n : ℝ) * (b : ℝ) / 2) := by
        have h1' : (n : ℝ) * ((b - 1 : ℕ) : ℝ) / 2 ≤ (n : ℝ) * (b : ℝ) / 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = (b : ℝ) / (2 * n) := by field_simp [ne_of_gt hn']
  linarith

/-- **Basic-Solution LP Second-Difference Theorem (`M2`, Section 3.3)**:
For any 1-Lipschitz `φ`, the basic-solution LP certificate for `χ_f^(b)` satisfies the exact
bound `A_2(φ ∘ χ_f^(b), X) ≤ 5 * b^3` (matching `paper.tex` line 590 verbatim!). -/
theorem frac_A2_bound {b n : ℕ} (hb : 1 ≤ b) (hn : 0 < n) (oracle : BasicLPOracle b n)
    {φ : ℝ → ℝ} (hφ : FinProb.IsOneLip φ)
    {X : Finset (Sym2 (Fin n))} (hX : X ⊆ allPairs n) :
    A2Func n (fun G => φ (chiFCapped b G)) X ≤ 5 * (b : ℝ) ^ 3 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpw_nonneg : ∀ e h, 0 ≤ pairWeight n e h := by
    intro e h; unfold pairWeight; split_ifs <;> positivity
  set W := lpCertSet X (oracle.sol X)
  have hWcard : (W.card : ℝ) ≤ (n : ℝ) * (b : ℝ) ^ 2 / 2 := by
    have hc := lp_cert_card_le (oracle.is_exact X hX) (oracle.is_basic X hX)
    have hch : (Nat.choose b 2 : ℝ) ≤ (b : ℝ) ^ 2 / 2 := by
      have hnat : 2 * Nat.choose b 2 ≤ b * b := by
        rw [Nat.choose_two_right]
        have hmul : 2 * (b * (b - 1) / 2) ≤ b * (b - 1) := Nat.mul_div_le _ _
        have hsub : b * (b - 1) ≤ b * b := Nat.mul_le_mul_left b (Nat.sub_le b 1)
        omega
      have hcast : (2 : ℝ) * (Nat.choose b 2 : ℝ) ≤ (b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
      nlinarith
    have hc' : (W.card : ℝ) ≤ (n : ℝ) * (Nat.choose b 2 : ℝ) := by exact_mod_cast hc
    nlinarith
  have hhalf : ∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
      (if e ∈ W then pairWeight n e h *
        (pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h) else 0) ≤
      (5 / 2 : ℝ) * (b : ℝ) ^ 3 := by
    have hinner : ∀ e ∈ allPairs n \ X,
        ∑ h ∈ (allPairs n \ X).erase e,
          (if e ∈ W then pairWeight n e h *
            (pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h) else 0) ≤
        if e ∈ W then (5 * (b : ℝ)) / n else 0 := by
      intro e he
      by_cases heW : e ∈ W
      · rw [ite_eq_left heW]
        have hXe : insert e X ⊆ allPairs n :=
          Finset.insert_subset (Finset.mem_sdiff.mp he).1 hX
        have herase_sub : (allPairs n \ X).erase e ⊆ allPairs n \ X := Finset.erase_subset _ _
        have herase_Xe : (allPairs n \ X).erase e ⊆ allPairs n \ insert e X := by
          intro h hh
          have hne : h ≠ e := Finset.ne_of_mem_erase hh
          have hhX : h ∈ allPairs n \ X := Finset.mem_of_mem_erase hh
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hhX ⊢
          exact ⟨hhX.1, hne, hhX.2⟩
        have hrew : ∑ h ∈ (allPairs n \ X).erase e,
            (if e ∈ W then pairWeight n e h *
              (pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h) else 0) =
            (∑ h ∈ (allPairs n \ X).erase e, pairWeight n e h * pairLoad (oracle.sol X) h) +
            (∑ h ∈ (allPairs n \ X).erase e, pairWeight n e h * pairLoad (oracle.sol (insert e X)) h) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [ite_eq_left heW]; ring
        rw [hrew]
        have hS1 : ∑ h ∈ (allPairs n \ X).erase e, pairWeight n e h * pairLoad (oracle.sol X) h ≤
            (2 * (b : ℝ)) / n + (b : ℝ) / (2 * n) := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg herase_sub
            (fun h _ _ => mul_nonneg (hpw_nonneg e h)
              (pairLoad_nonneg (oracle.is_exact X hX).nonneg h))) ?_
          exact sum_pairWeight_mul_pairLoad_le hn (oracle.is_exact X hX) e
        have hS2 : ∑ h ∈ (allPairs n \ X).erase e, pairWeight n e h * pairLoad (oracle.sol (insert e X)) h ≤
            (2 * (b : ℝ)) / n + (b : ℝ) / (2 * n) := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg herase_Xe
            (fun h _ _ => mul_nonneg (hpw_nonneg e h)
              (pairLoad_nonneg (oracle.is_exact (insert e X) hXe).nonneg h))) ?_
          exact sum_pairWeight_mul_pairLoad_le hn (oracle.is_exact (insert e X) hXe) e
        have hsum5 : ((2 * (b : ℝ)) / n + (b : ℝ) / (2 * n)) +
            ((2 * (b : ℝ)) / n + (b : ℝ) / (2 * n)) = (5 * (b : ℝ)) / n := by
          field_simp [ne_of_gt hn']; ring
        linarith
      · simp [heW]
    calc
      ∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
          (if e ∈ W then pairWeight n e h *
            (pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h) else 0)
          ≤ ∑ e ∈ allPairs n \ X, if e ∈ W then (5 * (b : ℝ)) / n else 0 :=
        Finset.sum_le_sum hinner
      _ = (((allPairs n \ X).filter (· ∈ W)).card : ℝ) * ((5 * (b : ℝ)) / n) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W.card : ℝ) * ((5 * (b : ℝ)) / n) := by
        have hle : (((allPairs n \ X).filter (· ∈ W)).card : ℝ) ≤ W.card := by
          exact_mod_cast Finset.card_le_card (fun e he => (Finset.mem_filter.mp he).2)
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ ((n : ℝ) * (b : ℝ) ^ 2 / 2) * ((5 * (b : ℝ)) / n) :=
        mul_le_mul_of_nonneg_right hWcard (by positivity)
      _ = (5 / 2 : ℝ) * (b : ℝ) ^ 3 := by field_simp [ne_of_gt hn']
  -- Pointwise bound by e ∈ W term + h ∈ W term
  have hpt : ∀ e ∈ allPairs n \ X, ∀ h ∈ (allPairs n \ X).erase e,
      pairWeight n e h * |mixedDiff (fun G => φ (chiFCapped b G)) X e h| ≤
        (if e ∈ W then pairWeight n e h *
          (pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h) else 0) +
        (if h ∈ W then pairWeight n e h *
          (pairLoad (oracle.sol X) e + pairLoad (oracle.sol (insert h X)) e) else 0) := by
    intro e he h hh
    have hne : e ≠ h := Ne.symm (Finset.ne_of_mem_erase hh)
    have hh' : h ∈ allPairs n \ X := Finset.mem_of_mem_erase hh
    have hXe : insert e X ⊆ allPairs n := Finset.insert_subset (Finset.mem_sdiff.mp he).1 hX
    have hXh : insert h X ⊆ allPairs n := Finset.insert_subset (Finset.mem_sdiff.mp hh').1 hX
    have hnn1 : 0 ≤ if e ∈ W then pairWeight n e h *
        (pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h) else 0 := by
      split_ifs
      · exact mul_nonneg (hpw_nonneg e h) (add_nonneg
          (pairLoad_nonneg (oracle.is_exact X hX).nonneg h)
          (pairLoad_nonneg (oracle.is_exact (insert e X) hXe).nonneg h))
      · exact le_rfl
    have hnn2 : 0 ≤ if h ∈ W then pairWeight n e h *
        (pairLoad (oracle.sol X) e + pairLoad (oracle.sol (insert h X)) e) else 0 := by
      split_ifs
      · exact mul_nonneg (hpw_nonneg e h) (add_nonneg
          (pairLoad_nonneg (oracle.is_exact X hX).nonneg e)
          (pairLoad_nonneg (oracle.is_exact (insert h X) hXh).nonneg e))
      · exact le_rfl
    by_cases heW : e ∈ W
    · have hbd := frac_mixedDiff_le_loads hb oracle hφ hX he hh' hne
      have hmul := mul_le_mul_of_nonneg_left hbd (hpw_nonneg e h)
      rw [ite_eq_left heW]
      linarith
    · by_cases hhW : h ∈ W
      · have hsym : mixedDiff (fun G => φ (chiFCapped b G)) X e h =
            mixedDiff (fun G => φ (chiFCapped b G)) X h e := by
          unfold mixedDiff; rw [Finset.insert_comm e h X]; ring
        rw [hsym]
        have hbd := frac_mixedDiff_le_loads hb oracle hφ hX hh' he (Ne.symm hne)
        have hmul := mul_le_mul_of_nonneg_left hbd (hpw_nonneg e h)
        rw [ite_eq_left hhW]
        linarith
      · have hz := frac_mixedDiff_zero_outside hb oracle φ hX he hh' heW hhW
        rw [hz, abs_zero, mul_zero]
        linarith
  -- Swap sum for the second half
  have hpw_symm : ∀ e h, pairWeight n e h = pairWeight n h e := by
    intro e h; unfold pairWeight pairsShareVertex
    have hiff : (∃ v, v ∈ e ∧ v ∈ h) ↔ (∃ v, v ∈ h ∧ v ∈ e) :=
      ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
    simp [hiff]
  have hswap :
      (∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
        if h ∈ W then pairWeight n e h *
          (pairLoad (oracle.sol X) e + pairLoad (oracle.sol (insert h X)) e) else 0) =
      ∑ h ∈ allPairs n \ X, ∑ e ∈ (allPairs n \ X).erase h,
        if h ∈ W then pairWeight n h e *
          (pairLoad (oracle.sol X) e + pairLoad (oracle.sol (insert h X)) e) else 0 := by
    have hrew1 : ∀ s : Finset (Sym2 (Fin n)),
        (∑ e ∈ s, ∑ h ∈ s.erase e,
          if h ∈ W then pairWeight n e h *
            (pairLoad (oracle.sol X) e + pairLoad (oracle.sol (insert h X)) e) else 0) =
        ∑ e ∈ s, ∑ h ∈ s,
          if h ≠ e ∧ h ∈ W then pairWeight n e h *
            (pairLoad (oracle.sol X) e + pairLoad (oracle.sol (insert h X)) e) else 0 := by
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
        pairWeight n e h * |mixedDiff (fun G => φ (chiFCapped b G)) X e h|
        ≤ (∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
            if e ∈ W then pairWeight n e h *
              (pairLoad (oracle.sol X) h + pairLoad (oracle.sol (insert e X)) h) else 0) +
          (∑ e ∈ allPairs n \ X, ∑ h ∈ (allPairs n \ X).erase e,
            if h ∈ W then pairWeight n e h *
              (pairLoad (oracle.sol X) e + pairLoad (oracle.sol (insert h X)) e) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun h hh => hpt e he h hh
    _ ≤ (5 / 2 : ℝ) * (b : ℝ) ^ 3 + (5 / 2 : ℝ) * (b : ℝ) ^ 3 := by
      rw [hswap]
      exact add_le_add hhalf hhalf
    _ = 5 * (b : ℝ) ^ 3 := by ring

/-! ## Section 3: Kernel-Verified Finite-Graph LP Sanity Checks (`n = 4, 5`) -/

section ConcreteGraphs

/-- The 5-cycle `C_5` on `Fin 5`. -/
def graphC5 : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}

/-- The complete graph `K_4` on `Fin 4`. -/
def graphK4 : Finset (Sym2 (Fin 4)) := allPairs 4

/-- The 4-cycle `C_4` on `Fin 4`. -/
def graphC4 : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

lemma graphC5_subset : graphC5 ⊆ allPairs 5 := by decide
lemma graphK4_subset : graphK4 ⊆ allPairs 4 := Finset.Subset.refl _
lemma graphC4_subset : graphC4 ⊆ allPairs 4 := by decide

/-- Every independent set of `C_5` has cardinality at most `2` (`α(C_5) = 2`). -/
theorem alpha_C5_le_two : ∀ I : Finset (Fin 5), IsIndepSet graphC5 I → I.card ≤ 2 := by
  decide

/-- The 5 independent non-edges of `C_5`, each given weight `1/2`, form an exact `2`-capped
basic optimal fractional cover of weight `5/2`. -/
noncomputable def coverC5 : Finset (Fin 5) → ℝ := fun I =>
  if I ∈ ({({0, 2} : Finset (Fin 5)), {1, 3}, {2, 4}, {3, 0}, {4, 1}} : Finset (Finset (Fin 5)))
  then (1 / 2 : ℝ) else 0

lemma coverC5_isExact : IsExactCappedFracCover 2 graphC5 coverC5 where
  nonneg I := by unfold coverC5; split_ifs <;> norm_num
  indep I hne := by
    unfold coverC5 at hne
    have hmem : I ∈ ({({0, 2} : Finset (Fin 5)), {1, 3}, {2, 4}, {3, 0}, {4, 1}} : Finset (Finset (Fin 5))) := by
      by_contra h; simp [h] at hne
    clear hne; revert I hmem
    decide
  capped I hne := by
    unfold coverC5 at hne
    have hmem : I ∈ ({({0, 2} : Finset (Fin 5)), {1, 3}, {2, 4}, {3, 0}, {4, 1}} : Finset (Finset (Fin 5))) := by
      by_contra h; simp [h] at hne
    clear hne; revert I hmem
    decide
  exact_cover v := by
    have hcard : ∀ u : Fin 5,
        ((Finset.univ.filter (fun I : Finset (Fin 5) => u ∈ I)).filter
          (fun I : Finset (Fin 5) =>
            I ∈ ({({0, 2} : Finset (Fin 5)), {1, 3}, {2, 4}, {3, 0}, {4, 1}} : Finset (Finset (Fin 5))))).card = 2 := by
      decide
    unfold coverC5
    rw [← Finset.sum_filter (p := fun I : Finset (Fin 5) =>
      I ∈ ({({0, 2} : Finset (Fin 5)), {1, 3}, {2, 4}, {3, 0}, {4, 1}} : Finset (Finset (Fin 5))))]
    rw [Finset.sum_const, nsmul_eq_mul, hcard v]
    norm_num

lemma totalWeight_coverC5 : totalWeight coverC5 = (5 / 2 : ℝ) := by
  unfold totalWeight coverC5
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun I : Finset (Fin 5) =>
      I ∈ ({({0, 2} : Finset (Fin 5)), {1, 3}, {2, 4}, {3, 0}, {4, 1}} : Finset (Finset (Fin 5))))).card = 5 := by
    decide
  rw [hc]
  norm_num

/-- **Exact kernel-verified fractional chromatic number of `C_5`**: `χ_f(C_5) = 5 / 2`. -/
theorem chiF_C5_eq : chiF graphC5 = (5 / 2 : ℝ) := by
  have hup : chiF graphC5 ≤ 5 / 2 := by
    rw [← totalWeight_coverC5]
    exact chiF_le_totalWeight coverC5_isExact.toFracCover
  have hlo : (5 : ℝ) ≤ 2 * chiF graphC5 := by
    simpa using alpha_mul_chiF_ge_card graphC5_subset alpha_C5_le_two
  linarith

/-- **Exact kernel-verified fractional chromatic number of `K_4`**: `χ_f(K_4) = 4`. -/
theorem chiF_K4_eq : chiF graphK4 = 4 := by
  have hup : chiF graphK4 ≤ 4 := by
    have h := chiF_le_totalWeight (singletonCover_isExact (b := 1) le_rfl graphK4_subset).toFracCover
    rw [totalWeight_singletonCover] at h
    exact_mod_cast h
  have hcl : IsClique graphK4 Finset.univ := by
    intro u _ v _ huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact huv⟩
  have hlo : (4 : ℝ) ≤ chiF graphK4 := by
    simpa using clique_le_chiF graphK4_subset hcl
  linarith

/-- **Exact kernel-verified fractional chromatic number of `C_4`**: `χ_f(C_4) = 2`. -/
theorem chiF_C4_eq : chiF graphC4 = 2 := by
  let wC4 : Finset (Fin 4) → ℝ := fun I =>
    if I ∈ ({({0, 2} : Finset (Fin 4)), {1, 3}} : Finset (Finset (Fin 4))) then 1 else 0
  have hwC4 : IsFracCover graphC4 wC4 := by
    refine ⟨fun I => by dsimp [wC4]; split_ifs <;> norm_num, fun I hne => ?_, fun v => ?_⟩
    · dsimp [wC4] at hne
      have hmem : I ∈ ({({0, 2} : Finset (Fin 4)), {1, 3}} : Finset (Finset (Fin 4))) := by
        by_contra h; simp [h] at hne
      clear hne; revert I hmem; decide
    · have hcard : ∀ u : Fin 4,
          ((Finset.univ.filter (fun I : Finset (Fin 4) => u ∈ I)).filter
            (fun I : Finset (Fin 4) =>
              I ∈ ({({0, 2} : Finset (Fin 4)), {1, 3}} : Finset (Finset (Fin 4))))).card = 1 := by
        decide
      dsimp [wC4]
      rw [← Finset.sum_filter (p := fun I : Finset (Fin 4) =>
        I ∈ ({({0, 2} : Finset (Fin 4)), {1, 3}} : Finset (Finset (Fin 4))))]
      rw [Finset.sum_const, nsmul_eq_mul, hcard v]
      norm_num
  have hwt : totalWeight wC4 = 2 := by
    unfold totalWeight
    dsimp [wC4]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun I : Finset (Fin 4) =>
        I ∈ ({({0, 2} : Finset (Fin 4)), {1, 3}} : Finset (Finset (Fin 4))))).card = 2 := by
      decide
    rw [hc]; norm_num
  have hup : chiF graphC4 ≤ 2 := by rw [← hwt]; exact chiF_le_totalWeight hwC4
  have hcl : IsClique graphC4 ({0, 1} : Finset (Fin 4)) := by decide
  have hlo : (2 : ℝ) ≤ chiF graphC4 := by
    simpa using clique_le_chiF graphC4_subset hcl
  linarith

end ConcreteGraphs

end ChiGnd
