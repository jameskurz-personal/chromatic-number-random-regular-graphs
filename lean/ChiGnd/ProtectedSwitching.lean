module

public import ChiGnd.MasterCoupling
public import ChiGnd.FractionalLP
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

/-!
# Protected Reserve Switching, Sublinear Sandwich Algebra, and Fixed-Ratio Parity

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Companion Lean 4.37.0 formalization for *The Chromatic Number of Dense Random Regular Graphs*
(Sections 4.3, 5, 6, and 7: Theorems 2 and 3, Proposition 4.3, Lemma 7.1, and
`verify_chi_gnd.py` blocks `[1]`, `[7]`, `[8]`, `[9]`, `[10]`).

## Contents
1. **Exact degree preservation under alternating switches**:
   - Protected red/blue 2-switch (4-cycle toggle) preserving every vertex degree, total edge
     count, simplicity, and non-reserve edge status outside `{u, v}`, as an exact involution.
   - Alternating 6-cycle (5-path) switch preserving every vertex degree and total edge count
     as an exact involution.
   - Unit degree transfer (`vw ↦ uw`) shifting `deg u` by `+1`, `deg v` by `-1`, and leaving
     all other degrees unchanged (Lemma 5.2).
2. **Protected reserve switching weight ratio and mass contraction (Section 6.2)**:
   - Exact switching ratio cancellation `F_sw * ρ / (R_sw * (1 - ρ)) = q / (p * (1 - ρ))`.
   - Exact mass upper and lower contraction inequalities from Eq. (6.2) (`m_0 + m_R` and `m_0`).
3. **Sublinear alternating-odds & two-sided binomial-sandwich inequalities (Theorem 3(a), Lemma 7.1)**:
   - Exact alternating-odds relative error `p_eff / p - 1 = r(b - a) / (r(1 + a) + k(1 + b))`.
   - Quantitative relative error bound `|p_eff / p - 1| ≤ 3 ε * r / (r + k)` for `ε ≤ 1/4`.
   - Two-sided binomial sandwich `p(1 - C √(L/d)) ≤ p_eff ≤ p(1 + C √(L/d))`.
4. **Fixed-ratio parity, mask-edge variance, and ceiling colouring lower bound**:
   - Fixed-ratio degree `d = 2 * ⌊p_* n / 2⌋`: unconditional evenness (`Even (n * d)`),
     exact floor equality `2 ⌊p_* n / 2⌋ = ⌊p_* n⌋` under small remainder `< 1`, and
     bounded-gap increment control `|(d' - d) - p_*(n' - n)| < δ / 4` (Theorem 2(d)).
   - Exact mask-edge variance formula in `G_{n,d}` (Proposition 4.3, Eq. (4.6)).
   - Deterministic ceiling colouring lower bound `n - w ≤ k * ℓ` from maximum excess
     independent-set packing `w` (Theorem 2(a)–(b)).
-/

@[expose] public section

namespace ChiGnd

open Finset BigOperators

/-! ## Section 1: Exact Degree Preservation under Alternating Switches -/

section DegreePreservingSwitches

/-- Toggle a set of pairs `S` in edge set `G` via symmetric difference `G ∆ S`. -/
def toggleEdges {n : ℕ} (G S : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  symmDiff G S

/-- Toggling `S` twice is an exact involution. -/
theorem toggleEdges_involutive {n : ℕ} (G S : Finset (Sym2 (Fin n))) :
    toggleEdges (toggleEdges G S) S = G := by
  unfold toggleEdges
  ext e
  simp only [Finset.mem_symmDiff]
  tauto

/-- Edges outside the toggled set `S` are completely untouched. -/
theorem mem_toggleEdges_of_not_mem {n : ℕ} (G S : Finset (Sym2 (Fin n))) {e : Sym2 (Fin n)}
    (he : e ∉ S) : e ∈ toggleEdges G S ↔ e ∈ G := by
  unfold toggleEdges
  simp only [Finset.mem_symmDiff, he, not_false_eq_true, and_true, false_and, or_false]

/-- Adding a disjoint pair set `A` and removing a subset `D` gives `toggleEdges G (D ∪ A)`. -/
lemma toggleEdges_eq_sdiff_union {n : ℕ} {G D A : Finset (Sym2 (Fin n))}
    (hDG : D ⊆ G) (hAG : Disjoint A G) :
    toggleEdges G (D ∪ A) = (G \ D) ∪ A := by
  ext e
  simp only [toggleEdges, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨heG, hnot⟩ | ⟨hDA, henotG⟩)
    · left; exact ⟨heG, fun heD => hnot (Or.inl heD)⟩
    · rcases hDA with heD | heA
      · exact absurd (hDG heD) henotG
      · exact Or.inr heA
  · rintro (⟨heG, henotD⟩ | heA)
    · left
      refine ⟨heG, ?_⟩
      rintro (heD | heA)
      · exact henotD heD
      · exact Finset.disjoint_left.mp hAG heA heG
    · right
      exact ⟨Or.inr heA, fun heG => Finset.disjoint_left.mp hAG heA heG⟩

/-- Degree formula after removing `D ⊆ G` and adding `A` disjoint from `G`:
`deg(G') + deg_D(w) = deg(G) + deg_A(w)`. -/
lemma pairSetDeg_toggle_balance {n : ℕ} {G D A : Finset (Sym2 (Fin n))}
    (hDG : D ⊆ G) (hAG : Disjoint A G) (w : Fin n) :
    pairSetDeg (toggleEdges G (D ∪ A)) w + pairSetDeg D w =
      pairSetDeg G w + pairSetDeg A w := by
  rw [toggleEdges_eq_sdiff_union hDG hAG]
  unfold pairSetDeg
  have hdisj : Disjoint ((G \ D).filter (fun e => w ∈ e)) (A.filter (fun e => w ∈ e)) := by
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    exact Finset.disjoint_left.mp hAG (Finset.mem_filter.mp he2).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).1
  have hfil_union : ((G \ D) ∪ A).filter (fun e => w ∈ e) =
      (G \ D).filter (fun e => w ∈ e) ∪ A.filter (fun e => w ∈ e) := Finset.filter_union _ _ _
  have hdisj2 : Disjoint ((G \ D).filter (fun e => w ∈ e)) (D.filter (fun e => w ∈ e)) := by
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
  have hfil_G : (G \ D).filter (fun e => w ∈ e) ∪ D.filter (fun e => w ∈ e) =
      G.filter (fun e => w ∈ e) := by
    rw [← Finset.filter_union, Finset.sdiff_union_of_subset hDG]
  rw [hfil_union, Finset.card_union_of_disjoint hdisj]
  have hcardG : ((G \ D).filter (fun e => w ∈ e)).card + (D.filter (fun e => w ∈ e)).card =
      (G.filter (fun e => w ∈ e)).card := by
    rw [← Finset.card_union_of_disjoint hdisj2, hfil_G]
  omega

/-- Edge-count balance after removing `D ⊆ G` and adding `A` disjoint from `G`. -/
lemma card_toggle_balance {n : ℕ} {G D A : Finset (Sym2 (Fin n))}
    (hDG : D ⊆ G) (hAG : Disjoint A G) :
    (toggleEdges G (D ∪ A)).card + D.card = G.card + A.card := by
  rw [toggleEdges_eq_sdiff_union hDG hAG]
  have hdisj : Disjoint (G \ D) A :=
    Finset.disjoint_left.mpr fun e he heA => Finset.disjoint_right.mp hAG (Finset.mem_sdiff.mp he).1 heA
  have hsd : (G \ D).card + D.card = G.card := Finset.card_sdiff_add_card_eq_card hDG
  rw [Finset.card_union_of_disjoint hdisj]
  omega

/-- **Protected red/blue 2-switch (Section 6.2 & `verify_chi_gnd.py` `[8]`)**:
Given 4 distinct vertices `u, v, i, j`, replacing edges `{u, v}` (blue) and `{i, j}` (red) with
non-edges `{u, i}` (red) and `{v, j}` (red) preserves EVERY vertex degree, preserves total edge
count, preserves simplicity, and leaves every edge outside the 4-cycle untouched. -/
theorem protected_two_switch_preserves_deg {n : ℕ} {G : Finset (Sym2 (Fin n))}
    (hG : G ⊆ allPairs n) {u v i j : Fin n}
    (huv : u ≠ v) (hui : u ≠ i) (huj : u ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) (hij : i ≠ j)
    (he_uv : s(u, v) ∈ G) (he_ij : s(i, j) ∈ G)
    (hno_ui : s(u, i) ∉ G) (hno_vj : s(v, j) ∉ G) :
    let D : Finset (Sym2 (Fin n)) := {s(u, v), s(i, j)}
    let A : Finset (Sym2 (Fin n)) := {s(u, i), s(v, j)}
    let G' := toggleEdges G (D ∪ A)
    (∀ w : Fin n, pairSetDeg G' w = pairSetDeg G w) ∧
    G'.card = G.card ∧
    G' ⊆ allPairs n := by
  intro D A G'
  have hDG : D ⊆ G := by
    intro e he; simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hAG : Disjoint A G := by
    refine Finset.disjoint_left.mpr fun e he heG => ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> contradiction
  have hD_ne : s(u, v) ≠ s(i, j) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have hA_ne : s(u, i) ≠ s(v, j) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have hdeg_eq : ∀ w : Fin n, pairSetDeg D w = pairSetDeg A w := by
    intro w
    unfold pairSetDeg
    have hD_card : (D.filter (fun e => w ∈ e)).card =
        (if w ∈ s(u, v) then 1 else 0) + (if w ∈ s(i, j) then 1 else 0) := by
      simp only [D, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : w ∈ s(u, v) <;> by_cases h2 : w ∈ s(i, j)
      · simp [h1, h2, hD_ne]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hA_card : (A.filter (fun e => w ∈ e)).card =
        (if w ∈ s(u, i) then 1 else 0) + (if w ∈ s(v, j) then 1 else 0) := by
      simp only [A, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : w ∈ s(u, i) <;> by_cases h2 : w ∈ s(v, j)
      · simp [h1, h2, hA_ne]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hD_card, hA_card]
    simp only [Sym2.mem_iff]
    by_cases hwu : w = u
    · subst hwu; simp [huv, hui, huj]
    · by_cases hwv : w = v
      · subst hwv; simp [Ne.symm huv, hvi, hvj]
      · by_cases hwi : w = i
        · subst hwi; simp [Ne.symm hui, Ne.symm hvi, hij]
        · by_cases hwj : w = j
          · subst hwj; simp [Ne.symm huj, Ne.symm hvj, Ne.symm hij]
          · simp [hwu, hwv, hwi, hwj]
  refine ⟨fun w => ?_, ?_, ?_⟩
  · have hbal := pairSetDeg_toggle_balance hDG hAG w
    have hda := hdeg_eq w
    dsimp only [G']
    omega
  · have hbal := card_toggle_balance hDG hAG
    have hDc : D.card = 2 := Finset.card_pair hD_ne
    have hAc : A.card = 2 := Finset.card_pair hA_ne
    dsimp only [G']
    omega
  · rw [show G' = (G \ D) ∪ A from toggleEdges_eq_sdiff_union hDG hAG]
    refine Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hG) ?_
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact hui⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact hvj⟩

/-- Degree count of a triple of distinct pairs `{e₁, e₂, e₃}` at vertex `w`. -/
lemma pairSetDeg_triple {n : ℕ} {e₁ e₂ e₃ : Sym2 (Fin n)}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (w : Fin n) :
    pairSetDeg ({e₁, e₂, e₃} : Finset (Sym2 (Fin n))) w =
      (if w ∈ e₁ then 1 else 0) + (if w ∈ e₂ then 1 else 0) + (if w ∈ e₃ then 1 else 0) := by
  unfold pairSetDeg
  have hnot1 : e₁ ∉ ({e₂, e₃} : Finset (Sym2 (Fin n))) := by
    simp [h12, h13]
  have hcard_ins : ∀ (e : Sym2 (Fin n)) (S : Finset (Sym2 (Fin n))), e ∉ S →
      ((insert e S).filter (fun x => w ∈ x)).card =
        (if w ∈ e then 1 else 0) + (S.filter (fun x => w ∈ x)).card := by
    intro e S heS
    rw [Finset.filter_insert]
    by_cases hw : w ∈ e
    · rw [ite_eq_left hw, ite_eq_left hw,
        Finset.card_insert_of_notMem (fun h => heS (Finset.mem_filter.mp h).1)]
      omega
    · rw [ite_eq_right hw, ite_eq_right hw, zero_add]
  rw [hcard_ins e₁ {e₂, e₃} hnot1, hcard_ins e₂ {e₃} (by simp [h23])]
  have hsing : (({e₃} : Finset (Sym2 (Fin n))).filter (fun x => w ∈ x)).card =
      if w ∈ e₃ then 1 else 0 := by
    rw [Finset.filter_singleton]
    by_cases hw : w ∈ e₃ <;> simp [hw]
  rw [hsing]
  omega

/-- **Alternating 6-cycle (5-path) switch (Sections 2.3 & 5.1, `verify_chi_gnd.py` `[1]`, `[7]`)**:
Given 6 pairwise distinct vertices `v₀, …, v₅`, toggling an alternating 6-cycle
`{v₀v₁, v₂v₃, v₄v₅} ↔ {v₁v₂, v₃v₄, v₅v₀}` preserves EVERY vertex degree, total edge count,
and simplicity, and is an exact involution. -/
theorem alternating_six_cycle_preserves_deg {n : ℕ} {G : Finset (Sym2 (Fin n))}
    (hG : G ⊆ allPairs n) (v : Fin 6 → Fin n) (hinj : Function.Injective v)
    (he01 : s(v 0, v 1) ∈ G) (he23 : s(v 2, v 3) ∈ G) (he45 : s(v 4, v 5) ∈ G)
    (hno12 : s(v 1, v 2) ∉ G) (hno34 : s(v 3, v 4) ∉ G) (hno50 : s(v 5, v 0) ∉ G) :
    let D : Finset (Sym2 (Fin n)) := {s(v 0, v 1), s(v 2, v 3), s(v 4, v 5)}
    let A : Finset (Sym2 (Fin n)) := {s(v 1, v 2), s(v 3, v 4), s(v 5, v 0)}
    let G' := toggleEdges G (D ∪ A)
    (∀ w : Fin n, pairSetDeg G' w = pairSetDeg G w) ∧
    G'.card = G.card ∧
    G' ⊆ allPairs n := by
  intro D A G'
  have hne : ∀ a b : Fin 6, a ≠ b → v a ≠ v b := fun a b hab h => hab (hinj h)
  have hpair_ne : ∀ a b c d : Fin 6, a ≠ c → a ≠ d → s(v a, v b) ≠ s(v c, v d) := by
    intro a b c d hac had h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hac (hinj h1)
    · exact had (hinj h1)
  have hDG : D ⊆ G := by
    intro e he; simp only [D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hAG : Disjoint A G := by
    refine Finset.disjoint_left.mpr fun e he heG => ?_
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> contradiction
  have hD12 : s(v 0, v 1) ≠ s(v 2, v 3) := hpair_ne 0 1 2 3 (by decide) (by decide)
  have hD13 : s(v 0, v 1) ≠ s(v 4, v 5) := hpair_ne 0 1 4 5 (by decide) (by decide)
  have hD23 : s(v 2, v 3) ≠ s(v 4, v 5) := hpair_ne 2 3 4 5 (by decide) (by decide)
  have hA12 : s(v 1, v 2) ≠ s(v 3, v 4) := hpair_ne 1 2 3 4 (by decide) (by decide)
  have hA13 : s(v 1, v 2) ≠ s(v 5, v 0) := hpair_ne 1 2 5 0 (by decide) (by decide)
  have hA23 : s(v 3, v 4) ≠ s(v 5, v 0) := hpair_ne 3 4 5 0 (by decide) (by decide)
  have hD_card_val : D.card = 3 := by
    simp [D, Finset.card_insert_of_notMem, hD12, hD13, hD23]
  have hA_card_val : A.card = 3 := by
    simp [A, Finset.card_insert_of_notMem, hA12, hA13, hA23]
  have hdeg_eq : ∀ w : Fin n, pairSetDeg D w = pairSetDeg A w := by
    intro w
    dsimp only [D, A]
    rw [pairSetDeg_triple hD12 hD13 hD23 w, pairSetDeg_triple hA12 hA13 hA23 w]
    simp only [Sym2.mem_iff]
    by_cases h0 : w = v 0
    · subst h0; simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
        hne 0 4 (by decide), hne 0 5 (by decide)]
    · by_cases h1 : w = v 1
      · subst h1; simp [hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide),
          hne 1 4 (by decide), hne 1 5 (by decide)]
      · by_cases h2 : w = v 2
        · subst h2; simp [hne 2 0 (by decide), hne 2 1 (by decide), hne 2 3 (by decide),
            hne 2 4 (by decide), hne 2 5 (by decide)]
        · by_cases h3 : w = v 3
          · subst h3; simp [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide),
              hne 3 4 (by decide), hne 3 5 (by decide)]
          · by_cases h4 : w = v 4
            · subst h4; simp [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide),
                hne 4 3 (by decide), hne 4 5 (by decide)]
            · by_cases h5 : w = v 5
              · subst h5; simp [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide),
                  hne 5 3 (by decide), hne 5 4 (by decide)]
              · simp [h0, h1, h2, h3, h4, h5]
  refine ⟨fun w => ?_, ?_, ?_⟩
  · have hbal := pairSetDeg_toggle_balance hDG hAG w
    have hda := hdeg_eq w
    dsimp only [G']
    omega
  · have hbal := card_toggle_balance hDG hAG
    dsimp only [G']
    omega
  · rw [show G' = (G \ D) ∪ A from toggleEdges_eq_sdiff_union hDG hAG]
    refine Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hG) ?_
    intro e he
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact hne 1 2 (by decide)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact hne 3 4 (by decide)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact hne 5 0 (by decide)⟩

/-- **Unit degree transfer (Lemma 5.2 & `verify_chi_gnd.py` `[7]`)**:
Replacing edge `{v, w}` by non-edge `{u, w}` increases `deg u` by 1, decreases `deg v` by 1,
preserves all other vertex degrees, and preserves the total edge count. -/
theorem unit_degree_transfer_shift {n : ℕ} {G : Finset (Sym2 (Fin n))}
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he_vw : s(v, w) ∈ G) (hno_uw : s(u, w) ∉ G) :
    let G' := toggleEdges G ({s(v, w)} ∪ {s(u, w)})
    pairSetDeg G' u = pairSetDeg G u + 1 ∧
    pairSetDeg G' v + 1 = pairSetDeg G v ∧
    (∀ x : Fin n, x ≠ u → x ≠ v → pairSetDeg G' x = pairSetDeg G x) ∧
    G'.card = G.card := by
  intro G'
  have hDG : ({s(v, w)} : Finset (Sym2 (Fin n))) ⊆ G := Finset.singleton_subset_iff.mpr he_vw
  have hAG : Disjoint ({s(u, w)} : Finset (Sym2 (Fin n))) G :=
    Finset.disjoint_singleton_left.mpr hno_uw
  have hdeg_sing : ∀ (a b x : Fin n),
      pairSetDeg ({s(a, b)} : Finset (Sym2 (Fin n))) x = if x = a ∨ x = b then 1 else 0 := by
    intro a b x
    unfold pairSetDeg
    by_cases hx : x = a ∨ x = b
    · rw [ite_eq_left hx]
      have : ({s(a, b)} : Finset (Sym2 (Fin n))).filter (fun e => x ∈ e) = {s(a, b)} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ Sym2.mem_iff.mpr hx⟩⟩
      rw [this, Finset.card_singleton]
    · rw [ite_eq_right hx]
      have : ({s(a, b)} : Finset (Sym2 (Fin n))).filter (fun e => x ∈ e) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hmem⟩
        exact hx (Sym2.mem_iff.mp hmem)
      rw [this, Finset.card_empty]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbal := pairSetDeg_toggle_balance hDG hAG u
    rw [hdeg_sing v w u, hdeg_sing u w u] at hbal
    rw [ite_eq_right (by tauto), ite_eq_left (Or.inl rfl)] at hbal
    dsimp only [G']
    omega
  · have hbal := pairSetDeg_toggle_balance hDG hAG v
    rw [hdeg_sing v w v, hdeg_sing u w v] at hbal
    rw [ite_eq_left (Or.inl rfl), ite_eq_right (by tauto)] at hbal
    dsimp only [G']
    omega
  · intro x hxu hxv
    have hbal := pairSetDeg_toggle_balance hDG hAG x
    rw [hdeg_sing v w x, hdeg_sing u w x] at hbal
    dsimp only [G']
    by_cases hxw : x = w
    · subst hxw
      rw [ite_eq_left (Or.inr rfl), ite_eq_left (Or.inr rfl)] at hbal
      omega
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)] at hbal
      omega
  · have hbal := card_toggle_balance hDG hAG
    rw [Finset.card_singleton, Finset.card_singleton] at hbal
    dsimp only [G']
    omega

end DegreePreservingSwitches

/-! ## Section 2: Protected Switching Ratio and Mass Contraction (Section 6.2) -/

section ProtectedSwitchAlgebra

/-- **Exact protected-switch ratio cancellation (Section 6.2, Eq. (6.1) & `verify_chi_gnd.py` `[8]`)**:
With `F_sw = n^2 * η^3 * (1 - p)^2 * p * ρ` and `R_sw = n^2 * η^3 * (p * ρ)^2 * (1 - p)`,
`F_sw * ρ / (R_sw * (1 - ρ)) = (1 - p) / (p * (1 - ρ))`. -/
theorem protected_switch_ratio_identity {n η p ρ : ℝ}
    (hn : n ≠ 0) (hη : η ≠ 0) (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0)
    (hρ0 : ρ ≠ 0) (hρ1 : 1 - ρ ≠ 0) :
    let F_sw := n ^ 2 * η ^ 3 * (1 - p) ^ 2 * p * ρ
    let R_sw := n ^ 2 * η ^ 3 * (p * ρ) ^ 2 * (1 - p)
    (F_sw * ρ) / (R_sw * (1 - ρ)) = (1 - p) / (p * (1 - ρ)) := by
  intro F_sw R_sw
  dsimp only [F_sw, R_sw]
  field_simp [hn, hη, hp0, hp1, hρ0, hρ1]

/-- **Protected-switch non-blue mass contraction upper bound (Section 6.2, Eq. (6.2))**:
From `m = m₀ + m_B + m_R`, `m₀ ≤ (1 + ε) * ((1 - p)/(p(1 - ρ))) * m_B + δ`, and
`m_R ≤ (ρ/(1 - ρ)) * m_B`, the non-blue mass satisfies
`m₀ + m_R ≤ ((1 - p) + p * ρ + ε * (1 - p)) * m + p * (1 - ρ) * δ`. -/
theorem protected_mass_upper_bound {p ρ ε δ m m₀ m_B m_R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε : 0 ≤ ε) (hm₀ : 0 ≤ m₀) (hmR : 0 ≤ m_R)
    (hsum : m = m₀ + m_B + m_R)
    (h0 : m₀ ≤ (1 + ε) * ((1 - p) / (p * (1 - ρ))) * m_B + δ)
    (hR : m_R ≤ (ρ / (1 - ρ)) * m_B) :
    m₀ + m_R ≤ ((1 - p) + p * ρ + ε * (1 - p)) * m + p * (1 - ρ) * δ := by
  have hden : 0 < p * (1 - ρ) := mul_pos hp0 (by linarith)
  have h1ρ : 0 < 1 - ρ := by linarith
  have h0' : p * (1 - ρ) * m₀ ≤ (1 + ε) * (1 - p) * m_B + p * (1 - ρ) * δ := by
    have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt hden)
    have hsimp : p * (1 - ρ) * ((1 + ε) * ((1 - p) / (p * (1 - ρ))) * m_B + δ) =
        (1 + ε) * (1 - p) * m_B + p * (1 - ρ) * δ := by
      field_simp [ne_of_gt hp0, ne_of_gt h1ρ]
    linarith
  have hR' : p * (1 - ρ) * m_R ≤ p * ρ * m_B := by
    have hmul := mul_le_mul_of_nonneg_left hR (le_of_lt hden)
    have hsimp : p * (1 - ρ) * (ρ / (1 - ρ) * m_B) = p * ρ * m_B := by
      field_simp [ne_of_gt h1ρ]
    linarith
  have hcomb : (1 + ε * (1 - p)) * (m₀ + m_R) ≤
      ((1 - p) + p * ρ + ε * (1 - p)) * m + p * (1 - ρ) * δ := by
    have hB : m_B = m - (m₀ + m_R) := by linarith
    rw [hB] at h0' hR'
    nlinarith
  have hle1 : m₀ + m_R ≤ (1 + ε * (1 - p)) * (m₀ + m_R) := by
    nlinarith [mul_nonneg hε (by linarith : 0 ≤ 1 - p), add_nonneg hm₀ hmR]
  linarith

/-- **Protected-switch absent-mass lower bound (Section 6.2, `paper.tex` line 1118)**:
When reverse switches hold with error `ε ∈ [0, 1)` and violating forward mass `V`,
`m₀ ≥ (1 - ε) * ((1 - p)/(p(1 - ρ))) * (m_B - V) - δ` together with `m_R ≤ (ρ/(1 - ρ)) * m_B`
implies `(1 - p) * (1 - ε) * m - ((1 - p) * (1 - ε) / (1 - ρ)) * V - p * δ ≤ m₀`. -/
theorem protected_mass_lower_bound {p ρ ε δ V m m₀ m_B m_R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ1 : ρ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hm₀ : 0 ≤ m₀)
    (hsum : m = m₀ + m_B + m_R)
    (h0 : (1 - ε) * ((1 - p) / (p * (1 - ρ))) * (m_B - V) - δ ≤ m₀)
    (hR : m_R ≤ (ρ / (1 - ρ)) * m_B) :
    (1 - p) * (1 - ε) * m - ((1 - p) * (1 - ε) / (1 - ρ)) * V - p * δ ≤ m₀ := by
  have hden : 0 < p * (1 - ρ) := mul_pos hp0 (by linarith)
  have h1ρ : 0 < 1 - ρ := by linarith
  have h0' : (1 - ε) * (1 - p) * (m_B - V) - p * (1 - ρ) * δ ≤ p * (1 - ρ) * m₀ := by
    have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt hden)
    have hsimp : p * (1 - ρ) * ((1 - ε) * ((1 - p) / (p * (1 - ρ))) * (m_B - V) - δ) =
        (1 - ε) * (1 - p) * (m_B - V) - p * (1 - ρ) * δ := by
      field_simp [ne_of_gt hp0, ne_of_gt h1ρ]
    linarith
  have hR' : (1 - ρ) * m_R ≤ ρ * m_B := by
    have hmul := mul_le_mul_of_nonneg_left hR (le_of_lt h1ρ)
    have hsimp : (1 - ρ) * (ρ / (1 - ρ) * m_B) = ρ * m_B := by field_simp [ne_of_gt h1ρ]
    linarith
  have hm_B_lower : (1 - ρ) * (m - m₀) ≤ m_B := by
    have : m - m₀ = m_B + m_R := by linarith
    rw [this]
    linarith
  have hmul_c : (1 - ε) * (1 - p) * (1 - ρ) * (m - m₀) ≤ (1 - ε) * (1 - p) * m_B := by
    have hc : 0 ≤ (1 - ε) * (1 - p) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hcomb : (1 - ε) * (1 - p) * (1 - ρ) * m - (1 - ε) * (1 - p) * V - p * (1 - ρ) * δ ≤
      (p * (1 - ρ) + (1 - ε) * (1 - p) * (1 - ρ)) * m₀ := by
    linarith
  have hcoeff : p * (1 - ρ) + (1 - ε) * (1 - p) * (1 - ρ) ≤ 1 - ρ := by
    nlinarith [mul_nonneg hε0 (by linarith : 0 ≤ 1 - p), le_of_lt h1ρ]
  have hcomb2 : (1 - ε) * (1 - p) * (1 - ρ) * m - (1 - ε) * (1 - p) * V - p * (1 - ρ) * δ ≤
      (1 - ρ) * m₀ := by
    nlinarith
  have hdiv : ((1 - ε) * (1 - p) * (1 - ρ) * m - (1 - ε) * (1 - p) * V - p * (1 - ρ) * δ) / (1 - ρ) ≤
      ((1 - ρ) * m₀) / (1 - ρ) :=
    div_le_div_of_nonneg_right hcomb2 (le_of_lt h1ρ)
  have hL : ((1 - ε) * (1 - p) * (1 - ρ) * m - (1 - ε) * (1 - p) * V - p * (1 - ρ) * δ) / (1 - ρ) =
      (1 - p) * (1 - ε) * m - ((1 - p) * (1 - ε) / (1 - ρ)) * V - p * δ := by
    field_simp [ne_of_gt h1ρ]
  have hR_eq : ((1 - ρ) * m₀) / (1 - ρ) = m₀ := by field_simp [ne_of_gt h1ρ]
  linarith

end ProtectedSwitchAlgebra

/-! ## Section 3: Sublinear Alternating-Odds and Binomial-Sandwich Inequalities -/

section SublinearSandwich

/-- **Exact alternating-odds relative error identity (Section 7.1, Lemma 7.1 &
`verify_chi_gnd.py` line 1008)**:
For `r, k > 0` and `1 + a > 0`, `1 + b > 0`, with `p = k / (r + k)` and
`p_eff = k(1 + b) / (r(1 + a) + k(1 + b))`:
`p_eff / p - 1 = r * (b - a) / (r * (1 + a) + k * (1 + b))`. -/
theorem alternating_odds_exact_rel_err {r k a b : ℝ}
    (hr : 0 < r) (hk : 0 < k) (ha : -1 < a) (hb : -1 < b) :
    let p := k / (r + k)
    let p_eff := k * (1 + b) / (r * (1 + a) + k * (1 + b))
    p_eff / p - 1 = r * (b - a) / (r * (1 + a) + k * (1 + b)) := by
  intro p p_eff
  dsimp only [p, p_eff]
  have hrk : r + k ≠ 0 := ne_of_gt (add_pos hr hk)
  have hden : r * (1 + a) + k * (1 + b) ≠ 0 :=
    ne_of_gt (add_pos (mul_pos hr (by linarith)) (mul_pos hk (by linarith)))
  have hk0 : k ≠ 0 := ne_of_gt hk
  field_simp [hrk, hden, hk0]
  ring

/-- **Quantitative alternating-odds relative error bound (Lemma 7.1 & `verify_chi_gnd.py` line 1009)**:
If `|a| ≤ ε`, `|b| ≤ ε`, and `ε ≤ 1 / 4`, then
`|p_eff / p - 1| ≤ 3 * ε * (r / (r + k))`. -/
theorem alternating_odds_rel_err_bound {r k a b ε : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hε : ε ≤ 1 / 4) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    let p := k / (r + k)
    let p_eff := k * (1 + b) / (r * (1 + a) + k * (1 + b))
    |p_eff / p - 1| ≤ 3 * ε * (r / (r + k)) := by
  intro p p_eff
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg a) ha
  have ha_lo : -1 < a := by linarith [(abs_le.mp ha).1]
  have hb_lo : -1 < b := by linarith [(abs_le.mp hb).1]
  have hden_lo : (3 / 4 : ℝ) * (r + k) ≤ r * (1 + a) + k * (1 + b) := by
    have ha' : (3 / 4 : ℝ) ≤ 1 + a := by linarith [(abs_le.mp ha).1]
    have hb' : (3 / 4 : ℝ) ≤ 1 + b := by linarith [(abs_le.mp hb).1]
    nlinarith
  have hden_pos : 0 < r * (1 + a) + k * (1 + b) :=
    lt_of_lt_of_le (by positivity) hden_lo
  have hex := alternating_odds_exact_rel_err hr hk ha_lo hb_lo
  dsimp only [p, p_eff] at hex ⊢
  rw [hex, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos hr]
  have hba : |b - a| ≤ 2 * ε := by
    calc
      |b - a| ≤ |b| + |a| := abs_sub b a
      _ ≤ ε + ε := add_le_add hb ha
      _ = 2 * ε := by ring
  have hnum : r * |b - a| ≤ r * (2 * ε) := mul_le_mul_of_nonneg_left hba (le_of_lt hr)
  have hdiv : r * |b - a| / (r * (1 + a) + k * (1 + b)) ≤
      r * (2 * ε) / ((3 / 4 : ℝ) * (r + k)) := by
    calc
      r * |b - a| / (r * (1 + a) + k * (1 + b))
          ≤ r * (2 * ε) / (r * (1 + a) + k * (1 + b)) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ ≤ r * (2 * ε) / ((3 / 4 : ℝ) * (r + k)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
  have hcoeff : r * (2 * ε) / ((3 / 4 : ℝ) * (r + k)) ≤ 3 * ε * (r / (r + k)) := by
    have hrk : 0 < r + k := add_pos hr hk
    have heq : r * (2 * ε) / ((3 / 4 : ℝ) * (r + k)) = (8 / 3 : ℝ) * ε * (r / (r + k)) := by
      field_simp [ne_of_gt hrk]; ring
    rw [heq]
    have hrrk : 0 ≤ ε * (r / (r + k)) := mul_nonneg hε0 (div_nonneg (le_of_lt hr) (le_of_lt hrk))
    nlinarith
  linarith

/-- **Two-sided binomial-sandwich inequality (Theorem 3(a), Section 7.1)**:
When `|a|, |b| ≤ C₀ * √(L / d) ≤ 1 / 4`, the effective conditional blue probability `p_eff`
lies inside the exact two-sided square-root sandwich
`p * (1 - 3 * C₀ * √(L / d)) ≤ p_eff ≤ p * (1 + 3 * C₀ * √(L / d))`. -/
theorem binomial_sandwich_two_sided {r k a b C₀ L d : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hC₀ : 0 ≤ C₀)
    (hsmall : C₀ * Real.sqrt (L / d) ≤ 1 / 4)
    (ha : |a| ≤ C₀ * Real.sqrt (L / d)) (hb : |b| ≤ C₀ * Real.sqrt (L / d)) :
    let p := k / (r + k)
    let p_eff := k * (1 + b) / (r * (1 + a) + k * (1 + b))
    p * (1 - 3 * C₀ * Real.sqrt (L / d)) ≤ p_eff ∧
    p_eff ≤ p * (1 + 3 * C₀ * Real.sqrt (L / d)) := by
  intro p p_eff
  have hrel := alternating_odds_rel_err_bound hr hk hsmall ha hb
  dsimp only [p, p_eff] at hrel ⊢
  have hp_pos : 0 < k / (r + k) := div_pos hk (add_pos hr hk)
  have hrrk_le1 : r / (r + k) ≤ 1 := by
    rw [div_le_one (add_pos hr hk)]; linarith
  have hε0 : 0 ≤ C₀ * Real.sqrt (L / d) := mul_nonneg hC₀ (Real.sqrt_nonneg _)
  have hrel' : |k * (1 + b) / (r * (1 + a) + k * (1 + b)) / (k / (r + k)) - 1| ≤
      3 * C₀ * Real.sqrt (L / d) := by
    have : 3 * (C₀ * Real.sqrt (L / d)) * (r / (r + k)) ≤ 3 * C₀ * Real.sqrt (L / d) := by
      nlinarith
    linarith
  rcases abs_le.mp hrel' with ⟨hlo, hhi⟩
  constructor
  · have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - 3 * C₀ * Real.sqrt (L / d) ≤
        k * (1 + b) / (r * (1 + a) + k * (1 + b)) / (k / (r + k))) (le_of_lt hp_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hp_pos)] at hmul
  · have hmul := mul_le_mul_of_nonneg_left (by linarith :
        k * (1 + b) / (r * (1 + a) + k * (1 + b)) / (k / (r + k)) ≤
        1 + 3 * C₀ * Real.sqrt (L / d)) (le_of_lt hp_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hp_pos)] at hmul

end SublinearSandwich

/-! ## Section 4: Fixed-Ratio Parity, Mask-Edge Variance, and Ceiling Colouring Bound -/

section FixedRatioAndPacking

/-- Fixed-ratio even degree `d = 2 * ⌊p_* * n / 2⌋` (Theorem 2(d)). -/
noncomputable def fixedRatioDeg (p_star : ℝ) (n : ℕ) : ℕ :=
  2 * Nat.floor (p_star * (n : ℝ) / 2)

/-- `fixedRatioDeg p_* n` is always even, so `n * d` is unconditionally even. -/
theorem fixedRatioDeg_even (p_star : ℝ) (n : ℕ) :
    Even (fixedRatioDeg p_star n) ∧ Even (n * fixedRatioDeg p_star n) := by
  refine ⟨⟨Nat.floor (p_star * (n : ℝ) / 2), ?_⟩, ⟨n * Nat.floor (p_star * (n : ℝ) / 2), ?_⟩⟩
  · unfold fixedRatioDeg; ring
  · unfold fixedRatioDeg; ring

/-- **Exact fixed-ratio floor identity (Theorem 2(d), Section 5.2)**:
Whenever `p_* ≥ 0` and the even-rounding remainder satisfies
`p_* * n - 2 * ⌊p_* * n / 2⌋ < 1`, we have `2 * ⌊p_* * n / 2⌋ = ⌊p_* * n⌋`! -/
theorem fixedRatioDeg_eq_floor {p_star : ℝ} (hp : 0 ≤ p_star) (n : ℕ)
    (hrem : p_star * (n : ℝ) - (fixedRatioDeg p_star n : ℝ) < 1) :
    fixedRatioDeg p_star n = Nat.floor (p_star * (n : ℝ)) := by
  have hnonneg : 0 ≤ p_star * (n : ℝ) := mul_nonneg hp (Nat.cast_nonneg n)
  have hle : (fixedRatioDeg p_star n : ℝ) ≤ p_star * (n : ℝ) := by
    unfold fixedRatioDeg
    push_cast
    have hfl : (Nat.floor (p_star * (n : ℝ) / 2) : ℝ) ≤ p_star * (n : ℝ) / 2 :=
      Nat.floor_le (by linarith)
    linarith
  symm
  rw [Nat.floor_eq_iff hnonneg]
  exact ⟨hle, by linarith⟩

/-- **Bounded-gap rounding increment bound (Section 5.2 & `verify_chi_gnd.py` line 711)**:
If `n` and `n'` both satisfy `0 ≤ p_* n - d < δ / 4` and `0 ≤ p_* n' - d' < δ / 4`, then
`|(d' - d) - p_* * (n' - n)| < δ / 4`. -/
theorem fixed_ratio_step_diff {p_star δ : ℝ} {n n' d d' : ℕ}
    (h1_lo : 0 ≤ p_star * (n : ℝ) - (d : ℝ)) (h1_hi : p_star * (n : ℝ) - (d : ℝ) < δ / 4)
    (h2_lo : 0 ≤ p_star * (n' : ℝ) - (d' : ℝ)) (h2_hi : p_star * (n' : ℝ) - (d' : ℝ) < δ / 4) :
    |((d' : ℝ) - (d : ℝ)) - p_star * ((n' : ℝ) - (n : ℝ))| < δ / 4 := by
  rw [abs_lt]
  constructor <;> linarith

/-- **Exact mask-edge variance covariance algebra (Proposition 4.3, Eq. (4.6))**:
In `G_{n,d}` (`n ≥ 4`), if a mask `J` has `m` pairs, `B` unordered incident pair-pairs
(covariance `-p q / (n - 2)`), and `D` unordered disjoint pair-pairs
(covariance `2 p q / ((n - 2)(n - 3))`), then summing diagonal variance `m * p * q` plus
twice the unordered off-diagonal covariances yields the exact formula
`p * q * (m - 2 B / (n - 2) + 4 D / ((n - 2)(n - 3)))`. -/
theorem exact_mask_edge_variance_algebra {n m B D p q : ℝ}
    (hn2 : n - 2 ≠ 0) (hn3 : n - 3 ≠ 0) :
    m * (p * q) + 2 * (B * (-(p * q) / (n - 2)) + D * (2 * p * q / ((n - 2) * (n - 3)))) =
      p * q * (m - 2 * B / (n - 2) + 4 * D / ((n - 2) * (n - 3))) := by
  field_simp [hn2, hn3]
  ring

/-- **Deterministic ceiling colouring lower bound (Theorem 2(a)–(b), `paper.tex` line 1175 &
`verify_chi_gnd.py` `[9]`)**:
For any proper `k`-colouring `c : Fin n → Fin k` of `G`, if the sum of excesses `(card(C_j) - ℓ)`
over colour classes `C_j` of size `> ℓ` is at most `w`, then `n ≤ k * ℓ + w` (equivalently
`n - w ≤ k * ℓ`, i.e., `k ≥ ⌈(n - w) / ℓ⌉`). -/
theorem colouring_count_ge_ceil_packing {n k ℓ w : ℕ} (c : Fin n → Fin k)
    (hexcess : (∑ j : Fin k, ((Finset.univ.filter (fun v : Fin n => c v = j)).card - ℓ)) ≤ w) :
    n ≤ k * ℓ + w := by
  have hpart : ∑ j : Fin k, (Finset.univ.filter (fun v : Fin n => c v = j)).card = n := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
      (g := c)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_fin] at h
    exact h
  have hclass : ∀ j : Fin k,
      (Finset.univ.filter (fun v : Fin n => c v = j)).card ≤
        ℓ + ((Finset.univ.filter (fun v : Fin n => c v = j)).card - ℓ) := by
    intro j; omega
  calc
    n = ∑ j : Fin k, (Finset.univ.filter (fun v : Fin n => c v = j)).card := hpart.symm
    _ ≤ ∑ j : Fin k, (ℓ + ((Finset.univ.filter (fun v : Fin n => c v = j)).card - ℓ)) :=
      Finset.sum_le_sum fun j _ => hclass j
    _ = (∑ _j : Fin k, ℓ) +
        ∑ j : Fin k, ((Finset.univ.filter (fun v : Fin n => c v = j)).card - ℓ) :=
      Finset.sum_add_distrib
    _ = k * ℓ + ∑ j : Fin k, ((Finset.univ.filter (fun v : Fin n => c v = j)).card - ℓ) := by
      simp
    _ ≤ k * ℓ + w := Nat.add_le_add_left hexcess _

end FixedRatioAndPacking

end ChiGnd
