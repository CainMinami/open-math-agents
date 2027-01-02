-- corrects: mo-294278-c2
import Mathlib

/-!
Full formalization of MathOverflow 294278
(https://mathoverflow.net/questions/294278).

The previous edition `mo-294278-c2` formalized only Question 1 (the claim that
`⟨u, α_j^∨⟩ > -2` for a zero or minuscule weight `u` of a parabolic sub-root
system `Φ_I` in a reduced crystallographic root system). It omitted:

1. Question 3 / Edit 2 (the alcoved polytope conjecture): for any
   crystallographic root system `Φ` spanning a finite-dimensional real inner
   product space `E` and any subspace `U` spanned by a subset of roots, with
   `Φ' = Φ ∩ U`, the alcoved polytope
   `P_Φ' = {v ∈ span ℝ Φ' | ∀ a ∈ Φ', |⟨v, a^∨⟩| ≤ 1}` satisfies
   `P_Φ' ⊆ interior (2 • P_Φ)`.
2. Answer 306166, Lemma 1 (the polar dual formulation): whenever `U ≠ ⊥`, there
   exists `1 ≤ κ < 2` such that `P_Φ' ⊆ κ • P_Φ` and the orthogonal projection
   of `convexHull ℝ Φ^∨` onto `U` is contained in `κ • convexHull ℝ (Φ'^∨)`.
3. Question 2 (a uniform root-theoretic formula for `M_Φ`): for any reduced
   crystallographic root system `Φ` of positive rank `n` with simple basis `b`
   and fundamental weights `ω_j` (`⟨ω_j, b_i^∨⟩ = δ_{ij}`), the quantity
   `M_Φ = -min {⟨u, b_j^∨⟩}` over parabolic subsets `I`, zero or minuscule
   weights `u` of `Φ_I`, and `j : Fin n` equals
   `max {2 - ⟨b_j, b_j⟩ / (2 * ⟨ω_j, ω_j⟩)}` taken over the short simple roots
   `j` (characterized uniformly without naming components by
   `∀ a ∈ Φ_{[n] \ {j}}^+, -1 ≤ ⟨b_j, a^∨⟩`).

The `pairing` and `RootData` definitions are adapted from `mo-294278-c2`.
-/
namespace OMA.S_mo_294278_c3
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The root-coroot pairing `⟨x, a^∨⟩ = 2 ⟨x, a⟩ / ⟨a, a⟩`. -/
noncomputable def pairing (x a : E) : ℝ := 2 * ⟪x, a⟫ / ⟪a, a⟫

/-- The coroot `a^∨ = (2 / ⟨a, a⟩) • a`. -/
noncomputable def coroot (a : E) : E := (2 / ⟪a, a⟫) • a

/-- A crystallographic root system spanning a Euclidean space `E`
(not necessarily reduced). -/
structure CrystRootSystem (R : Finset E) : Prop where
  nonzero : ∀ a ∈ R, a ≠ 0
  span_eq_top : Submodule.span ℝ (R : Set E) = ⊤
  reflect : ∀ a ∈ R, ∀ x ∈ R, x - pairing x a • a ∈ R
  integral : ∀ a ∈ R, ∀ x ∈ R, ∃ k : ℤ, pairing x a = k

/-- A reduced crystallographic root system together with a simple basis `b`,
adapted from `mo-294278-c2`. -/
structure RootData (R : Finset E) {n : ℕ} (b : Module.Basis (Fin n) ℝ E) : Prop where
  nonzero : ∀ a ∈ R, a ≠ 0
  reduced : ∀ a ∈ R, ∀ t : ℝ, t • a ∈ R → t = 1 ∨ t = -1
  reflect : ∀ a ∈ R, ∀ x ∈ R, x - pairing x a • a ∈ R
  integral : ∀ a ∈ R, ∀ x ∈ R, ∃ k : ℤ, pairing x a = k
  simple : ∀ i, b i ∈ R
  signs : ∀ a ∈ R, (∀ i, 0 ≤ b.repr a i) ∨ (∀ i, b.repr a i ≤ 0)

/-- The alcoved polytope `P_S = {v ∈ span ℝ S | ∀ a ∈ S, |⟨v, a^∨⟩| ≤ 1}`. -/
def alcovedPolytope (S : Set E) : Set E :=
  {v : E | v ∈ Submodule.span ℝ S ∧ ∀ a ∈ S, |pairing v a| ≤ 1}

/-- The `j`-th fundamental weight `ω_j`, satisfying `⟨ω_j, b_i^∨⟩ = δ_{ij}`. -/
noncomputable def fundWeight [FiniteDimensional ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (j : Fin n) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (((⟪b j, b j⟫ / 2) • b.coord j).toContinuousLinearMap)

/-- The set of negated pairings `-⟨u, b_j^∨⟩` for `I ⊆ [n]`, `u` zero or a
minuscule weight of `Φ_I`, and `j ∈ [n]`. Its maximum is `M_Φ`. -/
def minusPairings {n : ℕ} (R : Finset E) (b : Module.Basis (Fin n) ℝ E) : Set ℝ :=
  {r : ℝ | ∃ (I : Set (Fin n)) (u : E) (j : Fin n),
    u ∈ Submodule.span ℝ (b '' I) ∧
    (∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1) ∧
    r = -pairing u (b j)}

/-- Uniform component-free characterization of short simple roots: `b j` pairs
at least `-1` with every positive coroot of the maximal parabolic `Φ_{[n] \ {j}}`. -/
def IsShortSimple {n : ℕ} (R : Finset E) (b : Module.Basis (Fin n) ℝ E) (j : Fin n) : Prop :=
  ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' {i | i ≠ j}) →
    (∀ i, 0 ≤ b.repr a i) → -1 ≤ pairing (b j) a

/-- The root-theoretic node constant `2 - ⟨b_j, b_j⟩ / (2 ⟨ω_j, ω_j⟩)`
(equivalently `2 - 1 / (C⁻¹)_{jj}` and `2 ‖π_{U_j}(b_j)‖² / ‖b_j‖²`). -/
noncomputable def nodeConstant [FiniteDimensional ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (j : Fin n) : ℝ :=
  2 - ⟪b j, b j⟫ / (2 * ⟪fundWeight b j, fundWeight b j⟫)

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E), CrystRootSystem R →
      ∀ (X : Set E), X ⊆ (R : Set E) →
        let U : Submodule ℝ E := Submodule.span ℝ X
        let R' : Set E := (R : Set E) ∩ (U : Set E)
        alcovedPolytope R' ⊆ interior ((2 : ℝ) • alcovedPolytope (R : Set E)) ∧
        (X.Nonempty → ∃ κ : ℝ, 1 ≤ κ ∧ κ < 2 ∧
          alcovedPolytope R' ⊆ κ • alcovedPolytope (R : Set E) ∧
          (fun x => (Submodule.orthogonalProjection U x : E)) ''
            convexHull ℝ (coroot '' (R : Set E)) ⊆
            κ • convexHull ℝ (coroot '' R'))) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (n : ℕ) (R : Finset E) (b : Module.Basis (Fin n) ℝ E),
      0 < n → RootData R b →
      ∃ M : ℝ,
        M < 2 ∧
        IsGreatest (minusPairings R b) M ∧
        IsGreatest {c : ℝ | ∃ j : Fin n, IsShortSimple R b j ∧ c = nodeConstant b j} M) := by
  sorry

end OMA.S_mo_294278_c3
