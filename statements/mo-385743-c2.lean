-- corrects: mo-385743
import Mathlib

/-!
Indices of Coxeter groups in themselves, https://mathoverflow.net/questions/385743
Credit: @pankajarm
`main` proves three facts about indices of self-copies. A Euclidean Coxeter group of rank `n` is a semidirect product of
a lattice `ℤ^n` by a finite reflection group `W`; `Affine ρ` is such a product for an arbitrary action `ρ` of a group `W`.
(1) An integer matrix `A` with `det A ≠ 0` that intertwines the action up to an automorphism of `W` gives an injective
endomorphism of `Affine ρ` whose image has index `|det A|`. (2) Hence every `m ^ n` with `m ≥ 1` is the index of a
subgroup isomorphic to the whole group. (3) For the infinite dihedral group (type `W_2` in the question) the indices of
all subgroups isomorphic to the group are exactly the positive integers.
This is a partial answer: the complete list of indices is proved only for the infinite dihedral group; for the other
types (1) and (2) only produce indices. The identification of Coxeter groups with semidirect products is not formalised.
-/

namespace OMA.S_mo_385743_c2

open Matrix

/-- The group `ℤ^n ⋊ W` for an action `ρ` of `W` on `ℤ^n`. -/
abbrev Affine {n : ℕ} {W : Type} [Group W] (ρ : W →* MulAut (Multiplicative (Fin n → ℤ))) : Type :=
  SemidirectProduct (Multiplicative (Fin n → ℤ)) W ρ

/-- Indices of the subgroups of `G` that are isomorphic to `G`. -/
def selfIndices (G : Type) [Group G] : Set ℕ := {k | ∃ H : Subgroup G, Nonempty (H ≃* G) ∧ H.index = k}

theorem main :
    (∀ (n : ℕ) (W : Type) [Group W] (ρ : W →* MulAut (Multiplicative (Fin n → ℤ)))
      (A : Matrix (Fin n) (Fin n) ℤ) (α : W ≃* W), A.det ≠ 0 →
      (∀ (g : W) (v : Fin n → ℤ), A *ᵥ (ρ g (Multiplicative.ofAdd v)).toAdd =
        (ρ (α g) (Multiplicative.ofAdd (A *ᵥ v))).toAdd) →
      ∃ Φ : Affine ρ →* Affine ρ, Function.Injective Φ ∧
        (∀ x, Φ x = ⟨Multiplicative.ofAdd (A *ᵥ x.left.toAdd), α x.right⟩) ∧
        Φ.range.index = A.det.natAbs) ∧
    (∀ (n : ℕ) (W : Type) [Group W] (ρ : W →* MulAut (Multiplicative (Fin n → ℤ))) (m : ℕ), 0 < m →
      m ^ n ∈ selfIndices (Affine ρ)) ∧
    selfIndices (DihedralGroup 0) = {k | 0 < k} := by sorry

end OMA.S_mo_385743_c2
