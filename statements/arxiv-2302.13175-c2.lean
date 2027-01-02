-- corrects: arxiv-2302.13175
import Mathlib

/-!
Computing excluded minors for classes of matroids representable over partial fields, https://arxiv.org/abs/2302.13175
Nick Brettell and Rudi Pendavingh

Question: the paper lists the excluded minors with at most 15 elements for the class of 2-regular matroids (the list
starts with U_{2,6}, U_{3,6}, U_{4,6}, P_6, F_7, ...) and, in the abstract, "We conjecture that there are no other
excluded minors for the class of 2-regular matroids".

Partial answer: `main` settles the matroids of rank at most 2. Among them U_{2,6} is the only excluded minor for the
class of 2-regular matroids, and a finite matroid of rank at most 2 is 2-regular if and only if it has no minor
isomorphic to U_{2,6}. Rank 3 and more, where the rest of the list lives, is not covered here. The introduction of
the paper says that later work of Brettell, Oxley, Semple and Whittle bounds the size of an excluded minor by 15,
which completes the full conjecture on paper. The rank 2 case is easy and should be regarded as known.

Modelling: the 2-regular partial field is (Q(α, β), ⟨-1, α, β, 1-α, 1-β, α-β⟩). We work in its subring `R2`, the
localisation of Z[α, β] at αβ(1-α)(1-β)(α-β), which contains all entries of matrices over the partial field. M of
rank r is 2-regular if some r × E matrix over `R2` has all r × r subdeterminants in the group or zero, the non-zero
ones being those of the bases of M (the paper uses the reduced form of such a matrix, without an identity block).
Minors, M / C \ D up to equality, are Mathlib's.

The parent stated that maximal ideals of Z[x_1, ..., x_k] have finite residue fields, a lemma of the paper.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2302_13175_c2

open MvPolynomial

/-- The product `αβ(1-α)(1-β)(α-β)` in `Z[α, β]`. -/
noncomputable def disc : MvPolynomial (Fin 2) ℤ :=
  X 0 * X 1 * (1 - X 0) * (1 - X 1) * (X 0 - X 1)

/-- `Z[α, β, 1/(αβ(1-α)(1-β)(α-β))]`. -/
abbrev R2 : Type := Localization.Away disc

/-- The elements `α` and `β` of `R2`. -/
noncomputable def al : R2 := algebraMap (MvPolynomial (Fin 2) ℤ) R2 (X 0)
noncomputable def be : R2 := algebraMap (MvPolynomial (Fin 2) ℤ) R2 (X 1)

/-- The group `⟨-1, α, β, 1-α, 1-β, α-β⟩` of units of `R2`. -/
noncomputable def G2 : Subgroup R2ˣ :=
  Subgroup.closure {u | (u : R2) ∈ ({-1, al, be, 1 - al, 1 - be, al - be} : Set R2)}

/-- `M` is representable over the 2-regular partial field. -/
def TwoRegular {α : Type} (M : Matroid α) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) α R2), M.eRank = r ∧ ∀ e : Fin r → α, (∀ i, e i ∈ M.E) →
    ((A.submatrix id e).det = 0 ∨ ∃ u ∈ G2, (u : R2) = (A.submatrix id e).det) ∧
    ((A.submatrix id e).det ≠ 0 ↔ Function.Injective e ∧ M.IsBase (Set.range e))

/-- `M` is an excluded minor for the class of 2-regular matroids. -/
def IsExcludedMinor {α : Type} (M : Matroid α) : Prop :=
  ¬ TwoRegular M ∧ ∀ N : Matroid α, N <m M → TwoRegular N

/-- `M` is isomorphic to the uniform matroid `U_{2,6}`. -/
def IsU26 {α : Type} (M : Matroid α) : Prop :=
  M.E.encard = 6 ∧ ∀ I ⊆ M.E, (M.Indep I ↔ I.encard ≤ 2)

theorem main : ∀ (α : Type) (M : Matroid α), M.E.Finite → M.eRank ≤ 2 →
    (IsExcludedMinor M ↔ IsU26 M) ∧
    (TwoRegular M ↔ ¬ ∃ N : Matroid α, N ≤m M ∧ IsU26 N) := by sorry

end OMA.S_arxiv_2302_13175_c2
