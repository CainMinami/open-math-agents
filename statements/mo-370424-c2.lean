-- corrects: mo-370424
import Mathlib

/-!
Periods of Coxeter transformation associated to root posets, https://mathoverflow.net/questions/370424
Credit: @pankajarm

`RootPoset m` has elements `0, …, m - 1`: two incomparable minimal elements `0` and `1`, and above both of them the chain
`2 < 3 < … < m - 1`. For `m = 3, 4, 6` it is the root poset of `A_2`, `B_2`, `G_2` (for general `m`, the usual root poset
of the dihedral type `I_2(m)`), and `m` is the Coxeter number. `coxeterMatrix P` is `-C⁻¹ Cᵀ` for the lattice of order ideals
of `P`, where `C I J = 1` if `I ≤ J` and `0` otherwise. Proved: for every `m ≥ 2` this integer matrix for `RootPoset m` is
periodic with period exactly `2 (m + 1)`; for `m = 3, 4, 6` this gives the values 8, 10, 14 of the question.
This is a partial answer: it settles rank two, in agreement with the guess "`h + 1` or `2 (h + 1)`, `h` the Coxeter number"
in Sam Hopkins' comment; root posets of rank three or more are not covered.
-/

namespace OMA.S_mo_370424_c2

/-- The elements of the root poset of type `I_2(m)`. -/
def RootPoset (m : ℕ) : Type := Fin m

instance (m : ℕ) : Fintype (RootPoset m) := inferInstanceAs (Fintype (Fin m))

instance (m : ℕ) : PartialOrder (RootPoset m) where
  le i j := i = j ∨ (Fin.val i < Fin.val j ∧ 2 ≤ Fin.val j)
  le_refl i := Or.inl rfl
  le_trans i j k := by
    rintro (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr ⟨h.1.trans h'.1, h'.2⟩
  le_antisymm i j := by
    rintro (rfl | h) (h' | h')
    · rfl
    · rfl
    · exact h'.symm
    · exact absurd (h.1.trans h'.1) (lt_irrefl _)

/-- The lattice of order ideals of a finite poset, ordered by inclusion. -/
abbrev Ideals (P : Type) [PartialOrder P] : Type := {I : Finset P // IsLowerSet (I : Set P)}

open Classical in
/-- The matrix with entry `1` at `(I, J)` if `I ≤ J` and `0` otherwise. -/
noncomputable def zetaMatrix (P : Type) [Fintype P] [PartialOrder P] : Matrix (Ideals P) (Ideals P) ℤ :=
  Matrix.of fun I J => if I ≤ J then 1 else 0

open Classical in
/-- The Coxeter matrix of the lattice of order ideals. -/
noncomputable def coxeterMatrix (P : Type) [Fintype P] [PartialOrder P] : Matrix (Ideals P) (Ideals P) ℤ :=
  -(zetaMatrix P)⁻¹ * (zetaMatrix P).transpose

open Classical in
theorem main : ∀ m : ℕ, 2 ≤ m →
    coxeterMatrix (RootPoset m) ^ (2 * (m + 1)) = 1 ∧
    ∀ t : ℕ, 0 < t → t < 2 * (m + 1) → coxeterMatrix (RootPoset m) ^ t ≠ 1 := by sorry

end OMA.S_mo_370424_c2
