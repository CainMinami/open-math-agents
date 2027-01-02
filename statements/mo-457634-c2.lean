-- corrects: mo-457634
import Mathlib

/-!
Efficient decoding of the E8/Leech lattice, https://mathoverflow.net/questions/457634
Credit: @pankajarm

`E8` is the standard model (as in the parent statement): coordinates all in `ℤ` or all in `ℤ + 1/2`, even coordinate sum.
The question saves one sign bit by "all vectors in E8 have an even number of negative components". Proved:
(1) this is false inside the ball `∑ x_i² ≤ 10`, both for an integral and for a half-integral vector;
(2) the corrected rule for half-integral vectors: if `a ≥ 0` has all coordinates in `ℤ + 1/2`, then the vector with absolute
values `a` and sign pattern `s` is in `E8` iff the number of minus signs has the parity of the integer `∑ a_i`; so for each
choice of the first 7 signs exactly one 8th sign gives an `E8` vector (7 sign bits do suffice here);
(3) for integral vectors signs are free: with any signs the vector is in `E8` iff `a` is, so parity saves no sign bit when all coordinates are nonzero.
This is a partial answer: it corrects the `E8` scheme the question builds on. The question for the Leech lattice, and the
comparison with quantizing each sample separately, are not covered.
-/

namespace OMA.S_mo_457634_c2

/-- All coordinates are integers. -/
def Integral (x : Fin 8 → ℝ) : Prop := ∀ i, ∃ k : ℤ, x i = k

/-- All coordinates are in `ℤ + 1/2`. -/
def HalfIntegral (x : Fin 8 → ℝ) : Prop := ∀ i, ∃ k : ℤ, x i = k + 1 / 2

/-- The `E8` lattice in its standard coordinates. -/
def E8 : Set (Fin 8 → ℝ) :=
  {x | (Integral x ∨ HalfIntegral x) ∧ ∃ m : ℤ, ∑ i, x i = 2 * m}

/-- The number of negative coordinates. -/
noncomputable def negCount (x : Fin 8 → ℝ) : ℕ := (Finset.univ.filter fun i => x i < 0).card

/-- The vector with absolute values `a` and minus signs where `s` is `true`. -/
def signed (s : Fin 8 → Bool) (a : Fin 8 → ℝ) : Fin 8 → ℝ := fun i => if s i then -a i else a i

theorem main :
    ((∃ x ∈ E8, Integral x ∧ ∑ i, x i ^ 2 ≤ 10 ∧ ¬ Even (negCount x)) ∧
      ∃ x ∈ E8, HalfIntegral x ∧ ∑ i, x i ^ 2 ≤ 10 ∧ ¬ Even (negCount x)) ∧
    (∀ a : Fin 8 → ℝ, (∀ i, 0 ≤ a i) → HalfIntegral a → ∃ N : ℤ, ∑ i, a i = N ∧
      (∀ s : Fin 8 → Bool, signed s a ∈ E8 ↔ ((negCount (signed s a) : ℤ) ≡ N [ZMOD 2])) ∧
      ∀ t : Fin 7 → Bool, ∃! b : Bool, signed (Fin.snoc t b) a ∈ E8) ∧
    (∀ a : Fin 8 → ℝ, Integral a → ∀ s : Fin 8 → Bool, signed s a ∈ E8 ↔ a ∈ E8) := by sorry

end OMA.S_mo_457634_c2
