-- corrects: mo-339061
import Mathlib

/-!
# Refined Eulerian numbers via multiplicities in inversion sequences

MathOverflow 339061 asks for another combinatorial interpretation of A145271.
Read a word from right to left. At position i (starting at zero) the digit
is in {0,...,i}, as for the number of earlier larger entries of a permutation.
For a word of length n, include every possible digit 0,...,n in the histogram,
even the necessarily absent digit n. Thus an exponent at k counts the digits
occurring exactly k times. The second identity gives the corresponding Taylor
data for the flow in the question (in particular for a smooth inverse with
g = 1/f' and A = f⁻¹).
-/

namespace OMA.S_mo_339061_c2

open MvPolynomial Finset
open scoped ContDiff
noncomputable section

def D : Derivation ℤ (MvPolynomial ℕ ℤ) (MvPolynomial ℕ ℤ) :=
  mkDerivation ℤ fun k => X (k + 1)

def T (p : MvPolynomial ℕ ℤ) := X 0 * D p

def prepend : List ℕ × ℕ ↪ List ℕ :=
  ⟨fun p => p.2 :: p.1, by
    rintro ⟨l,i⟩ ⟨m,j⟩ h
    simp at h
    exact Prod.ext h.2 h.1⟩

def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((words n) ×ˢ range (n + 1)).map prepend

def profile (n : ℕ) (w : List ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ range (n + 1), Finsupp.single (w.count i) 1

theorem main : ∀ n : ℕ,
    (∀ m : ℕ →₀ ℕ, coeff m (T^[n] (X 0)) =
      (((words n).filter fun w => profile n w = m).card : ℤ)) ∧
    (∀ A g : ℝ → ℝ, ContDiff ℝ ∞ g → A 0 = 0 →
      (∀ t, HasDerivAt A (g (A t)) t) →
      iteratedDeriv (n + 1) A 0 =
        ∑ w ∈ words n, ∏ i ∈ range (n + 1), iteratedDeriv (w.count i) g 0) := by
  sorry

end
end OMA.S_mo_339061_c2
