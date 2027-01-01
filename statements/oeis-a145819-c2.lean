-- corrects: oeis-a145819
import Mathlib

/-!
Vladimir Shevelev's minimality conjecture, https://oeis.org/A145819.
The base-four digits 0 and 1 occupy only even zero-based binary positions.
Thus 2*d+1 and 4*d+1 give precisely A145812 and A145818 respectively.
As in the source formula a(r)+a(s), no inequality between indices is imposed.
Consequently a competing sequence can be replaced by its support without
losing sums or increasing counts. An infinite support can be enumerated in
increasing order, and a finite support necessarily misses large even numbers.
The reference count retains both occurrences of 1.
-/
namespace OMA.S_oeis_a145819_c2

def Digits (d : ℕ) : Prop := ∀ k : ℕ, d / 4 ^ k % 4 ≤ 1

def terms : Set ℕ := {n | ∃ d : ℕ, Digits d ∧ (n = 2*d+1 ∨ n = 4*d+1)}

noncomputable def countA145819 (x : ℕ) : ℕ :=
  (terms ∩ Set.Iic x).ncard + (if 1 ≤ x then 1 else 0)

theorem main :
    ∀ S : Set ℕ,
      (∀ s ∈ S, 0 < s) →
      (∀ x : ℕ, 1 ≤ x → (S ∩ Set.Iic x).ncard ≤ countA145819 x) →
      (∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (S ∩ Set.Iic x).ncard < countA145819 x) →
      ∃ N : ℕ, 0 < N ∧ Even N ∧ ¬ ∃ s ∈ S, ∃ t ∈ S, s + t = N := by
  sorry

end OMA.S_oeis_a145819_c2
