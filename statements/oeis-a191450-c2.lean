-- corrects: oeis-a191450
import Mathlib

/-!
OEIS A191450 (https://oeis.org/A191450). We combine the Jeffery–Karttunen
formula with the entry's assertion that every positive integer occurs exactly
once. Coordinates start at one. Clearing the denominator makes exactness explicit.
-/
namespace OMA.S_oeis_a191450_c2

def s (m : ℕ) := 3 * m - 1

def root (x : ℕ) : Prop := 0 < x ∧ ∀ m : ℕ, 0 < m → x ≠ s m

noncomputable def D (n k : ℕ) := s^[k - 1] (Nat.nth root (n - 1))

noncomputable def A032766 := Nat.nth (fun x => x % 3 = 0 ∨ x % 3 = 1)

theorem main :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      6 * (D n k : ℤ) = 3 + (2 * (A032766 n : ℤ) - 1) * 3 ^ k) ∧
    (∀ x : ℕ, 0 < x → ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ D p.1 p.2 = x) := by
  sorry

end OMA.S_oeis_a191450_c2
