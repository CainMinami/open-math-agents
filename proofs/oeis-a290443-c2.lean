import OMAStatements.S_oeis_a290443_c2
import Mathlib

namespace OMA.OEISA290443C2

open OMA.S_oeis_a290443_c2

open OMA.S_oeis_a290443_c2

theorem cat_step (n : ℕ) :
    ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
  have h1 : (((n + 1 + 1) * catalan (n + 1) : ℕ) : ℚ) = ((n + 1).centralBinom : ℚ) := by
    rw [succ_mul_catalan_eq_centralBinom]
  have h2 : (((n + 1) * catalan n : ℕ) : ℚ) = (n.centralBinom : ℚ) := by
    rw [succ_mul_catalan_eq_centralBinom]
  have h3 : (((n + 1) * (n + 1).centralBinom : ℕ) : ℚ) =
      ((2 * (2 * n + 1) * n.centralBinom : ℕ) : ℚ) := by
    rw [Nat.succ_mul_centralBinom_succ]
  push_cast at h1 h2 h3
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination ((n : ℚ) + 1) * h1 + h3 - 2 * (2 * (n : ℚ) + 1) * h2

theorem mot_step (k : ℕ) : ((k : ℚ) + 4) * motzkin (k + 2) =
    (2 * (k : ℚ) + 5) * motzkin (k + 1) + 3 * ((k : ℚ) + 1) * motzkin k := by
  have h4 : ((k : ℚ) + 4) ≠ 0 := by positivity
  have m2 : motzkin (k + 2) =
      ((2*(k : ℚ)+5) * motzkin (k+1) + 3*((k : ℚ)+1) * motzkin k) / (k+4 : ℚ) := by
    rw [motzkin]
  rw [m2]
  field_simp

theorem main' : 
    ∀ n : ℕ, 3 ≤ n →
    (n : ℚ)*((n : ℚ)+1)^2*a n - 2*(n : ℚ)*(2*(n : ℚ)-1)^2*a (n-1)
      - 12*((n : ℚ)-2)*(2*(n : ℚ)-1)*(2*(n : ℚ)-3)*a (n-2) = 0
    := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  have e4 : k + 2 - 1 = k + 1 := by omega
  have e5 : k + 1 - 1 = k := by omega
  rw [e1, e2]
  unfold a
  rw [e1, e4, e5]
  have c1 := cat_step (k + 1)
  have c2 := cat_step (k + 2)
  have m := mot_step k
  push_cast at c1 c2 ⊢
  linear_combination ((k : ℚ) + 3) * ((k : ℚ) + 4) * motzkin (k + 2) * c2
    + 2 * ((k : ℚ) + 3) * (2 * (k : ℚ) + 5) * (catalan (k + 2) : ℚ) * m
    + 6 * ((k : ℚ) + 1) * (2 * (k : ℚ) + 5) * motzkin k * c1

end OMA.OEISA290443C2

theorem OMA.solution : type_of% @OMA.S_oeis_a290443_c2.main := by
  exact OMA.OEISA290443C2.main'
