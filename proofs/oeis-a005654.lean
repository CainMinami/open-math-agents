import OMAStatements.S_oeis_a005654
import Mathlib

open OMA.S_oeis_a005654

def C (n : ℕ) : ℚ := n.centralBinom

theorem b (n : ℕ) : C (n+1) = 2*(2*(n : ℚ)+1)*C n/(n+1) := by
  rw [eq_div_iff (by positivity), mul_comm, C, C]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

theorem c (n : ℕ) (e : 0 < n := by omega) : (((2*n-1).choose n : ℕ) : ℚ) = C n/2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [C, show 2*(k+1)-1 = 2*k+1 by omega, Nat.centralBinom, show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ' (2*k+1) k, ← Nat.choose_symm_half]
  push_cast
  ring

-- Both parity classes reduce to central binomial coefficients.
theorem d (k : ℕ) :
    a (2*k+1) = C (2*k+1)/4 + C k/2 ∧
    a (2*k+2) = C (2*k+2)/4 + C (k+1)/4 := by
  unfold a
  rw [c (2*k+1), c (2*k+2), show 2*k+2-1 = 2*(k+1)-1 by omega,
    show (2*k+2)/2 = k+1 by omega, c (k+1),
    show (2*k+1)/2=k by omega, Nat.add_sub_cancel]
  unfold C Nat.centralBinom
  constructor <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a005654.main := by
  intro n e
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2*m+5 ∨ n = 2*m+6 := ⟨(n-5)/2, by omega⟩ <;>
  simp only [OMA.S_oeis_a005654.residual, Nat.reduceSubDiff] <;>
  simp only [show 2*m+3 = 2*(m+1)+1 by omega,
    show 2*m+4 = 2*(m+1)+2 by omega, show 2*m+5 = 2*(m+2)+1 by omega,
    show 2*m+6 = 2*(m+2)+2 by omega, d] <;>
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd, b] <;>
  push_cast <;> field_simp <;> ring
