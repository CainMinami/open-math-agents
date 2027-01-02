import OMAStatements.S_oeis_a259457_c2
import Mathlib

namespace A259457C2

open Polynomial OMA.S_oeis_a259457_c2

/-- The product of the linear forms rX 1, ..., rX N. -/
noncomputable def P (N : ℕ) : Polynomial (Polynomial ℚ) := ∏ i ∈ Finset.Icc 1 N, rX i

theorem P_zero : P 0 = 1 := by simp [P]

theorem P_succ (N : ℕ) : P (N + 1) = P N * rX (N + 1) := by
  unfold P
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem coeff_zero_mul_rX (p : Polynomial (Polynomial ℚ)) (i : ℕ) :
    (p * rX i).coeff 0 = p.coeff 0 * (C (i : ℚ) * X) := by
  simp [rX, mul_add, ← mul_assoc]

theorem coeff_succ_mul_rX (p : Polynomial (Polynomial ℚ)) (i k : ℕ) :
    (p * rX i).coeff (k + 1) =
      p.coeff (k + 1) * (C (i : ℚ) * X) + p.coeff k * C (((i : ℚ) - 1) * (i : ℚ) / 2) := by
  simp [rX, mul_add, ← mul_assoc]

/-- Coefficient of d^0: N! a^N. -/
theorem c0 (N : ℕ) : (P N).coeff 0 = C (N.factorial : ℚ) * X ^ N := by
  induction N with
  | zero => simp [P_zero]
  | succ N ih =>
    rw [P_succ, coeff_zero_mul_rX, ih]
    have h : ((N + 1).factorial : ℚ) = (N.factorial : ℚ) * ((N + 1 : ℕ) : ℚ) := by
      push_cast [Nat.factorial_succ]; ring
    rw [h, C_mul]; ring

/-- Coefficient of d^1, times a: N! N (N-1)/4 a^N. -/
theorem c1 (N : ℕ) :
    (P N).coeff 1 * X = C ((N.factorial : ℚ) * (N : ℚ) * ((N : ℚ) - 1) / 4) * X ^ N := by
  induction N with
  | zero => simp [P_zero, coeff_one]
  | succ N ih =>
    rw [P_succ, coeff_succ_mul_rX, c0]
    have e : ((P N).coeff (0 + 1) * (C ((N + 1 : ℕ) : ℚ) * X) +
        C (N.factorial : ℚ) * X ^ N * C ((((N + 1 : ℕ) : ℚ) - 1) * ((N + 1 : ℕ) : ℚ) / 2)) * X
        = ((P N).coeff 1 * X) * (C ((N + 1 : ℕ) : ℚ) * X) +
        C (N.factorial : ℚ) * X ^ N * C ((((N + 1 : ℕ) : ℚ) - 1) * ((N + 1 : ℕ) : ℚ) / 2) * X := by
      ring
    rw [e, ih]
    have h : (((N + 1).factorial : ℚ) * ((N + 1 : ℕ) : ℚ) * (((N + 1 : ℕ) : ℚ) - 1) / 4)
        = ((N.factorial : ℚ) * (N : ℚ) * ((N : ℚ) - 1) / 4) * ((N + 1 : ℕ) : ℚ)
          + (N.factorial : ℚ) * ((((N + 1 : ℕ) : ℚ) - 1) * ((N + 1 : ℕ) : ℚ) / 2) := by
      push_cast [Nat.factorial_succ]; ring
    rw [h, C_add, C_mul, C_mul]; ring

/-- Coefficient of d^2, times a^2: N! N (N-1) (N-2) (3N-1)/96 a^N. -/
theorem c2 (N : ℕ) :
    (P N).coeff 2 * X ^ 2 =
      C ((N.factorial : ℚ) * (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * (3 * (N : ℚ) - 1) / 96) * X ^ N := by
  induction N with
  | zero => simp [P_zero, coeff_one]
  | succ N ih =>
    rw [P_succ, coeff_succ_mul_rX]
    have e : ((P N).coeff (1 + 1) * (C ((N + 1 : ℕ) : ℚ) * X) +
        (P N).coeff 1 * C ((((N + 1 : ℕ) : ℚ) - 1) * ((N + 1 : ℕ) : ℚ) / 2)) * X ^ 2
        = ((P N).coeff 2 * X ^ 2) * (C ((N + 1 : ℕ) : ℚ) * X) +
        ((P N).coeff 1 * X) * C ((((N + 1 : ℕ) : ℚ) - 1) * ((N + 1 : ℕ) : ℚ) / 2) * X := by
      ring
    rw [e, ih, c1]
    have h : (((N + 1).factorial : ℚ) * ((N + 1 : ℕ) : ℚ) * (((N + 1 : ℕ) : ℚ) - 1) *
          (((N + 1 : ℕ) : ℚ) - 2) * (3 * ((N + 1 : ℕ) : ℚ) - 1) / 96)
        = ((N.factorial : ℚ) * (N : ℚ) * ((N : ℚ) - 1) * ((N : ℚ) - 2) * (3 * (N : ℚ) - 1) / 96)
            * ((N + 1 : ℕ) : ℚ)
          + ((N.factorial : ℚ) * (N : ℚ) * ((N : ℚ) - 1) / 4)
            * ((((N + 1 : ℕ) : ℚ) - 1) * ((N + 1 : ℕ) : ℚ) / 2) := by
      push_cast [Nat.factorial_succ]; ring
    rw [h, C_add, C_mul, C_mul]; ring

/-- The closed form recorded in the entry (G. Fischer, 2024), now proved from the definition. -/
theorem a_closed (n : ℕ) :
    a n = ((n + 3).factorial : ℚ) * ((n : ℚ) + 2) * ((n : ℚ) + 1) * ((n : ℚ) + 3) * (3 * (n : ℚ) + 8) / 96 := by
  have h := congrArg (fun q : Polynomial ℚ => q.coeff (n + 1 + 2)) (c2 (n + 3))
  simp only [coeff_mul_X_pow] at h
  have h' : a n = ((P (n + 3)).coeff 2).coeff (n + 1) := rfl
  rw [h', h, show n + 1 + 2 = n + 3 from rfl, coeff_C_mul_X_pow, if_pos rfl]
  push_cast; ring

end A259457C2

theorem OMA.solution : type_of% @OMA.S_oeis_a259457_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2, A259457C2.a_closed, A259457C2.a_closed, A259457C2.a_closed]
  push_cast [Nat.factorial_succ]
  ring
