import OMAStatements.S_mo_437050

-- Problem: a conjectured formula for A329369 (MathOverflow 437050)
-- Proof idea by codex (channel, 2026-11-29): polynomials G_n with G_0 = 1, G_(2n) = E G_n,
-- G_(2n+1) = -E ((1+X) G_n), where E p = (X p)'. Then
-- (k-1)! T(n,k) = (-1)^wt(n) [X^(k-1)] (1+X) G_n, strong induction with the commutation of E
-- gives the recurrence of a(n) for G_n(-1), and the alternating sum is G_n(-1).

namespace OMA.P437050

open OMA.S_mo_437050 Polynomial

noncomputable def E (p : ℚ[X]) : ℚ[X] := derivative (X * p)

noncomputable def G : ℕ → ℚ[X]
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 1 then -E ((1 + X) * G ((n + 1) / 2)) else E (G ((n + 1) / 2))

theorem G_even (s : ℕ) : G (2 * s) = E (G s) := by
  cases s
  · simp [G, E]
  · rw [Nat.mul_succ, G, if_neg (by omega)]
    congr 2
    omega

theorem G_odd (s : ℕ) : G (2 * s + 1) = -E ((1 + X) * G s) := by
  simp [G, Nat.add_mod, Nat.add_div]

theorem wtS (n : ℕ) : wt (n + 1) = (n + 1) % 2 + wt ((n + 1) / 2) := by
  simp [wt]

theorem cE (p : ℚ[X]) (j : ℕ) : (E p).coeff j = (j + 1) * p.coeff j := by
  rw [E, coeff_derivative, coeff_X_mul, mul_comm]

theorem T_one (n : ℕ) : T n 1 = 1 := by
  cases n <;> simp [T]

theorem key : ∀ n j : ℕ, (j.factorial : ℚ) * T n (j + 1) = (-1) ^ wt n * ((1 + X) * G n).coeff j
  | 0, j => by rcases j with _ | _ | j <;> simp [T, G, wt, coeff_one, coeff_X]
  | n + 1, 0 => by
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with hp | hp <;>
      simpa [T_one, wtS, G, hp, pow_add, cE] using key ((n + 1) / 2) 0
  | n + 1, j + 1 => by
    have h0 := key ((n + 1) / 2) j
    have h1 := key ((n + 1) / 2) (j + 1)
    have h2 := key (n + 1) j
    rw [wtS, G] at h2 ⊢
    rw [T]
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with hp | hp <;>
      simp [Nat.factorial_succ, hp, pow_add, add_mul, cE] at h0 h1 h2 ⊢
    swap
    · linear_combination ((j : ℚ) + 2) * h1 + ((j : ℚ) + 1) * h0
    · have e : (X * E (G ((n + 1) / 2))).coeff j = (j : ℚ) * (X * G ((n + 1) / 2)).coeff j := by
        cases j <;> simp [cE]
      field_simp
      linear_combination ((j : ℚ) + 2) * h1 + (j : ℚ) * h0 - h2 - (-1) ^ wt ((n + 1) / 2) * e

theorem Erec (h : ℕ) (hh : 1 ≤ h) :
    E (G h) = G h + G (h - 2 ^ h.factorization 2) + G (2 * h - 2 ^ h.factorization 2) := by
  rcases Nat.even_or_odd' h with ⟨s, rfl | rfl⟩
  · have hf : (2 * s).factorization 2 = s.factorization 2 + 1 := by
      rw [Nat.factorization_mul two_ne_zero (by omega)]
      simp [Nat.prime_two.factorization_self, add_comm]
    simpa only [hf, pow_succ', ← Nat.mul_sub, G_even, E, mul_add, derivative_add]
      using congrArg E (Erec s (by omega))
  · rw [Nat.factorization_eq_zero_of_not_dvd (by omega), pow_zero, Nat.add_sub_cancel,
      show 2 * (2 * s + 1) - 1 = 2 * (2 * s) + 1 by omega, G_odd, G_odd, G_even]
    simp [E, derivative_mul]
    ring

theorem a_eq (n : ℕ) : (a n : ℚ) = (G n).eval (-1) := by
  induction n using a.induct with
  | case1 => simp [a, G]
  | case2 m h ih => rw [a, G, if_pos h, if_pos h, ih]; simp [E]
  | case3 m h h1 h2 h3 =>
    rw [a, G, if_neg h, if_neg h, Erec _ (by omega), show 2 * ((m + 1) / 2) = m + 1 by omega]
    simp [h1, h2, h3]

theorem degE (p : ℚ[X]) : (E p).natDegree ≤ p.natDegree :=
  (natDegree_derivative_le _).trans (Nat.sub_le_of_le_add (natDegree_mul_le.trans (by simp [add_comm])))

theorem degH (p : ℚ[X]) : ((1 + X) * p).natDegree ≤ p.natDegree + 1 :=
  natDegree_mul_le.trans (by rw [add_comm, add_comm 1, ← C_1, natDegree_X_add_C])

theorem degG : ∀ n : ℕ, (G n).natDegree ≤ wt n
  | 0 => by simp [G]
  | n + 1 => by
    have h := degG ((n + 1) / 2)
    rw [wtS, G]
    split_ifs
    exacts [(natDegree_neg _).trans_le ((degE _).trans ((degH _).trans (by omega))),
      (degE _).trans (by omega)]

end OMA.P437050

open OMA.S_mo_437050 OMA.P437050 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_437050.main := by
  intro n
  have hdeg : (E ((1 + X) * G n)).natDegree < wt n + 2 :=
    Nat.lt_succ_of_le ((degE _).trans ((degH _).trans (Nat.succ_le_succ (degG n))))
  have hev : (E ((1 + X) * G n)).eval (-1) = -(G n).eval (-1) := by
    simp [E]
  rw [a_eq, ← neg_neg (eval _ _), ← hev, eval_eq_sum_range' hdeg, ← Finset.sum_neg_distrib,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [add_comm 1 i, Nat.succ_sub_succ, pow_sub₀ _ (by norm_num) (show i ≤ wt n + 1 by simp at hi; omega),
    Nat.factorial_succ, cE, pow_succ]
  push_cast
  rw [← inv_pow, inv_neg_one]
  have h2 : (-1 : ℚ) ^ wt n * (-1) ^ wt n = 1 := by simp [← mul_pow]
  linear_combination ((i : ℚ) + 1) * (-1) ^ wt n * (-1) ^ i * key n i + ((i : ℚ) + 1) * (-1) ^ i * ((1 + X) * G n).coeff i * h2
