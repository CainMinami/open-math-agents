import OMAStatements.S_oeis_a100434_c2

-- Upstream: lefttosolve statements/oeis-a100434-c2.lean (declaration OMA.S_oeis_a100434_c2.main)
-- Credit: @TataSatyaPratheek
-- Write P, Q, R, S for A002315, A001541, A075870, A005319 (all with x(m+2) = 6x(m+1) - x(m)).
-- By induction: P(m) + R(m) = Q(m+1), S(m+1) = P(m) + Q(m+1), and R, S are even.
-- The g.f. is the power series of u with u(2m) = (-1)^m Q(m+1), u(2m+1) = (-1)^m S(m+1):
-- multiplying by 1 + 6x^2 + x^4 gives 3 + 4x + x^2, since u(n+4) + 6u(n+2) + u(n) = 0.
-- With s = (-1)^m, the three relations at n = 2m and n = 2m+1 then reduce to linear identities
-- in P(m), Q(m+1), R(m), S(m+1).

namespace OMA.P_oeis_a100434_c2

open OMA.S_oeis_a100434_c2 PowerSeries

theorem rP (m : ℕ) : nsw (m + 2) = 6 * nsw (m + 1) - nsw m := rfl
theorem rQ (m : ℕ) : s1541 (m + 2) = 6 * s1541 (m + 1) - s1541 m := rfl
theorem rR (m : ℕ) : s75870 (m + 2) = 6 * s75870 (m + 1) - s75870 m := rfl
theorem rS (m : ℕ) : s5319 (m + 2) = 6 * s5319 (m + 1) - s5319 m := rfl

theorem I1 : ∀ m : ℕ, (nsw m + s75870 m = s1541 (m + 1) ∧
    nsw (m + 1) + s75870 (m + 1) = s1541 (m + 2)) ∧
    (s5319 (m + 1) = nsw m + s1541 (m + 1) ∧ s5319 (m + 2) = nsw (m + 1) + s1541 (m + 2)) ∧
    (s75870 m % 2 = 0 ∧ s75870 (m + 1) % 2 = 0) ∧ (s5319 m % 2 = 0 ∧ s5319 (m + 1) % 2 = 0)
  | 0 => by decide
  | m + 1 => by
    obtain ⟨⟨_, h2⟩, ⟨_, h4⟩, ⟨_, h6⟩, ⟨_, h8⟩⟩ := I1 m
    have q1 : nsw (m + 2) = 6 * nsw (m + 1) - nsw m := rP m
    have q2 : s1541 (m + 3) = 6 * s1541 (m + 2) - s1541 (m + 1) := rQ (m + 1)
    have q3 : s75870 (m + 2) = 6 * s75870 (m + 1) - s75870 m := rR m
    have q4 : s5319 (m + 3) = 6 * s5319 (m + 2) - s5319 (m + 1) := rS (m + 1)
    have q5 : s1541 (m + 2) = 6 * s1541 (m + 1) - s1541 m := rQ m
    have q6 : s5319 (m + 2) = 6 * s5319 (m + 1) - s5319 m := rS m
    show (_ ∧ nsw (m + 2) + s75870 (m + 2) = s1541 (m + 3)) ∧
      (_ ∧ s5319 (m + 3) = nsw (m + 2) + s1541 (m + 3)) ∧ (_ ∧ s75870 (m + 2) % 2 = 0) ∧
      (_ ∧ s5319 (m + 2) % 2 = 0)
    refine ⟨⟨h2, ?_⟩, ⟨h4, ?_⟩, ⟨h6, ?_⟩, ⟨h8, ?_⟩⟩ <;> omega

/-- The coefficients of the generating function. -/
def u (n : ℕ) : ℤ :=
  if n % 2 = 0 then (-1) ^ (n / 2) * s1541 (n / 2 + 1) else (-1) ^ (n / 2) * s5319 (n / 2 + 1)

theorem ue (n m : ℕ) (h : n = 2 * m) : u n = (-1) ^ m * s1541 (m + 1) := by
  subst h
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  simp only [u, h1, h2, if_true]

theorem uo (n m : ℕ) (h : n = 2 * m + 1) : u n = (-1) ^ m * s5319 (m + 1) := by
  subst h
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [u, h1, h2]

theorem urec (m : ℕ) : u (m + 4) + 6 * u (m + 2) + u m = 0 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [ue _ (k + 2) (by ring), ue _ (k + 1) (by ring), ue _ k rfl]
    have := rQ (k + 1)
    linear_combination ((-1 : ℤ) ^ k) * this
  · rw [uo _ (k + 2) (by ring), uo _ (k + 1) (by ring), uo _ k rfl]
    have := rS (k + 1)
    linear_combination ((-1 : ℤ) ^ k) * this

theorem hser : mk (fun n => (u n : ℚ)) * (1 + 6 * X ^ 2 + X ^ 4) =
    (1 + X) * (3 + X) := by
  have e1 : (1 + 6 * X ^ 2 + X ^ 4 : ℚ⟦X⟧) = 1 + C 6 * X ^ 2 + X ^ 4 := by
    rw [show (C 6 : ℚ⟦X⟧) = 6 from map_ofNat C 6]
  have e2 : ((1 + X) * (3 + X) : ℚ⟦X⟧) = C 3 + C 4 * X + X ^ 2 := by
    rw [show (C 3 : ℚ⟦X⟧) = 3 from map_ofNat C 3, show (C 4 : ℚ⟦X⟧) = 4 from map_ofNat C 4]
    ring
  rw [e1, e2, mul_add, mul_add, mul_one,
    show mk (fun n => (u n : ℚ)) * (C 6 * X ^ 2) = C 6 * (mk (fun n => (u n : ℚ)) * X ^ 2) by ring]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | _ | m
  · norm_num [u, s1541]
  · norm_num [u, s5319]
  · norm_num [u, s1541]
  · norm_num [u, s5319]
  · have h := urec m
    have h' : ((u (m + 4) : ℤ) : ℚ) + 6 * (u (m + 2) : ℚ) + (u m : ℚ) = 0 := by exact_mod_cast h
    simp only [show 2 ≤ m + 1 + 1 + 1 + 1 by omega, show 4 ≤ m + 1 + 1 + 1 + 1 by omega,
      if_true, show m + 1 + 1 + 1 + 1 - 2 = m + 2 by omega, show m + 1 + 1 + 1 + 1 - 4 = m by omega]
    simp only [show m + 1 + 1 + 1 + 1 = m + 4 by omega]
    simp
    linear_combination h'

theorem hA : A = mk (fun n => (u n : ℚ)) := by
  have hD : constantCoeff (1 + 6 * X ^ 2 + X ^ 4 : ℚ⟦X⟧) ≠ 0 := by simp
  unfold A
  rw [← hser, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]

theorem rel (n : ℕ) : c n + d n = e n + f n ∧ e n + f n = g n + u n ∧ c n + d n = b n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨⟨h1, _⟩, ⟨h3, _⟩, ⟨h5, _⟩, ⟨_, h8⟩⟩ := I1 m
    have hu := ue (2 * m) m rfl
    have a1 : 2 * m % 2 = 0 := by omega
    have a2 : 2 * m / 2 = m := by omega
    have a3 : (2 * m + 1) % 2 = 1 := by omega
    have a4 : (2 * m + 1) / 2 = m := by omega
    simp only [c, d, e, f, g, b, hu]
    simp [a1, a2, a3, a4, pow_succ]
    generalize hs : (-1 : ℤ) ^ m = s at *
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] at hs <;> subst hs <;> omega
  · obtain ⟨⟨h1, _⟩, ⟨h3, _⟩, ⟨h5, _⟩, ⟨_, h8⟩⟩ := I1 m
    have hu := uo (2 * m + 1) m rfl
    have a1 : 2 * m % 2 = 0 := by omega
    have a2 : 2 * m / 2 = m := by omega
    have a3 : (2 * m + 1) % 2 = 1 := by omega
    have a4 : (2 * m + 1) / 2 = m := by omega
    have a5 : 2 * m + 1 - 1 = 2 * m := by omega
    simp only [c, d, e, f, g, b, hu]
    simp [a1, a2, a3, a4, a5, pow_succ]
    generalize hs : (-1 : ℤ) ^ m = s at *
    rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] at hs <;> subst hs <;> omega

end OMA.P_oeis_a100434_c2

open OMA.P_oeis_a100434_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a100434_c2.main := by
  intro n
  obtain ⟨r1, r2, r3⟩ := rel n
  rw [hA, PowerSeries.coeff_mk]
  refine ⟨by exact_mod_cast r1, ?_, by exact_mod_cast r3⟩
  rw [r2]
  push_cast
  ring
