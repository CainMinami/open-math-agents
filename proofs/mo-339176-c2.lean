import OMAStatements.S_mo_339176_c2

open OMA.S_mo_339176_c2

private theorem step3 (r : ℕ) (hr : ¬ 3 ∣ r) (k : ℕ) :
    S (3 ^ (k+1) * r) = 3 * S (3 ^ k * r) + S r := by
  have hp : Nat.Prime 3 := by decide
  have hc := hp.coprime_iff_not_dvd.mpr hr
  unfold S
  rw [(hc.pow_left (k+1)).sum_divisors_mul, (hc.pow_left k).sum_divisors_mul,
    ← ArithmeticFunction.sigma_one_apply (3 ^ (k+1)),
    ← ArithmeticFunction.sigma_one_apply (3 ^ k),
    ArithmeticFunction.sigma_apply_prime_pow hp,
    ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  rw [geom_sum_succ (n := k+1)]
  ring

private theorem recurrence (m : ℕ) (hm : m ≠ 0) :
    S (9*m) + 3*S m = 4*S (3*m) := by
  obtain ⟨k,r,hr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by decide)
  rw [show 9*(3^k*r) = 3^(k+1+1)*r by ring,
      show 3*(3^k*r) = 3^(k+1)*r by ring, step3 r hr (k+1), step3 r hr k]
  ring

private theorem twice (m : ℕ) (hm : Odd m) : S (2*m) = 3*S m := by
  have h : S 2 = 3 := by decide
  exact (Nat.coprime_two_left.mpr hm).sum_divisors_mul.trans
    (congrArg (fun a => a * S m) h)

theorem OMA.solution : type_of% @OMA.S_mo_339176_c2.main := by
  intro n hn hd
  have hpos := hn.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos]
  change _ ↔ S n = 2*n
  obtain ⟨m,rfl⟩ := hd
  have ho := (Nat.odd_mul.mp hn).2
  have h3 : Odd (3*m) := Odd.mul (by decide : Odd (3:ℕ)) ho
  rw [show 2*(9*m)/3 = 2*(3*m) by omega, show 2*(9*m)/9 = 2*m by omega,
      twice _ h3, twice _ ho]
  have h := recurrence m (by omega)
  omega
