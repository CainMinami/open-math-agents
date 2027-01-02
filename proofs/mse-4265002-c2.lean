import OMAStatements.S_mse_4265002_c2

open ArithmeticFunction

private theorem evenSum (q : ℕ) (hq : Odd q) (m : ℕ) :
    Even (∑ j ∈ Finset.range (2*m+2), q^j) := by
  induction m with
  | zero =>
    simpa [Finset.sum_range_succ] using (show Even (1+q) from Odd.add_odd (by exact ⟨0, rfl⟩) hq)
  | succ m ih =>
    rw [show 2*m.succ+2 = (2*m+2)+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact ih.add (Odd.add_odd hq.pow hq.pow)

theorem OMA.solution : type_of% @OMA.S_mse_4265002_c2.main := by
  intro q k n r t hp hq hk hc ho hperf _ ht hd s a i
  have qp := hp.pos
  have Q : 0 < q^k := by positivity
  have C : (n^2).Coprime (q^k) := (hc.pow_left 2).pow_right k
  have H : s * a = 2 * (q^k * n^2) := by
    unfold s a
    rw [← isMultiplicative_sigma.map_mul_of_coprime C.symm, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul (by obtain ⟨w, hw⟩ := ho; omega)).mp hperf
  have G : s * (q-1) + 1 = q^k * q := by
    unfold s
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa [Nat.sub_add_cancel (show 1 ≤ q from qp)] using geom_sum_mul_add (q-1) (k+1)
  have E : Even s := by
    unfold s
    rw [sigma_one_apply_prime_pow hp, show k+1 = 2*(k/2)+2 by omega]
    apply evenSum
    exact ⟨q/2, by omega⟩
  let b := 2 * (q-1) * n^2
  have L : q^k * (q*a) = q^k * b + a := by
    calc
      _ = (q^k * q) * a := by ring
      _ = (s*a)*(q-1) + a := by rw [← G]; ring
      _ = _ := by rw [H]; unfold b; ring
  have le : b ≤ q*a := Nat.le_of_mul_le_mul_left (by rw [L]; omega) Q
  let j := q*a - b
  have A : a = j * q^k := by
    unfold j
    rw [mul_comm, Nat.mul_sub, L, Nat.add_sub_cancel_left]
  have S : j * s = 2 * n^2 := by
    apply Nat.eq_of_mul_eq_mul_left Q
    calc
      _ = s * a := by rw [A]; ring
      _ = _ := by rw [H]; ring
  have D : j ∣ n^2 := by
    obtain ⟨u, hu⟩ := E
    exact ⟨u, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (by rw [← S, hu]; ring)⟩
  have I : i = j := by
    apply Nat.dvd_antisymm
    · have ia : i ∣ a := Nat.gcd_dvd_right _ _
      have inn : i ∣ n^2 := Nat.gcd_dvd_left _ _
      exact Nat.dvd_sub (dvd_mul_of_dvd_right ia q) (dvd_mul_of_dvd_right inn _)
    · exact Nat.dvd_gcd D (by rw [A]; exact dvd_mul_right _ _)
  rw [I]
  refine ⟨A, ho.of_dvd_nat (dvd_mul_of_dvd_right D _), ?_, ?_⟩
  · let d := Nat.gcd j t
    have dn : d ∣ n^2 := dvd_trans (Nat.gcd_dvd_left j t) D
    have dq : d ∣ q^k := by
      rw [hd] at dn
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right j t) (2^r))).mpr dn
    exact Nat.eq_one_of_dvd_one (C.gcd_eq_one ▸ Nat.dvd_gcd dn dq : d ∣ 1)
  · change j^2 * s = _
    calc
      _ = j * (j*s) := by ring
      _ = _ := by rw [S, hd, A, pow_succ]; ring
