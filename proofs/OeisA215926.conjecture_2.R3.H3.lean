import OMAReductions.R_OeisA215926_conjecture_2_R3

/-!
# Step H3: no composite `n` in the prime gap above `2 ^ m` has `a n = 2 ^ m`

By Bertrand's postulate `n < 2 ^ (m + 1)`. Write `n = 2 ^ j * u` with `u` odd. If `a n = 2 ^ m`, then
`2 ^ (m - 1)` is not a valid multiplier, which gives `2 ^ (m + j) * s < s + u` for the sum `s` of the
proper divisors of `u`. If `j ≥ 1` then `s ≥ 1` and `u < 2 ^ m`, a contradiction. If `j = 0` then
`u = n` is an odd composite, so `s ≥ 1 + 3`, and `u < 2 * 2 ^ m` is again too small.
-/

/-- If `a n = 2 ^ m` with `m ≥ 1`, then `2 ^ (m - 1) * n` has divisor sum below twice itself. -/
private theorem below {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) (h : OeisA215926.a n = 2 ^ m) :
    ∑ d ∈ (2 ^ (m - 1) * n).divisors, d < 2 * (2 ^ (m - 1) * n) := by
  have hlt : 2 ^ (m - 1) < OeisA215926.a n := by
    rw [h]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hno := Nat.notMem_of_lt_sInf hlt
  have hdef : (2 ^ (m - 1)).Deficient := by
    unfold Nat.Deficient
    have e := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ (m - 1))
    have hs : ∑ d ∈ (2 ^ (m - 1)).divisors, d = ∑ i ∈ Finset.range (m - 1 + 1), 2 ^ i := by
      rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have g := Nat.geomSum_eq (le_refl 2) (m - 1 + 1)
    have p1 : 2 ^ (m - 1 + 1) = 2 * 2 ^ (m - 1) := by ring
    have p0 : 0 < 2 ^ (m - 1) := by positivity
    rw [hs, g] at e
    omega
  have hN : 0 < 2 ^ (m - 1) * n := by positivity
  have hnd : ¬ ((2 ^ (m - 1) * n).Perfect ∨ (2 ^ (m - 1) * n).Abundant) :=
    fun q => hno ⟨hdef, q⟩
  have e := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ (m - 1) * n)
  by_contra hge
  push_neg at hge
  apply hnd
  rcases Nat.lt_or_ge (2 ^ (m - 1) * n) (∑ i ∈ (2 ^ (m - 1) * n).properDivisors, i) with q | q
  · exact Or.inr q
  · exact Or.inl ⟨by omega, hN⟩

/-- The divisor sum of `2 ^ s * u` for odd `u`. -/
private theorem split (s u : ℕ) (hu : Odd u) :
    ∑ d ∈ (2 ^ s * u).divisors, d + ∑ d ∈ u.divisors, d
      = 2 ^ (s + 1) * ∑ d ∈ u.divisors, d := by
  have hc : Nat.Coprime (2 ^ s) u := Nat.Coprime.pow_left _ hu.coprime_two_left
  have e := hc.sum_divisors_mul
  have hs : ∑ d ∈ (2 ^ s).divisors, d = 2 ^ (s + 1) - 1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have g := Nat.geomSum_eq (le_refl 2) (s + 1)
    rw [g]
    norm_num
  rw [hs] at e
  rw [e, Nat.sub_mul, one_mul]
  exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))

/-- The proper divisors of `u` have a sum below `2 ^ (1 - m) * u`, roughly. -/
private theorem key {m j u : ℕ} (hm : 1 ≤ m) (hu : Odd u)
    (h : OeisA215926.a (2 ^ j * u) = 2 ^ m) :
    2 ^ (m + j) * ∑ d ∈ u.properDivisors, d < ∑ d ∈ u.properDivisors, d + u := by
  have hu0 : 0 < u := hu.pos
  have b := below hm (by positivity) h
  have e : 2 ^ (m - 1) * (2 ^ j * u) = 2 ^ (m - 1 + j) * u := by rw [pow_add]; ring
  rw [e] at b
  have c := split (m - 1 + j) u hu
  have p : 2 ^ (m - 1 + j + 1) = 2 ^ (m + j) := by congr 1; omega
  have p' : 2 * (2 ^ (m - 1 + j) * u) = 2 ^ (m + j) * u := by rw [← p]; ring
  rw [p, Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), mul_add] at c
  rw [p'] at b
  omega

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R3.H3 := by
  unfold OMA.R_OeisA215926_conjecture_2_R3.H3
  intro m n hm hlo hhi hnp h
  have hup : n < 2 * 2 ^ m := by
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (by positivity)
    have h3 : OeisA215926.nextPrimeTwoPow m ≤ p := Nat.sInf_le ⟨h1, hp⟩
    omega
  have hm2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  have hu1 : 1 < u := by
    by_contra hc
    have hu1 : u = 1 := by have := hu.pos; omega
    subst hu1
    rw [mul_one] at hlo hup
    have a1 : m < j := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlo
    have a2 : 2 ^ j < 2 ^ (m + 1) := by rw [pow_succ]; omega
    have a3 : j < m + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp a2
    omega
  have k := key hm hu h
  have hmem1 : 1 ∈ u.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hu1
  rcases Nat.eq_zero_or_pos j with q | q
  · subst q
    rw [pow_zero, one_mul] at hlo hup hnp
    rw [add_zero] at k
    have hs : 4 ≤ ∑ d ∈ u.properDivisors, d := by
      have hmp : u.minFac.Prime := Nat.minFac_prime (by omega)
      have hlt : u.minFac < u := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
      have h2 : u.minFac ≠ 2 := by
        intro e
        have : 2 ∣ u := e ▸ Nat.minFac_dvd u
        exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)
      have h3 : 3 ≤ u.minFac := by have := hmp.two_le; omega
      have hsub : ({1, u.minFac} : Finset ℕ) ⊆ u.properDivisors := by
        intro d hd
        rw [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact hmem1
        · exact Nat.mem_properDivisors.mpr ⟨Nat.minFac_dvd u, hlt⟩
      have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
      rw [Finset.sum_pair (by omega)] at hle
      omega
    obtain ⟨x, hx⟩ : ∃ x, ∑ d ∈ u.properDivisors, d = x + 4 :=
      ⟨_, (Nat.sub_add_cancel hs).symm⟩
    rw [hx, mul_add] at k
    have : 2 * x ≤ 2 ^ m * x := Nat.mul_le_mul_right x hm2
    omega
  · have hs : 1 ≤ ∑ d ∈ u.properDivisors, d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem1
    obtain ⟨x, hx⟩ : ∃ x, ∑ d ∈ u.properDivisors, d = x + 1 :=
      ⟨_, (Nat.sub_add_cancel hs).symm⟩
    rw [hx, mul_add, mul_one] at k
    have p0 : 0 < 2 ^ (m + j) := by positivity
    have h1 : x ≤ 2 ^ (m + j) * x := Nat.le_mul_of_pos_left x p0
    have h2 : 2 * u ≤ 2 ^ j * u := Nat.mul_le_mul_right u (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) q)
    have h3 : 2 ^ m ≤ 2 ^ (m + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
