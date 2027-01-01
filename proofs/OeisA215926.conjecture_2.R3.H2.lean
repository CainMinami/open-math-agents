import OMAReductions.R_OeisA215926_conjecture_2_R3

/-!
# Step H2: no `n ≤ 2 ^ m` has `a n = 2 ^ m`

Write `n = 2 ^ j * u` with `u` odd. If `a n = 2 ^ m`, then the smaller deficient number
`2 ^ (m - 1)` is not a valid multiplier, so `2 ^ (m - 1 + j) * u` is deficient. Comparing divisor
sums gives `2 ^ (m + j) * s < s + u`, where `s` is the sum of the proper divisors of `u`.
For `u > 1` we have `s ≥ 1`, so `u ≥ 2 ^ (m + j)`, which exceeds the bound `n ≤ 2 ^ m` by parity.
For `u = 1` the product `a n * n` is a power of two, which is deficient.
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

/-- No power of two takes the value `2 ^ m`. -/
private theorem notPow {m j : ℕ} (h : OeisA215926.a (2 ^ j) = 2 ^ m) : False := by
  have hne : {k : ℕ | k.Deficient ∧ ((k * 2 ^ j).Perfect ∨ (k * 2 ^ j).Abundant)}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    unfold OeisA215926.a at h
    rw [hc, Nat.sInf_empty] at h
    have : 0 < 2 ^ m := by positivity
    omega
  have hmem := (Nat.sInf_mem hne).2
  change ((OeisA215926.a (2 ^ j)) * 2 ^ j).Perfect ∨ ((OeisA215926.a (2 ^ j)) * 2 ^ j).Abundant
    at hmem
  rw [h, ← pow_add] at hmem
  have e := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ (m + j))
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq (le_refl 2)] at e
  have p1 : 2 ^ (m + j + 1) = 2 * 2 ^ (m + j) := by ring
  have p0 : 0 < 2 ^ (m + j) := by positivity
  rcases hmem with q | q
  · have := q.1
    omega
  · have : 2 ^ (m + j) < ∑ i ∈ (2 ^ (m + j)).properDivisors, i := q
    omega

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R3.H2 := by
  unfold OMA.R_OeisA215926_conjecture_2_R3.H2
  intro m n hm hn2 hle h
  obtain ⟨j, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  rcases Nat.lt_or_ge u 2 with q | q
  · have hu1 : u = 1 := by have := hu.pos; omega
    subst hu1
    rw [mul_one] at h
    exact notPow h
  · have k := key hm hu h
    have h1 : 1 ≤ ∑ d ∈ u.properDivisors, d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega))
    have p0 : 1 ≤ 2 ^ (m + j) := Nat.one_le_two_pow
    have hge : 2 ^ (m + j) ≤ u := by
      obtain ⟨x, hx⟩ : ∃ x, ∑ d ∈ u.properDivisors, d = x + 1 :=
        ⟨_, (Nat.sub_add_cancel h1).symm⟩
      rw [hx] at k
      have : x ≤ 2 ^ (m + j) * x := Nat.le_mul_of_pos_left x (by omega)
      rw [mul_add, mul_one] at k
      omega
    have h2 : u ≤ 2 ^ j * u := Nat.le_mul_of_pos_left u (by positivity)
    have h3 : 2 ^ m ≤ 2 ^ (m + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have heq : u = 2 ^ m := by omega
    rw [heq] at hu
    have hev : Even (2 ^ m) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact (Nat.not_even_iff_odd.mpr hu) hev
