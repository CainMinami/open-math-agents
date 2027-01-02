import OMAStatements.S_mse_4499061_c2

open ArithmeticFunction OMA.S_mse_4499061_c2

/- 将奇数项的幂按相邻两项配对。 -/
private theorem even_sigma {q k : ℕ} (hq : q.Prime) (ho : Odd q) (hk : Odd k) :
    Even (sigma 1 (q ^ k)) := by
  rw [sigma_one_apply_prime_pow hq]
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero =>
    change Even (∑ i ∈ Finset.range 2, q ^ i)
    rw [geom_sum_two]
    exact ho.add_odd (by decide : Odd (1 : ℕ))
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact ih.add (ho.pow.add_odd ho.pow)

/- 几何级数从首项或末项拆开，分别给出互素性和估计。 -/
private theorem prime_power_sigma {q k : ℕ} (hq : q.Prime) (hk : 0 < k) :
    (q ^ k).Coprime (sigma 1 (q ^ k)) ∧
    q ^ k < sigma 1 (q ^ k) ∧ sigma 1 (q ^ k) < 2 * q ^ k := by
  let s := ∑ i ∈ Finset.range k, q ^ i
  have hs : 0 < s := Finset.sum_pos (fun i _ => pow_pos hq.pos i)
    ⟨0, Finset.mem_range.mpr hk⟩
  have h₁ : sigma 1 (q ^ k) = q * s + 1 :=
    (sigma_one_apply_prime_pow hq).trans geom_sum_succ
  have h₂ : sigma 1 (q ^ k) = q ^ k + s :=
    (sigma_one_apply_prime_pow hq).trans geom_sum_succ'
  constructor
  · rw [h₁]
    exact Nat.Coprime.pow_left k ((Nat.coprime_mul_left_add_right q 1 s).2 (by simp))
  · have := Nat.mul_le_mul_right s hq.two_le
    omega

private theorem index_iff {q k y : ℕ} (hq : q.Prime) (ho : Odd q) (hk : Odd k)
    (hy : 0 < y) (hcop : q.Coprime y) :
    Nat.Perfect (q ^ k * y) ↔ IndexLaw (q ^ k) y := by
  have hQ := pow_pos hq.pos k
  have hc := hcop.pow_left k
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos hQ hy),
    ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc]
  constructor
  · intro h
    obtain ⟨hrel, hlo, hhi⟩ := prime_power_sigma hq hk.pos
    have hdvd : q ^ k ∣ sigma 1 y := by
      apply hrel.dvd_mul_left.mp
      rw [h, ← mul_assoc, mul_comm 2, mul_assoc]
      exact dvd_mul_right _ _
    obtain ⟨d, hd⟩ := hdvd
    have heq : sigma 1 (q ^ k) * d = 2 * y := by
      apply Nat.mul_left_cancel hQ
      calc
        _ = sigma 1 (q ^ k) * sigma 1 y := by rw [hd]; ring
        _ = 2 * (q ^ k * y) := h
        _ = _ := by ring
    have hdy : d ∣ y := by
      obtain ⟨z, hz⟩ := even_sigma hq ho hk
      refine ⟨z, Nat.mul_left_cancel (by decide : 0 < 2) ?_⟩
      rw [← heq, hz]
      ring
    have hg : Nat.gcd y (sigma 1 y) = d := by
      rw [Nat.gcd_comm, hd]
      exact Nat.gcd_mul_of_coprime_of_dvd hc hdy
    unfold IndexLaw
    dsimp only
    rw [hg]
    refine ⟨hd, heq, ?_⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdy hy
    by_cases h1 : d = 1
    · rw [h1, mul_one] at heq
      omega
    · have he := Nat.mul_le_mul_left (sigma 1 (q ^ k)) (show 2 ≤ d by omega)
      omega
  · rintro ⟨hs, ht, _⟩
    rw [hs, mul_left_comm, ht]
    ring

/- 设 a ≤ b。从 n² = Q + ab 得到
   n(b-a) - Q = (n+a)(b-n)，这里在自然数中用移项表达。 -/
private theorem middle_case {n Q a b : ℕ} (hQ : 0 < Q) (hab : a ≤ b)
    (heq : n ^ 2 = Q + a * b) :
    Q < n * (b - a) ↔ a < n ∧ n < b := by
  have ha : a < n := by
    by_contra! h
    have hm := Nat.mul_le_mul h (h.trans hab)
    nlinarith
  have hdiff : n * (b - a) + (n + a) * n = Q + (n + a) * b := by
    have hm := congrArg (n * ·) (Nat.sub_add_cancel hab)
    nlinarith
  constructor
  · intro h
    exact ⟨ha, Nat.lt_of_mul_lt_mul_left (show (n + a) * n < (n + a) * b by omega)⟩
  · rintro ⟨_, hb⟩
    have := Nat.mul_lt_mul_of_pos_left hb (show 0 < n + a by omega)
    omega

private theorem odd_case {q k n : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hk4 : k % 4 = 1) (hn : Odd n) (hc : q.Coprime n)
    (hp : Nat.Perfect (q ^ k * n ^ 2)) :
    IndexLaw (q ^ k) (n ^ 2) ∧
    ∀ r t : ℕ, t.Coprime 2 → n ^ 2 = q ^ k + 2 ^ r * t →
      1 < Nat.gcd (n ^ 2) (sigma 1 (n ^ 2)) ∧
      (q ^ k < n * (max (2 ^ r) t - min (2 ^ r) t) ↔
        min (2 ^ r) t < n ∧ n < max (2 ^ r) t) := by
  have hq' : Odd q := Nat.odd_iff.mpr (by omega)
  have hk' : Odd k := Nat.odd_iff.mpr (by omega)
  have hl := (index_iff hq hq' hk' (pow_pos hn.pos 2) (hc.pow_right 2)).mp hp
  refine ⟨hl, ?_⟩
  intro r t ht heq
  have hpos := Nat.mul_pos (Nat.two_pow_pos r) (Nat.coprime_two_right.mp ht).pos
  refine ⟨hl.2.2.2.mpr (by omega), ?_⟩
  apply middle_case (pow_pos hq.pos k) (min_le_max)
  rw [min_mul_max, heq]

private theorem sigma_two (m : ℕ) : sigma 1 (2 ^ m) = 2 ^ (m + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ 2 (m + 1)]
    have := Nat.two_pow_pos (m + 1)
    omega

private theorem even_case (p : ℕ) (hp : EvenExponent p) :
    let Q := 2 ^ p - 1
    let w := 2 ^ ((p - 1) / 2)
    let a := w + 1
    let b := w - 1
    w ^ 2 = 2 ^ (p - 1) ∧ Even (Q * w ^ 2) ∧ Nat.Perfect (Q * w ^ 2) ∧
    IndexLaw Q (w ^ 2) ∧ Nat.gcd (w ^ 2) (sigma 1 (w ^ 2)) = 1 ∧
    Q = w ^ 2 + a * b ∧ a.Coprime b ∧ b < w ∧ w < a ∧
    a - b = 2 ∧ w * (a - b) < Q := by
  rcases hp with ⟨hp, hp2, hprime⟩
  have hge := hp.two_le
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let Q := 2 ^ p - 1
  let w := 2 ^ ((p - 1) / 2)
  have hw : 1 < w := Nat.one_lt_two_pow (by omega)
  have hw2 : w ^ 2 = 2 ^ (p - 1) := by
    unfold w
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
  have hwEven : Even w := by
    obtain ⟨i, hi⟩ : ∃ i, (p - 1) / 2 = i + 1 := ⟨(p - 1) / 2 - 1, by omega⟩
    exact ⟨2 ^ i, by unfold w; rw [hi, pow_succ, mul_two]⟩
  have hQ : Q + 1 = 2 * w ^ 2 := by
    unfold Q
    rw [Nat.sub_add_cancel (Nat.two_pow_pos p), hw2, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hQodd : Odd Q := Nat.odd_iff.mpr (by omega)
  have hc : Q.Coprime (w ^ 2) := by
    rw [hw2]
    exact (Nat.coprime_two_right.mpr hQodd).pow_right _
  have hs : sigma 1 (w ^ 2) = Q := by
    rw [hw2, sigma_two, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hspr : sigma 1 Q = Q + 1 := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hprime, add_comm]
  have hpos : 0 < w ^ 2 := pow_pos (by omega) _
  have hperf : Nat.Perfect (Q * w ^ 2) := by
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos hprime.pos hpos),
      ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, hs, hspr, hQ]
    ring
  have hl : IndexLaw Q (w ^ 2) := by
    have h := index_iff hprime hQodd (show Odd 1 from odd_one) hpos hc
    rw [pow_one] at h
    exact h.mp hperf
  have hab : (w + 1).Coprime (w - 1) := by
    rw [show w + 1 = 2 + (w - 1) by omega, Nat.coprime_add_self_left,
      Nat.coprime_two_left, Nat.odd_iff]
    obtain ⟨i, hi⟩ := hwEven
    omega
  have hgap : w + 1 - (w - 1) = 2 := by omega
  refine ⟨hw2, (hwEven.pow_of_ne_zero (by decide : 2 ≠ 0)).mul_left Q,
    hperf, hl, hl.2.2.1.mpr (by nlinarith), ?_, hab, by omega, by omega, hgap, ?_⟩
  · change Q = w ^ 2 + (w + 1) * (w - 1)
    have hm := congrArg ((w + 1) * ·) (Nat.sub_add_cancel (show 1 ≤ w by omega))
    nlinarith only [hQ, hm]
  · rw [hgap]
    change w * 2 < Q
    nlinarith only [hQ, hw, Nat.mul_le_mul_left w (show 2 ≤ w from hw)]

theorem OMA.solution : type_of% @OMA.S_mse_4499061_c2.main := by
  refine ⟨fun _ _ _ => index_iff, fun _ _ _ => odd_case, even_case, ?_⟩
  intro transfer
  have h3 : EvenExponent 3 := by norm_num [EvenExponent]
  obtain ⟨_, _, hp, _, _, _, _, hb, ha, _, hlt⟩ := even_case 3 h3
  exact (not_lt_of_ge hlt.le) (transfer 3 h3 hp hb ha)
