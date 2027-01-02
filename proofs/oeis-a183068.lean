import OMAStatements.S_oeis_a183068
import Mathlib

namespace A183068R3
open Finset Polynomial Nat

/-- product of `c + x` over the `x < L` not divisible by `p` -/
private def V (p L : ℕ) (c : ℤ) : ℤ := ∏ x ∈ range L, if p ∣ x then 1 else c + x

/-- Key lemma K. -/
private lemma keyK {p s : ℕ} (hp : p.Prime) (hM : 2 < p ^ (s + 1)) (c : ℤ)
    (hc : ((p ^ (s + 1) : ℕ) : ℤ) ∣ c) :
    ((p ^ (s + 1) : ℕ) : ℤ) ^ 2 ∣ V p (p ^ (s + 1)) c - V p (p ^ (s + 1)) 0 := by
  have hev : Even #{j ∈ range (p ^ (s + 1)) | ¬p ∣ j} := by
    simp_rw [← hp.coprime_iff_not_dvd, ← coprime_pow_left_iff s.succ_pos p]
    exact totient_even hM
  have hpM : p ∣ p ^ (s + 1) := dvd_pow_self p s.succ_ne_zero
  set M := p ^ (s + 1)
  have hR : V p M (-M) = V p M 0 := by
    let f : ℕ → ℤ := fun j => if p ∣ j then 1 else j
    calc V p M (-M) = ∏ x ∈ range M, (if ¬p ∣ x then -1 else 1) * f (M - x) := by
          refine prod_congr rfl fun x hx => ?_
          have hx := (mem_range.1 hx).le
          simp only [f, Nat.dvd_sub_iff_right hx hpM, ite_not]
          split_ifs
          · rw [one_mul]
          · push_cast [hx]; ring
      _ = ∏ x ∈ range M, f (x + 1) := by
          rw [prod_mul_distrib, ← prod_filter, prod_const, hev.neg_one_pow, one_mul]
          refine (prod_congr rfl fun x hx => ?_).trans (prod_range_reflect (fun x => f (x + 1)) M)
          rw [mem_range] at hx
          congr 1; omega
      _ = V p M 0 := by
          simpa [V, f, hpM] using (prod_range_succ' f M).symm.trans (prod_range_succ f M)
  let P : ℤ[X] := ∏ x ∈ range M, if p ∣ x then 1 else X + C (x : ℤ)
  have hP : ∀ y, P.eval y = V p M y := fun y => by
    simp only [P, V, eval_prod, apply_ite (eval y), eval_one, eval_add, eval_X, eval_C]
  obtain ⟨k, hk⟩ := P.binomExpansion 0 (-M)
  obtain ⟨l, hl⟩ := P.binomExpansion 0 c
  obtain ⟨t, rfl⟩ := hc
  rw [zero_add, hP, hP, hR] at hk
  rw [zero_add, hP, hP] at hl
  have h : P.derivative.eval 0 = k * M :=
    mul_right_cancel₀ (by omega : (M : ℤ) ≠ 0) (by linear_combination hk)
  exact ⟨k * t + l * t ^ 2, by rw [hl, h]; ring⟩

private lemma V_not_dvd {p : ℕ} (hp : p.Prime) (L : ℕ) : ¬(p : ℤ) ∣ V p L 0 := by
  have hp' := prime_iff_prime_int.1 hp
  rw [V, hp'.dvd_finsetProd_iff]
  rintro ⟨x, _, hx⟩
  split_ifs at hx with h
  exacts [hp'.not_dvd_one hx, h (by simpa [Int.natCast_dvd_natCast] using hx)]

private lemma V_block {p s : ℕ} (hp : p.Prime) (hM : 2 < p ^ (s + 1)) (y : ℕ) :
    V p (p ^ (s + 1) * y) 0 ≡ V p (p ^ (s + 1)) 0 ^ y [ZMOD ((p ^ (s + 1) : ℕ) : ℤ) ^ 2] := by
  induction y with
  | zero => simp [V]
  | succ y ih =>
    have h : V p (p ^ (s + 1) * (y + 1)) 0
        = V p (p ^ (s + 1) * y) 0 * V p (p ^ (s + 1)) (p ^ (s + 1) * y : ℕ) := by
      rw [mul_add_one, V, prod_range_add]
      congr 1
      refine prod_congr rfl fun x _ => ?_
      simp [Nat.dvd_add_right ((dvd_pow_self p s.succ_ne_zero).mul_right y)]
    rw [h, pow_succ (V _ _ _)]
    exact ih.mul (Int.modEq_iff_dvd.2
      (keyK hp hM (p ^ (s + 1) * y : ℕ) (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)))).symm

private lemma V_eq (p L : ℕ) : (L ! : ℤ) = p ^ (L / p) * (L / p)! * V p (L + 1) 0 := by
  induction L with
  | zero => simp [V]
  | succ L ih =>
    rw [show V p (L + 1 + 1) 0 = V p (L + 1) 0 * _ from prod_range_succ _ _, Nat.succ_div,
      factorial_succ, cast_mul, ih]
    split_ifs with h
    · have : L + 1 = p * (L / p + 1) := by rw [← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h]
      rw [pow_succ, factorial_succ]
      nth_rw 1 [this]
      push_cast; ring
    · simp; ring

private lemma fact_split {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((p * m)! : ℤ) = p ^ m * m ! * V p (p * m) 0 := by
  rw [V_eq p, Nat.mul_div_cancel_left m hp]
  simp [V, prod_range_succ]

/-- the summand -/
private def T (N k : ℕ) : ℕ :=
  choose (2 * N) N * (choose N k ^ 2 * choose (2 * N + 2 * k) (2 * k) * choose (2 * k) k)

private lemma T_fact (k d : ℕ) : T (k + d) k * (k ! ^ 4 * d ! ^ 2) = (2 * (k + d) + 2 * k)! := by
  have e := add_choose_mul_factorial_mul_factorial
  rw [add_comm k d, T, ← e (2 * (d + k)), two_mul (d + k), two_mul k, ← e (d + k) (d + k), ← e k k,
    ← e d k]
  ring

private lemma T_ident {p : ℕ} (hp : p.Prime) (j d : ℕ) :
    (T (p * (j + d)) (p * j) : ℤ) * (V p (p * j) 0 ^ 4 * V p (p * d) 0 ^ 2)
      = T (j + d) j * V p (p * (2 * (j + d) + 2 * j)) 0 := by
  have hA := congrArg (Nat.cast : ℕ → ℤ) (T_fact (p * j) (p * d))
  rw [← mul_add, show 2 * (p * (j + d)) + 2 * (p * j) = p * (2 * (j + d) + 2 * j) by ring] at hA
  have hB := congrArg (Nat.cast : ℕ → ℤ) (T_fact j d)
  have := hp.pos
  push_cast [fact_split this] at hA hB
  apply mul_right_cancel₀ (show (p : ℤ) ^ (4 * j + 2 * d) * (j ! ^ 4 * d ! ^ 2) ≠ 0 by positivity)
  linear_combination hA - (p : ℤ) ^ (2 * (j + d) + 2 * j) * V p (p * (2 * (j + d) + 2 * j)) 0 * hB

private lemma dvd_choose_mul {m N : ℕ} (h : m ∣ N) (k : ℕ) : m ∣ choose N k * k := by
  cases k <;> cases N <;> try simp
  rw [← add_one_mul_choose_eq]; exact h.mul_right _

private lemma T_dvd_of {p e N k : ℕ} (h : p ^ e ∣ choose N k) : p ^ (2 * e) ∣ T N k := by
  rw [pow_mul']
  exact (((pow_dvd_pow_of_dvd h 2).mul_right _).mul_right _).mul_left _

private lemma T_dvd_two {e N k : ℕ} (hN : 0 < N) (h : 2 ^ e ∣ choose N k) :
    2 ^ (2 * e + 1) ∣ T N k := by
  rw [pow_succ', pow_mul']
  exact mul_dvd_mul (two_dvd_centralBinom_of_one_le hN)
    (((pow_dvd_pow_of_dvd h 2).mul_right _).mul_right _)

private lemma term_cong {p r j d : ℕ} (hp : p.Prime) (hr : 0 < r) (hQ1 : 0 < j + d)
    (hQ : p ^ (r - 1) ∣ j + d) :
    (p : ℤ) ^ (2 * r) ∣ (T (p * (j + d)) (p * j) : ℤ) - T (j + d) j := by
  have h : ∀ L, IsCoprime (p : ℤ) (V p L 0) := fun L =>
    (prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 (V_not_dvd hp L)
  apply ((h (p * j)).pow_right.mul_right (h (p * d)).pow_right).pow_left.dvd_of_dvd_mul_right
  rw [sub_mul, T_ident hp, ← mul_sub]
  obtain ⟨s, hs, ⟨a, rfl⟩, hC⟩ : ∃ s ≤ r - 1, p ^ s ∣ j ∧ p ^ (r - 1 - s) ∣ choose (j + d) j := by
    by_cases hA : p ^ (r - 1) ∣ j
    · exact ⟨_, le_rfl, hA, by simp⟩
    obtain ⟨s, a, ha, rfl⟩ := exists_eq_pow_mul_and_not_dvd
      (show j ≠ 0 by rintro rfl; exact hA (dvd_zero _)) p hp.ne_one
    have hs : s ≤ r - 1 := le_of_not_ge fun h => hA ((pow_dvd_pow p h).mul_right a)
    refine ⟨s, hs, dvd_mul_right _ _,
      ((hp.coprime_iff_not_dvd.2 ha).pow_left _).dvd_of_dvd_mul_right ?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos s)
    rw [← pow_add, Nat.add_sub_cancel' hs, mul_left_comm]
    exact dvd_choose_mul hQ _
  obtain ⟨b, rfl⟩ := (Nat.dvd_add_right (dvd_mul_right _ a)).1 ((pow_dvd_pow p hs).trans hQ)
  by_cases hc : 2 < p ^ (s + 1)
  · rw [show p * (2 * (p ^ s * a + p ^ s * b) + 2 * (p ^ s * a)) = p ^ (s + 1) * (4 * a + 2 * b) by ring,
      show p * (p ^ s * a) = p ^ (s + 1) * a by ring, show p * (p ^ s * b) = p ^ (s + 1) * b by ring,
      show 2 * r = 2 * (r - 1 - s) + (s + 1) * 2 by omega, pow_add, pow_mul _ (s + 1)]
    exact mul_dvd_mul (mod_cast T_dvd_of hC) (mod_cast
      ((((V_block hp hc a).pow 4).mul ((V_block hp hc b).pow 2)).trans
        (by convert (V_block hp hc (4 * a + 2 * b)).symm using 1; ring)).dvd)
  · obtain rfl : p = 2 := by
      have : p ≤ p ^ (s + 1) := Nat.le_self_pow s.succ_ne_zero p
      have := hp.two_le
      omega
    obtain rfl : s = 0 := by
      have := (Nat.pow_le_pow_iff_right one_lt_two).1 (show 2 ^ (s + 1) ≤ 2 ^ 1 by omega)
      omega
    have hodd : ∀ L, Odd (V 2 L 0) := fun L =>
      Int.not_even_iff_odd.1 fun h => V_not_dvd hp L h.two_dvd
    rw [show 2 * r = 2 * (r - 1) + 1 + 1 by omega, pow_succ]
    exact mul_dvd_mul (mod_cast T_dvd_two hQ1 hC)
      ((hodd _).sub_odd ((hodd _).pow.mul (hodd _).pow)).two_dvd

end A183068R3

open A183068R3 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a183068.main :=
by
  intro p n r hp hn hr
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have ha : ∀ m, OMA.S_oeis_a183068.a m = ∑ k ∈ range (m + 1), T m k := fun _ => mul_sum _ _ _
  rw [Nat.add_sub_cancel, show n * p ^ (r + 1) = p * (n * p ^ r) by ring]
  set Q := n * p ^ r with hQ
  have hQ1 : 0 < Q := Nat.mul_pos hn (pow_pos hp.pos _)
  simp only [ha, Nat.cast_sum]
  rw [← sub_add_sub_cancel _ (∑ j ∈ range (Q + 1), (T (p * Q) (p * j) : ℤ)),
    ← sum_sub_distrib (s := range (Q + 1))]
  apply dvd_add
  · have : (range (p * Q + 1)).filter (p ∣ ·) = (range (Q + 1)).image (p * ·) := by
      ext k
      simp only [mem_filter, mem_image, mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨h, j, rfl⟩
        exact ⟨j, Nat.le_of_mul_le_mul_left h hp.pos, rfl⟩
      · rintro ⟨j, h, rfl⟩
        exact ⟨Nat.mul_le_mul_left p h, dvd_mul_right p j⟩
    rw [← sum_filter_add_sum_filter_not (range (p * Q + 1)) (p ∣ ·), this,
      sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h, add_sub_cancel_left]
    refine dvd_sum fun k hk => mod_cast T_dvd_of
      (((hp.coprime_iff_not_dvd.2 (mem_filter.1 hk).2).pow_left _).dvd_of_dvd_mul_right
        (dvd_choose_mul ?_ k))
    exact ⟨n, by rw [hQ]; ring⟩
  · refine dvd_sum fun j hj => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.1 hj))
    rw [hd]
    exact term_cong hp r.succ_pos (hd ▸ hQ1) (hd ▸ dvd_mul_left _ _)
