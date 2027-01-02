import OMAStatements.S_oeis_a318108

/-! Paired factors scale binomial coefficients modulo prime powers. Vandermonde's identity and
the factorisation of 1 + X^3 rewrite the diagonal as a double binomial sum, whose terms are then
grouped by their common prime-power divisibility. -/

namespace A318108

open Finset Polynomial

lemma prod_shift (c b : ℕ) : ∏ i ∈ Ioc 0 b, (c + i) = b.factorial * (c + b).choose b := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction b with
  | zero => rfl
  | succ b ih => rw [prod_Ioc_succ_top (Nat.zero_le _), ih, Nat.ascFactorial_succ]; ring

lemma filter_mul {p : ℕ} {s t : Finset ℕ} (h : ∀ k, p * k ∈ t ↔ k ∈ s) :
    t.filter (p ∣ ·) = s.image (p * ·) := by
  ext i
  rw [mem_filter, mem_image]
  exact ⟨fun ⟨hi, k, hk⟩ => ⟨k, (h k).1 (hk ▸ hi), hk.symm⟩,
    fun ⟨k, hk, hi⟩ => hi ▸ ⟨(h k).2 hk, dvd_mul_right _ _⟩⟩

def S (p b : ℕ) : Finset ℕ := (Ioc 0 (p * b)).filter (¬p ∣ ·)

lemma product_relation {p : ℕ} (hp : 0 < p) (b c : ℕ) :
    (∏ i ∈ S p b, i) * (p * (c + b)).choose (p * b) =
      (c + b).choose b * ∏ i ∈ S p b, (p * c + i) := by
  have h (d : ℕ) : (p * b).factorial * (p * (d + b)).choose (p * b) =
      p ^ b * b.factorial * ((d + b).choose b * ∏ i ∈ S p b, (p * d + i)) := by
    rw [Nat.mul_add, ← prod_shift, ← prod_filter_mul_prod_filter_not _ (p ∣ ·),
      filter_mul fun k => show p * k ∈ Ioc 0 (p * b) ↔ k ∈ Ioc 0 b by simp [hp],
      prod_image (mul_right_injective₀ hp.ne').injOn]
    simp only [← Nat.mul_add, prod_mul_distrib, prod_const, prod_shift, Nat.card_Ioc, Nat.sub_zero, S]
    ring
  have h0 := h 0
  simp at h0
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ b * b.factorial by positivity)
  rw [← mul_assoc, ← h0, h]

lemma pow_dvd_mul {p n r : ℕ} (h : p ^ r ∣ n) : p ^ (r + 1) ∣ p * n :=
  pow_succ' p r ▸ mul_dvd_mul_left p h

lemma dvd_mul_choose {q A : ℕ} (hA : q ∣ A) (j : ℕ) : q ∣ j * A.choose j := by
  obtain _ | j := j
  · simp
  obtain _ | A := A
  · simp
  rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  exact hA.mul_right _

lemma scaled_choose_mod {p A B r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hA : p ^ r ∣ A) :
    (p * A).choose (p * B) ≡ A.choose B [MOD p ^ (2 * (r + 1))] := by
  obtain h | h := lt_or_ge A B
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left h hp.pos)]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  have hm : ∀ i ∈ S p B, p * B - i ∈ S p B ∧ p * B - (p * B - i) = i ∧ i ≤ p * B := fun i hi => by
    simp only [S, mem_filter, mem_Ioc] at hi ⊢
    obtain ⟨⟨h0, hb⟩, hn⟩ := hi
    have : i ≠ p * B := fun e => hn (e ▸ dvd_mul_right p B)
    exact ⟨⟨by omega, fun e => hn ((Nat.dvd_sub_iff_right hb (dvd_mul_right p B)).1 e)⟩, by omega, hb⟩
  have hsq (f : ℕ → ℕ) : (∏ i ∈ S p B, f i) ^ 2 = ∏ i ∈ S p B, f i * f (p * B - i) := by
    rw [sq, prod_mul_distrib]
    congr 1
    exact prod_nbij' (p * B - ·) (p * B - ·) (fun i hi => (hm i hi).1) (fun i hi => (hm i hi).1)
      (fun i hi => (hm i hi).2.1) (fun i hi => (hm i hi).2.1) fun i hi => by rw [(hm i hi).2.1]
  have hX : (∏ i ∈ S p B, (p * c + i)) ^ 2 ≡ (∏ i ∈ S p B, i) ^ 2 [MOD p ^ 2 * (c + B) * c] := by
    rw [hsq, hsq]
    refine Nat.ModEq.prod fun i hi => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hm i hi).2.2
    rw [hj, Nat.add_sub_cancel_left]
    have e : (p * c + i) * (p * c + j) = p ^ 2 * (c + B) * c * 1 + i * j := by
      rw [show p ^ 2 * (c + B) * c = p * c * (p * B) + (p * c) ^ 2 by ring, hj]; ring
    rw [e]
    exact Nat.ModEq.modulus_mul_add
  have hN : p ^ (2 * (r + 1)) ∣ p ^ 2 * (c + B) * c * (c + B).choose B := by
    rw [show 2 * (r + 1) = 2 + (r + r) by omega, pow_add, pow_add,
      show p ^ 2 * (c + B) * c * (c + B).choose B = p ^ 2 * ((c + B) * (c * (c + B).choose B)) by ring]
    refine mul_dvd_mul_left _ (mul_dvd_mul hA ?_)
    rw [← Nat.choose_symm_add]
    exact dvd_mul_choose hA c
  have h1 : ∏ i ∈ S p B, (p * c + i) ≡ ∏ i ∈ S p B, i [MOD p] :=
    Nat.ModEq.prod fun i _ => Nat.mul_add_mod _ _ _
  have hD : p.Coprime (∏ i ∈ S p B, i) :=
    Nat.Coprime.prod_right fun i hi => hp.coprime_iff_not_dvd.2 (mem_filter.1 hi).2
  have h2 : (∏ i ∈ S p B, (p * c + i) + ∏ i ∈ S p B, i).Coprime p := by
    refine (h1.add_right _).gcd_eq.trans ?_
    rw [← two_mul]
    exact ((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm).mul_left hD.symm
  have key : (c + B).choose B * ∏ i ∈ S p B, (p * c + i) ≡
      (∏ i ∈ S p B, i) * (c + B).choose B [MOD p ^ (2 * (r + 1))] := by
    refine Nat.ModEq.cancel_right_of_coprime (h2.symm.pow_left _) ?_
    convert ((hX.mul_right' ((c + B).choose B)).of_dvd hN).add_right
      ((∏ i ∈ S p B, (p * c + i)) * (∏ i ∈ S p B, i) * (c + B).choose B) using 1 <;> ring
  rw [← product_relation hp.pos] at key
  exact key.cancel_left_of_coprime (hD.pow_left _)

def inner (a b n : ℕ) : ℕ :=
  ∑ i ∈ range (b + 1), (if 3 * i ≤ n then a.choose (n - 3 * i) else 0) * b.choose i

def outer (n : ℕ) : ℕ := ∑ j ∈ range (n + 1), n.choose j ^ 2 * inner (3 * (n - j)) j n

lemma choose_unit {p A j r : ℕ} (hp : p.Prime) (hA : p ^ r ∣ A) (hj : ¬p ∣ j) : p ^ r ∣ A.choose j :=
  ((hp.coprime_iff_not_dvd.2 hj).pow_left r).dvd_of_dvd_mul_left (dvd_mul_choose hA j)

lemma sum_strip {p n m : ℕ} (hp : 0 < p) (f g : ℕ → ℕ)
    (h0 : ∀ j, ¬p ∣ j → f j ≡ 0 [MOD m]) (h1 : ∀ j, f (p * j) ≡ g j [MOD m]) :
    ∑ j ∈ range (p * n + 1), f j ≡ ∑ j ∈ range (n + 1), g j [MOD m] := by
  rw [← sum_filter_add_sum_filter_not _ (p ∣ ·),
    filter_mul fun k => show p * k ∈ range (p * n + 1) ↔ k ∈ range (n + 1) by
      simp [hp],
    sum_image (mul_right_injective₀ hp.ne').injOn, ← add_zero (∑ j ∈ range (n + 1), g j)]
  exact (Nat.ModEq.sum fun j _ => h1 j).add (Nat.ModEq.sum_zero fun j hj => h0 j (mem_filter.1 hj).2)

lemma inner_mod {p A B n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hA : p ^ r ∣ A) (hB : p ^ r ∣ B) :
    inner (p * A) (p * B) (p * n) ≡ inner A B n [MOD p ^ (2 * (r + 1))] := by
  unfold inner
  apply sum_strip hp.pos
  · intro i hi
    split_ifs with h
    · have : ¬p ∣ p * n - 3 * i := fun e => by
        have := (Nat.dvd_sub_iff_right h (dvd_mul_right p n)).1 e
        exact (hp.dvd_mul.1 this).elim (fun e => by have := Nat.le_of_dvd three_pos e; omega) hi
      rw [Nat.modEq_zero_iff_dvd, mul_comm 2, pow_mul, sq]
      exact mul_dvd_mul (choose_unit hp (pow_dvd_mul hA) this) (choose_unit hp (pow_dvd_mul hB) hi)
    · rw [zero_mul]
  · intro i
    simp only [mul_left_comm 3, ← Nat.mul_sub, Nat.mul_le_mul_left_iff hp.pos]
    refine .mul ?_ (scaled_choose_mod hp (by omega) hB)
    split_ifs
    exacts [scaled_choose_mod hp (by omega) hA, rfl]

lemma outer_mod {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p ^ r ∣ n) :
    outer (p * n) ≡ outer n [MOD p ^ (2 * (r + 1))] := by
  unfold outer
  apply sum_strip hp.pos
  · intro j hj
    rw [Nat.modEq_zero_iff_dvd, mul_comm 2, pow_mul]
    exact (pow_dvd_pow_of_dvd (choose_unit hp (pow_dvd_mul hn) hj) 2).mul_right _
  · intro j
    obtain ⟨e, her, he⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right j (p ^ r))
    have hj : p ^ e ∣ j := he ▸ Nat.gcd_dvd_left _ _
    have hl : p ^ (r + 1) ∣ (p * j).gcd (p ^ (r + 1)) * (p * n).choose (p * j) := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_choose (pow_dvd_mul hn) _) (dvd_mul_right _ _)
    rw [pow_succ', Nat.gcd_mul_left, he, mul_assoc] at hl
    replace hl := Nat.dvd_of_mul_dvd_mul_left hp.pos hl
    rw [← pow_mul_pow_sub p her] at hl
    replace hl := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) hl
    have h := (inner_mod hp hp5 (n := n) ((Nat.dvd_sub ((pow_dvd_pow p her).trans hn) hj).mul_left 3)
      hj).mul_left' ((p * n).choose (p * j) ^ 2)
    rw [← Nat.mul_sub, mul_left_comm 3]
    refine (h.of_dvd ?_).trans (((scaled_choose_mod hp (by omega) hn).pow 2).mul_right _)
    rw [show 2 * (r + 1) = (r - e) * 2 + 2 * (e + 1) by omega, pow_add, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hl 2) dvd_rfl

lemma sum_vandermonde (n k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ range (n + 1), n.choose j ^ 2 * j.choose k = n.choose k * (2 * n - k).choose (n - k) := by
  have h0 : ∑ j ∈ range k, n.choose j ^ 2 * j.choose k = 0 :=
    sum_eq_zero fun j hj => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hj), mul_zero]
  rw [show n + 1 = k + (n - k + 1) by omega, sum_range_add, h0, zero_add,
    show 2 * n - k = n - k + n by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [sq, mul_assoc, Nat.choose_mul (Nat.le_add_right k i), Nat.add_sub_cancel_left,
    ← Nat.choose_symm (show k + i ≤ n by omega), Nat.sub_add_eq]
  ring

lemma factorial_term (n k : ℕ) (hk : k ≤ n) :
    (3 * n - 2 * k).factorial / ((n - k).factorial ^ 3 * k.factorial) =
      n.choose k * (2 * n - k).choose (n - k) * (3 * n - 2 * k).choose (n - k) := by
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 3 * n - 2 * k by omega),
    show 3 * n - 2 * k - (n - k) = 2 * n - k by omega,
    ← Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 2 * n - k by omega),
    show 2 * n - k - (n - k) = n by omega, ← Nat.choose_mul_factorial_mul_factorial hk]
  ring

lemma coeff_term (n j : ℕ) (hj : j ≤ n) :
    ((n.choose j ^ 2 * inner (3 * (n - j)) j n : ℕ) : ℤ) = ∑ k ∈ range (n + 1),
      (n.choose j : ℤ) ^ 2 * j.choose k * ((3 * n - 2 * k).choose (n - k) * (-3) ^ k) := by
  have h1 : (((1 + X ^ 3) ^ j * (1 + X) ^ (3 * (n - j)) : ℤ[X])).coeff n =
      inner (3 * (n - j)) j n := by
    rw [add_comm 1 (X ^ 3 : ℤ[X]), add_pow, sum_mul, finsetSum_coeff, inner, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_right_comm, coeff_mul_natCast, coeff_X_pow_mul',
      coeff_one_add_X_pow]
    simp
  have h2 : ((1 + X ^ 3) ^ j * (1 + X) ^ (3 * (n - j)) : ℤ[X]) =
      (-3 * X + (1 + X) ^ 2) ^ j * (1 + X) ^ (j + 3 * (n - j)) := by
    rw [show (1 + X ^ 3 : ℤ[X]) = (-3 * X + (1 + X) ^ 2) * (1 + X) by ring, mul_pow, pow_add,
      mul_assoc]
  rw [Nat.cast_mul, ← h1, h2, add_pow (-3 * X : ℤ[X]), sum_mul, finsetSum_coeff, mul_sum]
  refine (sum_congr rfl fun k hk => ?_).trans
    (sum_subset (range_mono (Nat.succ_le_succ hj)) fun k _ hk => ?_)
  · have := mem_range_succ_iff.1 hk
    rw [show (-3 * X) ^ k * ((1 + X : ℤ[X]) ^ 2) ^ (j - k) * (j.choose k : ℤ[X]) * (1 + X) ^ (j + 3 * (n - j))
        = C ((j.choose k : ℤ) * (-3) ^ k) * (1 + X) ^ (3 * n - 2 * k) * X ^ k by
        rw [show 3 * n - 2 * k = 2 * (j - k) + (j + 3 * (n - j)) by omega]
        simp [pow_add, pow_mul]; ring,
      coeff_mul_X_pow', if_pos (by omega), coeff_C_mul, coeff_one_add_X_pow]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (show j < k by simpa using hk)]
    simp

lemma a_outer (n : ℕ) : (outer n : ℤ) = OMA.S_oeis_a318108.a n := by
  rw [outer, Nat.cast_sum, sum_congr rfl fun j hj => coeff_term n j (mem_range_succ_iff.1 hj),
    sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range_succ_iff.1 hk
  have h : ∑ j ∈ range (n + 1), (n.choose j : ℤ) ^ 2 * j.choose k =
      n.choose k * (2 * n - k).choose (n - k) := mod_cast sum_vandermonde n k hk
  rw [factorial_term n k hk]
  push_cast
  rw [← h, mul_assoc, sum_mul]

end A318108

theorem OMA.solution : type_of% @OMA.S_oeis_a318108.main := by
  intro p n r hp hp5 _ hr
  have h := A318108.outer_mod (n := n * p ^ (r - 1)) hp hp5 (dvd_mul_left _ _)
  rw [mul_left_comm, mul_pow_sub_one hr.ne', Nat.sub_add_cancel hr] at h
  rw [← A318108.a_outer, ← A318108.a_outer]
  exact_mod_cast h
