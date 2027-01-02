import OMAReductions.R_mo_44865_R2

-- Reduction mo-44865.R2.H2.R2 of step mo-44865.R2.H2
-- Credit: @Cameron-Lyons

/-!
# Divisor-product records and two arithmetic gap estimates

Theorems seven_records, square_iff, square_predecessor, prime_ceiling,
lcm_of_power, exponent_order, sparse_records and squarefree_records are
unconditional. In particular, among records where the largest prime
factor repeats, only 4, 8, 18, 36, 72, 108 and 600 occur. Every positive
square outside {1, 4, 36} has a strictly better predecessor. This proves
a strict version of Conjecture 1 in S. K. Jensen, On an extended divisor
product summatory function (June 2023), p. 7.
https://www.simonjensen.com/pdf/On_an_extended_divisor_product_summatory_function.pdf

The proof exchanges one or two prime factors, accounting for the loss in
size by an integer power comparison. To control inversions of exponents,
large prime powers force entire initial segments of divisors. The lower
bound on their least common multiple reduces the remaining inversions to
a small finite table.

The general equivalence is conditional. H1 is a bounded integer test with
the restrictions proved here. H2 compares the length of a later interval
of constant maximal divisor count to the gap between the two best distinct
counts. The split uses a binary cutoff to separate these two computations.
-/

namespace OMA.R_mo_44865_R2_H2_R2

open OMA.S_mo_44865 (d p IsFullyComposite IsLargelyComposite)

lemma product_sq (n : ℕ) : (p n)^2 = n ^ d n := by
  have eq : (∏ j ∈ n.divisors, n / j) = p n := by
    exact (Nat.prod_divisorsAntidiagonal (n := n) (fun _ j => j)).symm.trans
      (Nat.prod_divisorsAntidiagonal' (n := n) (fun _ j => j))
  rw [sq]
  calc
    _ = ∏ j ∈ n.divisors, j * (n / j) := by
      rw [Finset.prod_mul_distrib, eq]
      rfl
    _ = ∏ _j ∈ n.divisors, n :=
      Finset.prod_congr rfl (fun _ hj => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj))
    _ = n ^ d n := Finset.prod_const _

lemma d_pos {n : ℕ} (hn : 0 < n) : 0 < d n :=
  Finset.card_pos.mpr ⟨n, Nat.mem_divisors_self n hn.ne'⟩

lemma forward {n : ℕ} (h : IsLargelyComposite n) : IsFullyComposite n := by
  intro m hm lt
  apply (Nat.pow_le_pow_iff_left (show (2 : ℕ) ≠ 0 by decide)).mp
  rw [product_sq, product_sq]
  exact (Nat.pow_le_pow_left lt.le (d m)).trans (Nat.pow_le_pow_right (by omega) (h m hm lt))

lemma weak_compare {n m : ℕ} (h : IsFullyComposite n) (hm : 0 < m) (hlt : m < n) :
    m ^ d m ≤ n ^ d n := by
  rw [← product_sq, ← product_sq]
  exact Nat.pow_le_pow_left (h m hm hlt) 2

lemma score_test {n m k : ℕ} (h : IsFullyComposite n) (hm : 0 < m) (hlt : m < n)
    (gain : (k+1) * d n ≤ k * d m) (cost : n ^ k < m ^ (k+1)) : False := by
  have ht : n ^ (k * d n) < m ^ (k * d m) := by
    rw [pow_mul]
    exact (Nat.pow_lt_pow_left cost (d_pos (hm.trans hlt)).ne').trans_le (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hm gain)
  rw [mul_comm k, mul_comm k, pow_mul, pow_mul] at ht
  exact ht.not_ge (Nat.pow_le_pow_left (weak_compare h hm hlt) k)

lemma exchange {r s x k : ℕ} (h : IsFullyComposite (r*x)) (hx : 0 < x)
    (hs : 0 < s) (lt : s < r) (gain : (k+1) * d (r*x) ≤ k * d (s*x))
    (cost : r^k < s^(k+1)*x) : False := by
  refine score_test h (Nat.mul_pos hs hx) (Nat.mul_lt_mul_of_pos_right lt hx) gain ?_
  rw [mul_pow, mul_pow, pow_succ x, mul_comm (x^k), ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right cost (pow_pos hx _)

lemma d_factor {x q : ℕ} (hq : q.Prime) (hn : ¬ q ∣ x) (a : ℕ) :
    d (q^a * x) = (a+1) * d x := by
  have hc := (hq.coprime_pow_of_not_dvd (m := a) hn).symm
  unfold d
  rw [hc.card_divisors_mul, Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]

lemma d_pow_mul {q x : ℕ} (hq : q.Prime) (hx : 0 < x) (i : ℕ) :
    (x.factorization q + 1) * d (q^i*x) = (x.factorization q + 1 + i) * d x := by
  obtain ⟨a, y, hy, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' q hq.ne_one
  have hy' : y ≠ 0 := by rintro rfl; simp at hx
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hy', Finsupp.add_apply,
    Nat.factorization_pow_self hq, Nat.factorization_eq_zero_of_not_dvd hy, add_zero,
    ← mul_assoc, ← pow_add, d_factor hq hy, d_factor hq hy]
  ring

lemma d_mul {q x : ℕ} (hq : q.Prime) (hx : 0 < x) :
    (x.factorization q + 1) * d (q*x) = (x.factorization q + 2) * d x := by
  simpa using d_pow_mul hq hx 1

lemma d_fresh {q x : ℕ} (hq : q.Prime) (hn : ¬ q ∣ x) :
    d (q*x) = 2 * d x := by simpa using d_factor hq hn 1

lemma val_mul {q x : ℕ} (hq : q.Prime) (hx : 0 < x) :
    (q*x).factorization q = 1 + x.factorization q := by
  rw [Nat.factorization_mul hq.ne_zero hx.ne', Finsupp.add_apply, hq.factorization_self]

lemma val_other {q r x : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) (hx : 0 < x) :
    (q*x).factorization r = x.factorization r := by
  have h : ¬ r ∣ q := fun ht => hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp ht).symm
  rw [Nat.factorization_mul hq.ne_zero hx.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h, zero_add]

lemma upper {q x a : ℕ} (hq : q.Prime) (hx : 0 < x) (ha : a ≤ x.factorization q) :
    (a+1) * d (q*x) ≤ (a+2) * d x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (x.factorization q))
  rw [mul_left_comm, d_mul hq hx, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

lemma lower {q x a : ℕ} (hq : q.Prime) (hx : 0 < x) (ha : x.factorization q ≤ a)
    (i : ℕ) : (a+1+i) * d x ≤ (a+1) * d (q^i*x) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (x.factorization q))
  rw [mul_left_comm _ _ (d (q^i*x)), d_pow_mul hq hx, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_right i ha])

lemma one_lower {q x a : ℕ} (hq : q.Prime) (hx : 0 < x) (ha : x.factorization q ≤ a) :
    (a+2) * d x ≤ (a+1) * d (q*x) := by simpa using lower hq hx ha 1

lemma pair_gain {r t q x : ℕ} (hr : r.Prime) (ht : t.Prime) (hq : q.Prime)
    (hne : r ≠ t) (hx : 0 < x) (hf : ¬ q ∣ x)
    (ha : 3 ≤ x.factorization r) (hb : 1 ≤ x.factorization t) :
    16 * d (r*t*x) ≤ 15 * d (q*x) := by
  have ht' := upper ht hx hb
  have hr' := upper hr (Nat.mul_pos ht.pos hx) (a := 3) (by
    rwa [val_other ht hr (Ne.symm hne) hx])
  rw [mul_assoc, d_fresh hq hf]
  omega

lemma single_gain {t u x a b i k : ℕ} (ht : t.Prime) (hu : u.Prime)
    (hx : 0 < x) (hb : b ≤ x.factorization t) (ha : x.factorization u ≤ a)
    (scale : (k+1) * (b+2) * (a+1) ≤ k * (b+1) * (a+1+i)) :
    (k+1) * d (t*x) ≤ k * d (u^i*x) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (b+1)*(a+1) by positivity)
  calc
    _ = ((k+1)*(a+1))*((b+1)*d (t*x)) := by ring
    _ ≤ ((k+1)*(a+1))*((b+2)*d x) := Nat.mul_le_mul_left _ (upper ht hx hb)
    _ = ((k+1)*(b+2)*(a+1))*d x := by ring
    _ ≤ (k*(b+1)*(a+1+i))*d x := Nat.mul_le_mul_right _ scale
    _ = (k*(b+1))*((a+1+i)*d x) := by ring
    _ ≤ (k*(b+1))*((a+1)*d (u^i*x)) := Nat.mul_le_mul_left _ (lower hu hx ha i)
    _ = _ := by ring

lemma fresh_pair {n r t q : ℕ} (hn : 0 < n) (hr : r.Prime) (ht : t.Prime)
    (hne : r ≠ t) (ha : 4 ≤ n.factorization r) (hb : 2 ≤ n.factorization t)
    (hq : q.Prime) (hf : ¬ q ∣ n) (lt : q < r*t) (hc : (r*t)^15 < q^16*(r^3*t)) :
    ¬ IsFullyComposite n := by
  have cop := (Nat.coprime_primes hr ht).mpr hne
  have large : r^4*t^2 ∣ n :=
    ((cop.pow_left 4).pow_right 2).mul_dvd_of_dvd_of_dvd
      ((hr.pow_dvd_iff_le_factorization hn.ne').mpr ha)
      ((ht.pow_dvd_iff_le_factorization hn.ne').mpr hb)
  have small : r*t ∣ n := cop.mul_dvd_of_dvd_of_dvd
    ((hr.dvd_iff_one_le_factorization hn.ne').mpr (by omega))
    ((ht.dvd_iff_one_le_factorization hn.ne').mpr (by omega))
  obtain ⟨x, rfl⟩ := small
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  have ht' := Nat.mul_pos ht.pos hx
  have hr' := Nat.mul_pos hr.pos ht.pos
  have hx' : r^3*t ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ hr'
    rw [show r*t*(r^3*t) = r^4*t^2 by ring]
    exact Nat.le_of_dvd hn large
  rw [mul_assoc, val_mul hr ht', val_other ht hr hne.symm hx] at ha
  rw [mul_assoc, val_other hr ht hne ht', val_mul ht hx] at hb
  intro h
  exact exchange h hx hq.pos lt
    (pair_gain hr ht hq hne hx (fun hq' => hf (dvd_mul_of_dvd_right hq' _))
      (by omega) (by omega))
    (hc.trans_le (Nat.mul_le_mul_left _ hx'))

lemma small_choice : ∀ t < 65, 3 ≤ t → Nat.Prime t →
    ∃ q < 2*t, Nat.Prime q ∧ t < q ∧ (2*t)^15 < q^16*(2^3*t) := by
  decide +kernel

lemma good_choice {t : ℕ} (ht : t.Prime) (ht' : 3 ≤ t) :
    ∃ q < 2*t, Nat.Prime q ∧ t < q ∧ (2*t)^15 < q^16*(2^3*t) := by
  by_cases h : t < 65
  · exact small_choice t h ht' ht
  obtain ⟨q,hq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul t ht.ne_zero
  have neq : q ≠ 2*t := by
    intro he
    have : 2 ∣ q := he.symm ▸ dvd_mul_right 2 t
    have := hq.eq_one_or_self_of_dvd 2 this
    omega
  refine ⟨q, lt_of_le_of_ne le neq, hq, lt, ?_⟩
  calc
    (2*t)^15 = 2^15*t^15 := mul_pow _ _ _
    _ ≤ (2^3*t^2)*t^15 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = t^16*(2^3*t) := by ring
    _ < q^16*(2^3*t) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left lt (by decide)) (by positivity)

lemma big_two {n t : ℕ} (hn : 0 < n) (ht : t.Prime) (ht' : 3 ≤ t)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ t) (ha : 4 ≤ n.factorization 2)
    (hb : 2 ≤ n.factorization t) : ¬ IsFullyComposite n := by
  obtain ⟨q,lt,hq,hgt,hc⟩ := good_choice ht ht'
  exact fresh_pair hn Nat.prime_two ht (by omega) ha hb hq (fun h => hgt.not_ge (top q hq h)) lt hc

lemma two_only {n : ℕ} (hn : 0 < n) (ha : 4 ≤ n.factorization 2) (hf : ¬ 3 ∣ n) :
    ¬ IsFullyComposite n := by
  have h16 : 16 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 4) hn.ne').mpr ha
  obtain ⟨x,rfl⟩ := dvd_trans (show 4 ∣ 16 by decide) h16
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  have hx' : 4 ≤ x := by have := Nat.le_of_dvd hn h16; omega
  have hv : 2 ≤ x.factorization 2 := by
    rw [show 4*x = 2*(2*x) by ring, val_mul Nat.prime_two (by omega), val_mul Nat.prime_two hx] at ha
    omega
  have hf' : ¬ 3 ∣ x := fun h => hf (dvd_mul_of_dvd_right h _)
  have hg : 6*d (4*x) ≤ 5*d (3*x) := by
    have hh := d_pow_mul Nat.prime_two hx 2
    change (x.factorization 2 + 1) * d (4*x) = _ at hh
    rw [d_fresh Nat.prime_three hf']
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x.factorization 2 + 1 by omega)
    rw [mul_left_comm _ 6, hh]
    nlinarith [Nat.mul_le_mul_right (d x) hv]
  exact fun h => exchange h hx (by decide) (by decide) hg (by norm_num; omega)

/-- A pure power of 2 just below the largest prime retains over half the size. -/
lemma power_trade {n t a b i k : ℕ} (hn : 0 < n) (ht : t.Prime) (ht' : 2 < t)
    (ha : n.factorization 2 ≤ a) (hb : b + 1 ≤ n.factorization t)
    (hl : 2^i ≤ t) (scale : (k+1) * (b+2) * (a+1) ≤ k * (b+1) * (a+1+i))
    (hsize : 2^(k+1) ≤ n) : ¬ IsFullyComposite n := by
  have hdiv := (ht.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  obtain ⟨x,rfl⟩ := hdiv
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_mul ht hx] at hb
  rw [val_other ht Nat.prime_two (by omega) hx] at ha
  let j := Nat.log 2 t
  have hj : i ≤ j := Nat.le_log_of_pow_le (by decide) hl
  have hs : 0 < 2^j := by positivity
  have lt : 2^j < t := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self _ ht.ne_zero) ?_
    intro he
    have hd : t ∣ 2^j := he ▸ dvd_refl _
    exact ht'.not_ge (Nat.le_of_dvd (by decide) (ht.dvd_of_dvd_pow hd))
  have half : t < 2 * 2^j := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) t
  have shape := single_gain (a := a) (b := b) (i := j) (k := k) ht Nat.prime_two hx
    (by omega) ha (scale.trans (Nat.mul_le_mul_left _ (by omega)))
  have size : 2^k < 2^j*x := by
    rw [pow_succ'] at hsize
    have hc := hsize.trans_lt (Nat.mul_lt_mul_of_pos_right half hx)
    rw [mul_assoc] at hc
    exact Nat.lt_of_mul_lt_mul_left hc
  intro h
  apply exchange h hx hs lt shape
  calc
    _ ≤ (2*2^j)^k := Nat.pow_le_pow_left half.le k
    _ = 2^k * (2^j)^k := mul_pow _ _ _
    _ < (2^j*x) * (2^j)^k := Nat.mul_lt_mul_of_pos_right size (by positivity)
    _ = _ := by rw [pow_succ]; ring

lemma large_repeated {n t : ℕ} (hn : 0 < n) (ht : t.Prime) (ht' : 11 ≤ t)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ t) (hb : 2 ≤ n.factorization t) :
    ¬ IsFullyComposite n := by
  by_cases ha : 4 ≤ n.factorization 2
  · exact big_two hn ht (by omega) top ha hb
  have hsq := Nat.le_of_dvd hn ((ht.pow_dvd_iff_le_factorization hn.ne').mpr hb)
  by_cases hs : 128 ≤ n
  · exact power_trade (a := 3) (b := 1) (i := 3) (k := 6) hn ht (by omega)
      (by omega) hb (by omega) (by decide) hs
  have h2 : n.factorization 2 ≤ 0 := by
    by_contra! hh
    have cop := (Nat.coprime_primes Nat.prime_two ht).mpr (by omega)
    have h2t := (cop.pow_right 2).mul_dvd_of_dvd_of_dvd
      ((Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr hh)
      ((ht.pow_dvd_iff_le_factorization hn.ne').mpr hb)
    have := Nat.le_of_dvd hn h2t
    nlinarith
  exact power_trade (b := 1) (i := 3) (k := 1) hn ht (by omega) h2 hb
    (by omega) (by decide) (by norm_num; nlinarith)

lemma repeated_seven {n : ℕ} (hn : 0 < n)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 7) (he : 2 ≤ n.factorization 7) :
    ¬ IsFullyComposite n := by
  by_cases ha : 4 ≤ n.factorization 2
  · exact big_two hn Nat.prime_seven (by decide) top ha he
  by_cases hb : 4 ≤ n.factorization 3
  · exact fresh_pair hn Nat.prime_three Nat.prime_seven (by decide) hb he
      (q := 19) (by decide) (fun h => by have := top 19 (by decide) h; omega)
      (by decide) (by decide)
  obtain ⟨x,rfl⟩ := (Nat.prime_seven.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_mul Nat.prime_seven hx] at he
  rw [val_other Nat.prime_seven Nat.prime_two (by decide) hx] at ha
  rw [val_other Nat.prime_seven Nat.prime_three (by decide) hx] at hb
  have h7 := upper Nat.prime_seven hx (a := 1) (by omega)
  have h3 := one_lower Nat.prime_three hx (a := 3) (by omega)
  have h2 := one_lower Nat.prime_two (Nat.mul_pos Nat.prime_three.pos hx)
    (a := 3) (by rw [val_other Nat.prime_three Nat.prime_two (by decide) hx]; omega)
  rw [← mul_assoc] at h2
  have hv : 7 ∣ x := (Nat.prime_seven.dvd_iff_one_le_factorization hx.ne').mpr (by omega)
  have h7x := Nat.le_of_dvd hx hv
  by_cases hs : 8 ≤ x
  · have h6 : 25*d (7*x) ≤ 24*d (6*x) := by change 5*d (3*x) ≤ 4*d (6*x) at h2; omega
    exact fun h => exchange h hx (by decide) (by decide) h6 (by norm_num; omega)
  have h : x = 7 := by omega
  subst x
  intro hr
  have hc := weak_compare hr (m := 48) (by decide) (by decide)
  exact (by decide +kernel : ¬ (48 : ℕ)^d 48 ≤ (7*7)^d (7*7)) hc

lemma repeated_five {n : ℕ} (hn : 0 < n)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5) (he : 2 ≤ n.factorization 5)
    (hr : IsFullyComposite n) : n.factorization 2 = 3 ∧
    n.factorization 3 ≤ 3 ∧ n.factorization 5 = 2 := by
  have ha : n.factorization 2 ≤ 3 := by
    by_contra! h
    exact big_two hn Nat.prime_five (by decide) top h he hr
  have hb : n.factorization 3 ≤ 3 := by
    by_contra! h
    exact fresh_pair hn Nat.prime_three Nat.prime_five (by decide) h he
      (q := 13) (by decide) (fun h' => by have := top 13 (by decide) h'; omega)
      (by decide) (by decide) hr
  obtain ⟨x,rfl⟩ := (Nat.prime_five.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_mul Nat.prime_five hx] at he ⊢
  rw [val_other Nat.prime_five Nat.prime_two (by decide) hx] at ha ⊢
  have hx5 := Nat.le_of_dvd hx ((Nat.prime_five.dvd_iff_one_le_factorization hx.ne').mpr (by omega))
  refine ⟨?_, hb, ?_⟩
  · by_contra h
    have hg := single_gain (a:=2) (b:=1) (i:=2) (k:=9) Nat.prime_five Nat.prime_two
      hx (by omega) (by omega) (by decide)
    exact exchange hr hx (by decide) (by decide) hg (by norm_num; omega)
  · by_contra h
    have hg := single_gain (b:=2) (i:=2) (k:=8) Nat.prime_five Nat.prime_two
      hx (by omega) ha (by decide)
    exact exchange hr hx (by decide) (by decide) hg (by norm_num; omega)

lemma repeated_three {n : ℕ} (hn : 0 < n)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 3) (he : 2 ≤ n.factorization 3)
    (hr : IsFullyComposite n) : n.factorization 2 ≤ 3 ∧ n.factorization 3 ≤ 3 := by
  constructor
  · by_contra! h
    exact big_two hn Nat.prime_three (by decide) top h he hr
  by_contra! hb
  by_cases ha : 2 ≤ n.factorization 2
  · exact fresh_pair hn Nat.prime_three Nat.prime_two (by decide) hb ha
      (q := 5) (by decide) (fun h => by have := top 5 (by decide) h; omega)
      (by decide) (by decide) hr
  obtain ⟨x,rfl⟩ := (Nat.prime_three.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_mul Nat.prime_three hx] at hb
  rw [val_other Nat.prime_three Nat.prime_two (by decide) hx] at ha
  have hx3 := Nat.le_of_dvd hx ((Nat.prime_three.pow_dvd_iff_le_factorization (k:=3) hx.ne').mpr
    (by omega))
  have hg := single_gain (a:=1) (b:=3) (i:=1) (k:=5) Nat.prime_three Nat.prime_two
    hx (by omega) (by omega) (by decide)
  exact exchange hr hx (by decide) (by decide) hg (by norm_num; omega)

lemma smooth {n : ℕ} (hn : 0 < n) (h : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5) :
    n = 2^n.factorization 2 * (3^n.factorization 3 * 5^n.factorization 5) := by
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = ∏ q ∈ ({2,3,5} : Finset ℕ), q ^ n.factorization q := by
      apply Finset.prod_subset
      · intro q hq
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
        have le := h q hp hd
        have ge := hp.two_le
        interval_cases q <;> simp
        exact (by decide : ¬ Nat.Prime 4) hp
      · intro q _ hq
        by_cases hp : q.Prime
        · have hnq : ¬ q ∣ n := fun hd => hq (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime n hp, pow_zero]
    _ = _ := by simp

lemma failed {m n : ℕ} (hm : 0 < m) (hlt : m < n) (h : n ^ d n < m ^ d m) :
    ¬ IsFullyComposite n := fun hr => h.not_ge (weak_compare hr hm hlt)

lemma bad200 : ¬ IsFullyComposite 200 := failed (m:=180) (by decide) (by decide) (by decide +kernel)
lemma bad1800 : ¬ IsFullyComposite 1800 :=
  failed (m:=1680) (by decide) (by decide) (by decide +kernel)
lemma bad5400 : ¬ IsFullyComposite 5400 :=
  failed (m:=5040) (by decide) (by decide) (by decide +kernel)

lemma cases5 {n : ℕ} (hn : 0 < n) (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5)
    (he : 2 ≤ n.factorization 5) (hr : IsFullyComposite n) : n = 600 := by
  obtain ⟨ha,hb,hc⟩ := repeated_five hn top he hr
  have e := smooth hn top
  rw [ha, hc] at e
  interval_cases n.factorization 3 <;> norm_num at e <;> subst n
  · exact (bad200 hr).elim
  · rfl
  · exact (bad1800 hr).elim
  · exact (bad5400 hr).elim

lemma cases3 {n : ℕ} (hn : 0 < n) (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 3)
    (he : 2 ≤ n.factorization 3) (hr : IsFullyComposite n) :
    n = 18 ∨ n = 36 ∨ n = 72 ∨ n = 108 := by
  obtain ⟨ha,hb⟩ := repeated_three hn top he hr
  have e := smooth hn (fun q hq hd => (top q hq hd).trans (by decide))
  have h5 : ¬ 5 ∣ n := by intro h; have := top 5 Nat.prime_five h; omega
  rw [Nat.factorization_eq_zero_of_not_dvd h5] at e
  interval_cases n.factorization 2 <;> interval_cases n.factorization 3 <;> norm_num at e <;>
    subst n <;> try decide
  · exact (failed (n:=9) (m:=8) (by decide) (by decide) (by decide +kernel) hr).elim
  · exact (failed (n:=27) (m:=24) (by decide) (by decide) (by decide +kernel) hr).elim
  · exact (failed (n:=54) (m:=48) (by decide) (by decide) (by decide +kernel) hr).elim
  · exact (failed (n:=216) (m:=180) (by decide) (by decide) (by decide +kernel) hr).elim

lemma cases2 {n : ℕ} (hn : 0 < n) (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 2)
    (he : 2 ≤ n.factorization 2) (hr : IsFullyComposite n) : n = 4 ∨ n = 8 := by
  have h3 : ¬ 3 ∣ n := by intro h; have := top 3 Nat.prime_three h; omega
  have h5 : ¬ 5 ∣ n := by intro h; have := top 5 Nat.prime_five h; omega
  have ha : n.factorization 2 ≤ 3 := by
    by_contra! h
    exact two_only hn h h3 hr
  have e := smooth hn (fun q hq hd => (top q hq hd).trans (by decide))
  rw [Nat.factorization_eq_zero_of_not_dvd h3, Nat.factorization_eq_zero_of_not_dvd h5] at e
  interval_cases n.factorization 2 <;> norm_num at e <;> omega

/-- Exactly seven possibilities with a repeated largest prime. -/
theorem repeated_record {n t : ℕ} (hn : 0 < n) (ht : t.Prime)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ t)
    (he : 2 ≤ n.factorization t) (hr : IsFullyComposite n) :
    n = 4 ∨ n = 8 ∨ n = 18 ∨ n = 36 ∨ n = 72 ∨ n = 108 ∨ n = 600 := by
  by_cases hl : 11 ≤ t
  · exact (large_repeated hn ht hl top he hr).elim
  have lo := ht.two_le
  have tl : t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 := by
    interval_cases t <;> first | decide | norm_num at ht
  rcases tl with rfl | rfl | rfl | rfl
  · have := cases2 hn top he hr
    omega
  · have := cases3 hn top he hr
    omega
  · have := cases5 hn top he hr
    omega
  · exact (repeated_seven hn top he hr).elim

lemma short_records :
    (∀ m < 4, d m ≤ d 4) ∧ (∀ m < 8, d m ≤ d 8) ∧ (∀ m < 18, d m ≤ d 18) ∧
    (∀ m < 36, d m ≤ d 36) ∧ (∀ m < 72, d m ≤ d 72) ∧ (∀ m < 108, d m ≤ d 108) := by
  decide +kernel

lemma six_hundred : ∀ m < 600, d m ≤ d 600 := by
  decide +kernel

lemma listed {n : ℕ} (h : n = 4 ∨ n = 8 ∨ n = 18 ∨ n = 36 ∨ n = 72 ∨ n = 108 ∨ n = 600) :
    IsLargelyComposite n := by
  rcases short_records with ⟨h4,h8,h18,h36,h72,h108⟩
  intro m _ hm
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h4 m hm
  · exact h8 m hm
  · exact h18 m hm
  · exact h36 m hm
  · exact h72 m hm
  · exact h108 m hm
  · exact six_hundred m hm

theorem repeated_iff {n t : ℕ} (hn : 0 < n) (ht : t.Prime)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ t) (he : 2 ≤ n.factorization t) :
    IsFullyComposite n ↔ IsLargelyComposite n := by
  refine ⟨fun hr => ?_, forward⟩
  exact listed (repeated_record hn ht top he hr)

lemma largest {n : ℕ} (hn : 2 ≤ n) :
    ∃ t : ℕ, t.Prime ∧ t ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ t := by
  obtain ⟨p₀,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hs : n.primeFactors.Nonempty :=
    ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  obtain ⟨ht,htd,_⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem _ hs)
  exact ⟨_,ht,htd,fun q hq hqd => Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,hqd,by omega⟩)⟩

theorem square_record {n : ℕ} (hn : 1 ≤ n) (hs : IsSquare n) (hr : IsFullyComposite n) :
    n = 1 ∨ n = 4 ∨ n = 36 := by
  by_cases h1 : n = 1
  · exact Or.inl h1
  obtain ⟨t,ht,hd,top⟩ := largest (show 2 ≤ n by omega)
  obtain ⟨x,hx⟩ := hs
  have hx' : t ∣ x := by
    rw [hx, ← sq] at hd
    exact ht.dvd_of_dvd_pow hd
  have he : 2 ≤ n.factorization t :=
    (ht.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by
      rw [hx, sq]; exact mul_dvd_mul hx' hx')
  have h := repeated_record hn ht top he hr
  have hs' : n.sqrt * n.sqrt = n → n = 1 ∨ n = 4 ∨ n = 36 := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact hs' ((Nat.exists_mul_self n).mp ⟨x, hx.symm⟩)

/-- In particular this implies Conjecture 1 in Jensen's paper, with strict inequality. -/
theorem square_predecessor {n : ℕ} (hn : 1 ≤ n) (hs : IsSquare n)
    (h1 : n ≠ 1) (h4 : n ≠ 4) (h36 : n ≠ 36) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n ^ d n < m ^ d m := by
  by_contra! h
  have hr : IsFullyComposite n := by
    intro m hm hmn
    apply (Nat.pow_le_pow_iff_left (show (2 : ℕ) ≠ 0 by decide)).mp
    rw [product_sq, product_sq]
    exact h m hm hmn
  exact (square_record hn hs hr).elim h1 (fun h' => h'.elim h4 h36)

theorem seven_records {n t : ℕ} (hn : 0 < n) (ht : t.Prime)
    (top : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ t) (he : 2 ≤ n.factorization t) :
    IsFullyComposite n ↔ n = 4 ∨ n = 8 ∨ n = 18 ∨ n = 36 ∨ n = 72 ∨ n = 108 ∨ n = 600 := by
  refine ⟨repeated_record hn ht top he, fun h => forward (listed h)⟩

theorem square_iff {n : ℕ} (hn : 1 ≤ n) (hs : IsSquare n) :
    IsFullyComposite n ↔ n = 1 ∨ n = 4 ∨ n = 36 := by
  refine ⟨square_record hn hs, fun h => forward ?_⟩
  intro m hm hmn
  rcases h with rfl | rfl | rfl
  · omega
  · exact short_records.1 m hmn
  · exact short_records.2.2.2.1 m hmn

/-- Every prime divisor is smaller than the next-but-one power of every prime. -/
theorem prime_ceiling {n t q : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (ht : t.Prime) (hd : t ∣ n) (hq : q.Prime) :
    t < q ^ (n.factorization q + 2) := by
  by_contra! bad
  have hqt : q < t :=
    (show q < q^(n.factorization q + 2) by
      simpa using Nat.pow_lt_pow_right hq.one_lt (show 1 < n.factorization q + 2 by omega)).trans_le bad
  obtain ⟨x,rfl⟩ := hd
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_other ht hq hqt.ne' hx] at bad
  let a := x.factorization q
  let j := Nat.log q t
  have hj : a+2 ≤ j := Nat.le_log_of_pow_le hq.one_lt bad
  have hlt : q^j < t := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self _ ht.ne_zero) ?_
    intro e
    have htq := ht.dvd_of_dvd_pow (show t ∣ q^j from e ▸ dvd_refl _)
    exact hqt.not_ge (Nat.le_of_dvd hq.pos htq)
  have hs : t < q * q^j := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self hq.one_lt t
  have xlo : q^a ≤ x := Nat.le_of_dvd hx ((hq.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl)
  have hlo : q^(2*a+2) ≤ q^j*x := calc
    _ ≤ q^(j+a) := Nat.pow_le_pow_right hq.pos (by omega)
    _ = q^j*q^a := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ xlo
  have gain := single_gain (a:=a) (b:=0) (i:=j) (k:=2*a+2) ht hq hx
    (Nat.zero_le _) le_rfl (by nlinarith)
  apply exchange hr hx (pow_pos hq.pos j) hlt gain
  calc
    _ < (q * q^j)^(2*a+2) := Nat.pow_lt_pow_left hs (by omega)
    _ = q^(2*a+2) * (q^j)^(2*a+2) := mul_pow _ _ _
    _ ≤ (q^j*x) * (q^j)^(2*a+2) := Nat.mul_le_mul_right _ hlo
    _ = _ := by rw [pow_succ]; ring

/-- A repeated prime forces the entire earlier prime segment. -/
theorem prefix_of_repetition {n t q : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (ht : t.Prime) (he : 2 ≤ n.factorization t) (hq : q.Prime) (hlt : q < t) :
    q ∣ n := by
  by_contra hf
  have hd := (ht.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have upper := prime_ceiling hn hr ht hd hq
  rw [Nat.factorization_eq_zero_of_not_dvd hf] at upper
  change t < q^2 at upper
  obtain ⟨x,rfl⟩ := hd
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_mul ht hx] at he
  have ht' := Nat.le_of_dvd hx ((ht.dvd_iff_one_le_factorization hx.ne').mpr (by omega))
  have hf' : ¬ q ∣ x := fun h => hf (dvd_mul_of_dvd_right h _)
  have gain := single_gain (a:=0) (b:=1) (i:=1) (k:=3) ht hq hx (by omega)
    (Nat.factorization_eq_zero_of_not_dvd hf').le (by decide)
  rw [pow_one] at gain
  apply exchange hr hx hq.pos hlt gain
  calc
    t^3 = t^2*t := pow_succ _ _
    _ < (q^2)^2*t := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left upper (by decide)) ht.pos
    _ = q^4*t := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht'

lemma upper_power {t x k i : ℕ} (ht : t.Prime) (hx : 0 < x)
    (lo : k ≤ x.factorization t) (j : ℕ) (hi : i ≤ j) :
    (k+1)*d (t^i*x) ≤ (k+1+j)*d x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (x.factorization t))
  rw [mul_left_comm, d_pow_mul ht hx, ← mul_assoc, ← mul_assoc]
  apply Nat.mul_le_mul_right
  nlinarith [Nat.mul_le_mul_right i lo, Nat.mul_le_mul_left (x.factorization t + 1) hi]

lemma val_power {t x : ℕ} (ht : t.Prime) (hx : 0 < x) (i : ℕ) :
    (t^i*x).factorization t = i + x.factorization t := by
  rw [Nat.factorization_mul (pow_ne_zero _ ht.ne_zero) hx.ne',
    Finsupp.add_apply, Nat.factorization_pow_self ht]

lemma val_power_other {t q x : ℕ} (ht : t.Prime) (hq : q.Prime)
    (hne : t ≠ q) (hx : 0 < x) (i : ℕ) :
    (t^i*x).factorization q = x.factorization q := by
  have hnq : ¬ q ∣ t^i :=
    fun h => hne ((Nat.prime_dvd_prime_iff_eq hq ht).mp (hq.dvd_of_dvd_pow h)).symm
  rw [Nat.factorization_mul (pow_ne_zero _ ht.ne_zero) hx.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnq, zero_add]

lemma first_missing_double {q x j : ℕ} (hq : q.Prime) (hx : 0 < x)
    (hj : j = x.factorization q + 1) : d (q^j*x) = 2*d x := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < x.factorization q + 1 by omega)
  rw [d_pow_mul hq hx, hj]
  ring

/-- Large valuations force divisibility by all prime powers below an explicit cutoff. -/
theorem missing_power {n t q k : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (ht : t.Prime) (he : 2*k+1 ≤ n.factorization t) (hq : q.Prime) :
    t^k < q^(n.factorization q+1) := by
  by_cases eq : t = q
  · subst q; exact Nat.pow_lt_pow_right ht.one_lt (by omega)
  by_contra! bad
  generalize hj : n.factorization q+1 = j at bad
  have hqj : 1 < q^j := one_lt_pow₀ hq.one_lt (by omega)
  have hlt : q^j < t^k := by
    refine lt_of_le_of_ne bad ?_
    intro h
    have hd : q ∣ q^j := dvd_pow_self _ (by omega)
    rw [h] at hd
    exact eq ((Nat.prime_dvd_prime_iff_eq hq ht).mp (hq.dvd_of_dvd_pow hd)).symm
  let i := Nat.log t (q^j) + 1
  have hi : i ≤ k := (Nat.log_lt_iff_lt_pow ht.one_lt (by omega : q^j ≠ 0)).mpr hlt
  have hspan : q^j < t^i := Nat.lt_pow_succ_log_self ht.one_lt (q^j)
  have near : t^i ≤ t*q^j := by
    unfold i
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  obtain ⟨x,rfl⟩ := (ht.pow_dvd_iff_le_factorization (k:=i) hn.ne').mpr (by omega)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_power ht hx] at he
  rw [val_power_other ht hq eq hx] at hj
  have hlo : k+1 ≤ x.factorization t := by omega
  have gain : (k+2)*d (t^i*x) ≤ (k+1)*d (q^j*x) := by
    rw [first_missing_double hq hx hj.symm, ← mul_assoc, show (k+1)*2 = k+1+1+k by omega]
    exact upper_power ht hx hlo k hi
  have xx := Nat.le_of_dvd hx ((ht.pow_dvd_iff_le_factorization hx.ne').mpr hlo)
  have size : t^(k+1) < q^j*x := xx.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hqj hx)
  apply exchange (k:=k+1) hr hx (by omega) hspan gain
  calc
    _ ≤ (t*q^j)^(k+1) := Nat.pow_le_pow_left near _
    _ = t^(k+1) * (q^j)^(k+1) := mul_pow _ _ _
    _ < (q^j*x) * (q^j)^(k+1) := Nat.mul_lt_mul_of_pos_right size (pow_pos (by omega) _)
    _ = _ := by rw [pow_succ _ (k+1)]; ring

theorem lcm_of_power {n t k : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (ht : t.Prime) (he : 2*k+1 ≤ n.factorization t) :
    Nat.lcmUpto (t^k) ∣ n := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) hn.ne']
  intro q hq
  rw [Nat.factorization_lcmUpto _ hq]
  exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hq.one_lt (pow_ne_zero _ ht.ne_zero)).mpr
    (missing_power hn hr ht he hq))

set_option synthInstance.maxSize 256 in
lemma short_inverse_table :
    ∀ u : Fin 128, ∀ v : Fin 11,
    let t := u.val
    let c := v.val
    3 ≤ t → Nat.Prime t → 3 ≤ c →
    let k := (c-1)/2
    let r := t.sqrt+1
    t^k < 128 →
    ((t = 3 ∨ t = 7) ∧ c = 4) ∨ (t = 3 ∧ c = 6) ∨
    t^(c*c) < r^(c*c) * max (t^c*r^(c-2)) (t^(c-k)*Nat.lcmUpto (t^k)) := by
  dsimp only
  decide +kernel

lemma log_growth {z : ℕ} (hz : 8 ≤ z) : (z+1)*(2*z+8) ≤ 2^z := by
  induction z, hz using Nat.le_induction with
  | base => decide
  | succ z h ih =>
    rw [pow_succ]
    nlinarith

lemma lcm_size {t k : ℕ} (ht : 3 ≤ t) (hk : 1 ≤ k) (hs : 128 ≤ t^k) :
    t^(2*(k+1)^2) ≤ Nat.lcmUpto (t^k) := by
  let z := Nat.log 2 (t^k)
  have hz : 7 ≤ z := Nat.le_log_of_pow_le (by decide) hs
  have zk : k ≤ z := Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left (by omega) k)
  have self : 2^z ≤ t^k := Nat.pow_log_le_self _ (by omega)
  have ub : t^k < 2^(z+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨r,hr,hle⟩ : ∃ r : ℕ, 2*(k+1)^2+k+1 ≤ k*r ∧ (z+1)*r ≤ 2^z := by
    by_cases hi : 8 ≤ z
    · exact ⟨2*z+8, by nlinarith [Nat.mul_le_mul_left k zk], log_growth hi⟩
    have zz : z = 7 := by omega
    rw [zz] at ub ⊢
    have hk' : k ≤ 5 := by
      by_contra! bad
      have h := (Nat.pow_le_pow_left ht 6).trans (Nat.pow_le_pow_right (by omega) bad)
      omega
    refine ⟨16, ?_, by decide⟩
    interval_cases k <;> decide
  have el : t^k + 1 ≤ t^(k+1) := by
    rw [pow_succ]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^k+1 by omega)
  calc
    _ ≤ t^(k+1)*t^(2*(k+1)^2) := Nat.mul_le_mul_right _ el
    _ = t^(2*(k+1)^2+k+1) := by rw [← pow_add]; congr 1; omega
    _ ≤ t^(k*r) := Nat.pow_le_pow_right (by omega) hr
    _ = (t^k)^r := pow_mul _ _ _
    _ ≤ (2^(z+1))^r := Nat.pow_le_pow_left ub.le r
    _ = 2^((z+1)*r) := (pow_mul _ _ _).symm
    _ ≤ 2^(t^k) := Nat.pow_le_pow_right (by decide) (hle.trans self)
    _ ≤ _ := Chebyshev.two_pow_le_mul_lcmUpto _

lemma close_inversion {n q t c : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (hq : q.Prime) (ht : t.Prime) (lt : q < t) (hc : n.factorization q + 2 = c)
    (he : c ≤ n.factorization t) :
    t < q^2 ∧ q^(c*c)*n ≤ t^(c*c) := by
  obtain ⟨x,rfl⟩ := (ht.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_mul ht hx] at he
  rw [val_other ht hq lt.ne' hx] at hc
  let a := x.factorization q
  have ac : a+2 = c := hc
  have h1 : a+1 ≤ x.factorization t := by omega
  constructor
  · by_contra! bad
    have hqt : q^2 < t := by
      refine lt_of_le_of_ne bad ?_
      intro hh
      have dvd := ht.dvd_of_dvd_pow (show t ∣ q^2 from hh ▸ dvd_refl _)
      exact lt.not_ge (Nat.le_of_dvd hq.pos dvd)
    have hx' := Nat.le_of_dvd hx ((ht.pow_dvd_iff_le_factorization hx.ne').mpr h1)
    have gain := single_gain (a:=a) (b:=a+1) (i:=2) (k:=a+1) ht hq hx h1 le_rfl
      (by nlinarith)
    apply exchange hr hx (pow_pos hq.pos _) hqt gain
    have hi := one_lt_pow₀ (one_lt_pow₀ hq.one_lt (by decide : 2 ≠ 0)) (by omega : a+1+1 ≠ 0)
    exact hx'.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right hi hx)
  · let k := (a+1)*(a+3)
    have hk : c*c = k+1 := by unfold k; nlinarith
    have gain := single_gain (a:=a) (b:=a+1) (i:=1) (k:=k) ht hq hx h1 le_rfl
      (by unfold k; nlinarith)
    rw [pow_one] at gain
    have hc' : q^(k+1)*x ≤ t^k := by
      by_contra! h
      exact exchange hr hx hq.pos lt gain h
    rw [hk, pow_succ t, mul_left_comm, mul_comm (t^k)]
    exact Nat.mul_le_mul_left _ hc'

lemma lcm_lower {n t c k : ℕ} (hn : 0 < n) (ht : t.Prime)
    (he : c ≤ n.factorization t) (hk : k ≤ c) (hd : Nat.lcmUpto (t^k) ∣ n) :
    t^(c-k)*Nat.lcmUpto (t^k) ≤ n := by
  apply Nat.le_of_dvd hn
  have hp := pow_ne_zero (c-k) ht.ne_zero
  have hL := Nat.lcmUpto_ne_zero (t^k)
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero hp hL) hn.ne']
  intro q hq
  by_cases eq : t = q
  · subst q
    rw [val_power ht (Nat.lcmUpto_pos _) _, Nat.factorization_lcmUpto _ ht, Nat.log_pow ht.one_lt]
    omega
  rw [val_power_other ht hq eq (Nat.lcmUpto_pos _) _]
  exact (Nat.factorization_prime_le_iff_dvd hL hn.ne').mpr hd q hq

lemma exclude_wide {n t q c k : ℕ} (ht : 3 ≤ t) (hc : c ≤ 2*(k+1))
    (hk : 1 ≤ k) (hlt : t < q^2) (bad : q^(c*c)*n ≤ t^(c*c)) (hc' : 0 < c)
    (hL : Nat.lcmUpto (t^k) ≤ n) : t^k < 128 := by
  by_contra! big
  have h := (lcm_size ht hk big).trans hL
  have h' : t^(c*c) ≤ n^2 := by
    refine le_trans ?_ (Nat.pow_le_pow_left h 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.pow_le_pow_left hc 2])
  have hh : (t^(c*c))^2 < (q^(c*c)*n)^2 := calc
    _ = t^(c*c)*t^(c*c) := sq _
    _ < (q^2)^(c*c)*t^(c*c) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hlt (by positivity)) (by positivity)
    _ ≤ (q^2)^(c*c)*n^2 := Nat.mul_le_mul_left _ h'
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  exact hh.not_ge (Nat.pow_le_pow_left bad 2)

lemma four_swap {n q t : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (ht : t.Prime) (hq : q.Prime) (lt : q < t) (hc : n.factorization q + 2 = 4)
    (he : 4 ≤ n.factorization t) (sm : q^3 < t^2) (cost : (t^2)^5 < (q^3)^6) : False := by
  obtain ⟨x,rfl⟩ := (ht.pow_dvd_iff_le_factorization (k:=2) hn.ne').mpr (by omega)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  rw [val_power ht hx] at he
  rw [val_power_other ht hq lt.ne' hx] at hc
  have hu := upper_power (i:=2) (k:=2) ht hx (by omega) 2 le_rfl
  have hf := first_missing_double (j:=3) hq hx (by omega)
  have gain : 6*d (t^2*x) ≤ 5*d (q^3*x) := by omega
  exact exchange hr hx (pow_pos hq.pos 3) sm gain
    (cost.trans_le (by simpa using Nat.mul_le_mul_left ((q^3)^6) (show 1 ≤ x from hx)))

lemma six_swap {n : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (he : 6 ≤ n.factorization 3) (bad : 2^(6*6)*n ≤ 3^(6*6)) : False := by
  have hd := lcm_of_power (k:=2) hn hr Nat.prime_three (by omega)
  have h9 : 2520 ∣ n := by
    rw [show Nat.lcmUpto (3^2) = 2520 by decide +kernel] at hd
    exact hd
  clear hd
  have h3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mpr he
  have h11 : ¬ 11 ∣ n := by
    intro hh
    have lo := Nat.le_of_dvd hn (Nat.lcm_dvd (Nat.lcm_dvd h3 h9) hh)
    rw [show Nat.lcm (Nat.lcm (3^6) 2520) 11 = 2245320 by decide] at lo
    exact (by decide : (3:ℕ)^(6*6) < 2^(6*6)*2245320).not_ge ((Nat.mul_le_mul_left _ lo).trans bad)
  obtain ⟨x,rfl⟩ := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=3) hn.ne').mpr (by omega)
  have hx : 0 < x := Nat.pos_of_mul_pos_left hn
  have hx' := Nat.le_of_dvd hn h9
  rw [val_power Nat.prime_three hx] at he
  have hu := upper_power (i:=3) (k:=3) Nat.prime_three hx (by omega) 3 le_rfl
  have hf := d_fresh (q:=11) (x:=x) (by decide) (fun hh => h11 (dvd_mul_of_dvd_right hh _))
  have gain : 8*d (3^3*x) ≤ 7*d (11*x) := by omega
  exact exchange hr hx (by decide) (by decide) gain (by norm_num at hx' ⊢; omega)

lemma inverse_small {t q n c : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (hq : q.Prime) (ht : t.Prime) (lt : q < t) (hc : n.factorization q+2 = c)
    (he : c ≤ n.factorization t) (h3 : 3 ≤ c) :
    ((t = 3 ∨ t = 7) ∧ c = 4) ∨ (t = 3 ∧ c = 6) := by
  let k := (c-1)/2
  have hk : 1 ≤ k := by unfold k; omega
  have he' : 2*k+1 ≤ n.factorization t := by unfold k; omega
  have lo := hq.two_le
  have ht3 : 3 ≤ t := by omega
  obtain ⟨close,bad⟩ := close_inversion hn hr hq ht lt hc he
  have hd := lcm_of_power hn hr ht he'
  have hs := exclude_wide ht3 (c:=c) (k:=k) (by unfold k; omega) hk close bad
    (by omega) (Nat.le_of_dvd hn hd)
  have t128 : t < 128 := (Nat.le_self_pow (by omega : k ≠ 0) t).trans_lt hs
  have hc' : c < 11 := by
    by_contra! h
    have h5 : 5 ≤ k := by unfold k; omega
    exact (show ¬ (3:ℕ)^5 < 128 by decide)
      (((Nat.pow_le_pow_left ht3 5).trans (Nat.pow_le_pow_right ht.pos h5)).trans_lt hs)
  have htbl := short_inverse_table ⟨t,t128⟩ ⟨c,hc'⟩ ht3 ht h3 hs
  rcases htbl with yes | yes | hw
  · exact Or.inl yes
  · exact Or.inr yes
  have hq' : t.sqrt+1 ≤ q := Nat.sqrt_lt'.mpr close
  have hqdiv := (hq.pow_dvd_iff_le_factorization (k:=c-2) hn.ne').mpr (by omega)
  have htdiv := (ht.pow_dvd_iff_le_factorization hn.ne').mpr he
  have hcpr := (Nat.coprime_primes ht hq).mpr lt.ne'
  have val := Nat.le_of_dvd hn
    (((hcpr.pow_left c).pow_right (c-2)).mul_dvd_of_dvd_of_dvd htdiv hqdiv)
  have low := lcm_lower hn ht he (show k ≤ c by unfold k; omega) hd
  refine (hw.not_ge (le_trans ?_ bad)).elim
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hq' _)
    (max_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq' _)).trans val) low)

/-- The exponent of a larger prime can exceed that of any smaller prime by at most one. -/
theorem exponent_order {n q t : ℕ} (hn : 0 < n) (hr : IsFullyComposite n)
    (hq : q.Prime) (ht : t.Prime) (lt : q < t) :
    n.factorization t ≤ n.factorization q + 1 := by
  by_contra! he
  have he' : n.factorization q + 2 ≤ n.factorization t := he
  have hqd := prefix_of_repetition hn hr ht (by omega) hq lt
  have h3 := hq.factorization_pos_of_dvd hn.ne' hqd
  have lo := hq.two_le
  rcases inverse_small hn hr hq ht lt rfl he' (by omega) with ⟨h|h,hc⟩ | ⟨h,hc⟩
  · subst t
    have hq2 : q = 2 := by omega
    subst q
    exact four_swap hn hr ht hq lt hc (by omega) (by decide) (by decide)
  · subst t
    obtain ⟨close,bad⟩ := close_inversion hn hr hq ht lt hc (by omega)
    have hq3 : q = 3 := by
      have h5 : (7:ℕ)^4*q^2 ≤ n := by
        apply Nat.le_of_dvd hn
        apply (((Nat.coprime_primes ht hq).mpr lt.ne').pow_left 4).pow_right 2 |>.mul_dvd_of_dvd_of_dvd
        · exact (ht.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
        · exact (hq.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
      have h4 : q < 4 := by
        by_contra! h
        have num := (Nat.mul_le_mul_left ((7:ℕ)^4) (Nat.pow_le_pow_left h 2)).trans h5
        have sc := (Nat.mul_le_mul (Nat.pow_le_pow_left h (4*4)) num).trans bad
        exact (by decide : ¬ (4:ℕ)^(4*4)*(7^4*4^2) ≤ 7^(4*4)) sc
      interval_cases q
      · exact (by decide : ¬ (7:ℕ) < 2^2) close |>.elim
      · rfl
    subst q
    exact four_swap hn hr ht hq lt hc (by omega) (by decide) (by decide)
  · subst t
    have hq2 : q = 2 := by omega
    subst q
    exact six_swap hn hr (by omega) (close_inversion hn hr hq ht lt hc (by omega)).2

lemma thin_divisors {n : ℕ} (hn : 0 < n) (hr : IsFullyComposite n) (h4 : ¬ 4 ∣ n) :
    n ∣ 630 := by
  have ha : n.factorization 2 ≤ 1 := by
    by_contra! hh
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hn.ne').mpr hh)
  rw [← Nat.factorization_prime_le_iff_dvd hn.ne' (by decide : (630:ℕ) ≠ 0)]
  intro q hq
  by_cases hd : q ∣ n
  · have hb := prime_ceiling hn hr hq hd Nat.prime_two
    have bound : q < 8 :=
      hb.trans_le (Nat.pow_le_pow_right (by decide) (show n.factorization 2 + 2 ≤ 3 by omega))
    have lo := hq.two_le
    have all : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> first | decide | norm_num at hq
    have hp : 5 ≤ q → n.factorization q ≤ 1 := by
      intro big
      by_contra! bad
      have d2 := (hq.pow_dvd_iff_le_factorization (k:=2) hn.ne').mpr bad
      have hsize := Nat.le_of_dvd hn d2
      exact power_trade (b:=1) (i:=2) (k:=3) hn hq (by omega) ha bad
        (by omega) (by decide) (by norm_num; nlinarith) hr
    rcases all with rfl | rfl | rfl | rfl
    · exact ha.trans (by decide +kernel)
    · have h := exponent_order hn hr Nat.prime_two hq (by decide)
      exact (h.trans (show _ ≤ 2 by omega)).trans (by decide +kernel)
    · exact (hp (by decide)).trans (by decide +kernel)
    · exact (hp (by decide)).trans (by decide +kernel)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    omega

lemma missing_three_divisors {n : ℕ} (hn : 0 < n) (hr : IsFullyComposite n) (h3 : ¬ 3 ∣ n) :
    n ∣ 280 := by
  have ha : n.factorization 2 ≤ 3 := by
    by_contra! h
    exact two_only hn h h3 hr
  rw [← Nat.factorization_prime_le_iff_dvd hn.ne' (by decide : (280:ℕ) ≠ 0)]
  intro q hq
  by_cases hd : q ∣ n
  · have hb := prime_ceiling hn hr hq hd Nat.prime_three
    rw [Nat.factorization_eq_zero_of_not_dvd h3] at hb
    have lo := hq.two_le
    have all : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> first | decide | norm_num at hq
    have hp : 5 ≤ q → n.factorization q ≤ 1 := by
      intro h
      by_contra! bad
      exact h3 (prefix_of_repetition hn hr hq bad Nat.prime_three (by omega))
    rcases all with rfl | rfl | rfl | rfl
    · exact ha.trans (by decide +kernel)
    · exact (h3 hd).elim
    · exact (hp (by decide)).trans (by decide +kernel)
    · exact (hp (by decide)).trans (by decide +kernel)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    omega

lemma sparse_candidates : ∀ n < 631, n ∣ 630 ∨ n ∣ 280 →
    n ∈ ({1,2,3,4,6,8,10,18,20,30,90,630} : Finset ℕ) ∨
    ∃ m ∈ ({4,6,12,24,36,48,120,180} : Finset ℕ), m < n ∧ n^d n < m^d m := by
  decide +kernel

lemma sparse_low :
    (∀ m < 2, d m ≤ d 2) ∧ (∀ m < 3, d m ≤ d 3) ∧
    (∀ m < 6, d m ≤ d 6) ∧ (∀ m < 10, d m ≤ d 10) ∧
    (∀ m < 20, d m ≤ d 20) ∧ (∀ m < 30, d m ≤ d 30) := by
  decide +kernel

lemma low_record {n : ℕ}
    (h : n ∈ ({1,2,3,4,6,8,10,18,20,30,90,630} : Finset ℕ)) : IsLargelyComposite n := by
  intro m hm lt
  rcases sparse_low with ⟨h2,h3,h6,h10,h20,h30⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact h2 m lt
  · exact h3 m lt
  · exact short_records.1 m lt
  · exact h6 m lt
  · exact short_records.2.1 m lt
  · exact h10 m lt
  · exact short_records.2.2.1 m lt
  · exact h20 m lt
  · exact h30 m lt
  · exact (short_records.2.2.2.2.2 m (by omega)).trans (by decide +kernel)
  · by_cases small : m < 600
    · exact (six_hundred m small).trans (by decide +kernel)
    have tail : ∀ j < 30, d (600+j) ≤ d 630 := by decide +kernel
    have hi := tail (m-600) (by omega)
    rwa [show 600 + (m-600) = m by omega] at hi

theorem sparse_records {n : ℕ} (hn : 0 < n) (h12 : ¬ 12 ∣ n) :
    IsFullyComposite n ↔ n ∈ ({1,2,3,4,6,8,10,18,20,30,90,630} : Finset ℕ) := by
  refine ⟨fun hr => ?_, fun h => forward (low_record h)⟩
  have hd : n ∣ 630 ∨ n ∣ 280 := by
    by_cases h : 4 ∣ n
    · exact Or.inr (missing_three_divisors hn hr (fun h3 =>
        h12 ((show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd h3 h)))
    exact Or.inl (thin_divisors hn hr h)
  have hs : n < 631 := by
    rcases hd with h | h
    · have := Nat.le_of_dvd (by decide : 0 < (630:ℕ)) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < (280:ℕ)) h; omega
  rcases sparse_candidates n hs hd with hh | ⟨m,hm,hmn,hlt⟩
  · exact hh
  have hm0 : 0 < m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  exact (failed hm0 hmn hlt hr).elim

theorem squarefree_records {n : ℕ} (hn : 0 < n) (hs : Squarefree n) :
    IsFullyComposite n ↔ n ∈ ({1,2,3,6,10,30} : Finset ℕ) := by
  have hsq := (Nat.squarefree_iff_factorization_le_one hn.ne').mp hs
  have h4 : ¬ 4 ∣ n :=
    fun h => (hsq 2).not_gt ((Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hn.ne').mp h)
  have h9 : ¬ 9 ∣ n :=
    fun h => (hsq 3).not_gt ((Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) hn.ne').mp h)
  rw [sparse_records hn (fun h => h4 (dvd_trans (show 4 ∣ 12 by decide) h))]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- One extra bit of precision in the lower bound are useful near record ties. -/
lemma log_lower {m : ℕ} (hm : 2 ≤ m) :
    69 * (Nat.log 2 (m^2) : ℝ) < 200 * Real.log m := by
  have hmp : 0 < (m:ℝ) := by positivity
  let k := Nat.log 2 (m^2)
  have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by nlinarith)
  have hlow : (2 : ℝ)^k ≤ (m:ℝ)^2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by positivity : m^2 ≠ 0)
  have h := Real.log_le_log (by positivity) hlow
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
  have hn := mul_lt_mul_of_pos_left (show (69:ℝ)/100 < Real.log 2 by
    linarith [Real.log_two_gt_d9]) (show (0:ℝ) < k by exact_mod_cast hk)
  change 69 * (k:ℝ) < _
  linarith

lemma log_upper {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m:ℝ) * (Real.log n - Real.log m) ≤ (n:ℝ) - (m:ℝ) := by
  have hmp : 0 < (m:ℝ) := by positivity
  have hnp : 0 < (n:ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hnp hmp)
  rw [Real.log_div hnp.ne' hmp.ne'] at h
  have he := mul_le_mul_of_nonneg_left h hmp.le
  rwa [mul_sub _ _ (1:ℝ), mul_div_cancel₀ _ hmp.ne', mul_one] at he

/-- A sufficient all-integer separation test. -/
theorem gap_test {m n : ℕ} (hm : 2 ≤ m) (lt : m < n) (h : d n < d m)
    (gap : 200 * d n * (n-m) ≤ 69 * (d m - d n) * m * Nat.log 2 (m^2)) :
    ¬ IsFullyComposite n := by
  have hn : 0 < n := by omega
  have mp : (0:ℝ) < m := by positivity
  have dp : (0:ℝ) < (d m:ℝ) - d n := sub_pos.mpr (by exact_mod_cast h)
  have ge : (200:ℝ)*d n*((n:ℝ)-m) ≤ 69*((d m:ℝ)-d n)*m*(Nat.log 2 (m^2):ℝ) := by
    rw [← Nat.cast_sub lt.le, ← Nat.cast_sub h.le]
    exact_mod_cast gap
  have huv := mul_le_mul_of_nonneg_left (log_upper (by omega : 0 < m) hn)
    (show (0:ℝ) ≤ 200 * d n by positivity)
  have hl := mul_lt_mul_of_pos_left (log_lower hm) (mul_pos dp mp)
  have key : (d n:ℝ)*Real.log n < (d m:ℝ)*Real.log m := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 200*m by positivity)
    linarith only [huv,ge,hl]
  apply failed (by omega : 0 < m) lt
  have ho : (n:ℝ)^d n < (m:ℝ)^d m := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact key
  exact_mod_cast ho

/-- First and last occurrence of the previous maximum count. -/
lemma endpoints {n : ℕ} (hn : 2 ≤ n) (h : ¬ IsLargelyComposite n) :
    ∃ a m : ℕ, 2 ≤ a ∧ a ≤ m ∧ m < n ∧ n < 2*a ∧ d n < d a ∧ d a = d m ∧
    (∀ i : ℕ, 1 ≤ i → i < a → d i < d a) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n → d i ≤ d a) ∧
    (∀ i : ℕ, m < i → i < n → d i < d m) := by
  let S := Finset.Ico 1 n
  have hs : S.Nonempty := ⟨1,Finset.mem_Ico.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image S d hs
  have hd : d n < d u := by
    by_contra! bad
    exact h (fun i hi lt => (hmax i (Finset.mem_Ico.mpr ⟨hi,lt⟩)).trans bad)
  let T := S.filter (fun i => d i = d u)
  have ht : T.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  let a := T.min' ht
  let m := T.max' ht
  have ha : a ∈ T := Finset.min'_mem T ht
  have hm : m ∈ T := Finset.max'_mem T ht
  have am : a ≤ m := Finset.min'_le _ _ hm
  obtain ⟨haS,haeq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hmS,hmeq⟩ := Finset.mem_filter.mp hm
  obtain ⟨ha1,haN⟩ := Finset.mem_Ico.mp haS
  have hmn := (Finset.mem_Ico.mp hmS).2
  have ha2 : 2 ≤ a := by
    have hdn := d_pos (by omega : 0 < n)
    have hda : d a ≤ a := Nat.card_divisors_le_self a
    omega
  have near : n < 2*a := by
    have hu2 : d a < d (2*a) := by
      have ht2 := d_mul Nat.prime_two (show 0 < a by omega)
      have hda := d_pos (show 0 < a by omega)
      by_contra! h'
      have hh := Nat.mul_le_mul_left (a.factorization 2 + 1) h'
      nlinarith
    rcases lt_trichotomy (2*a) n with lt | eq | gt
    · have hx := hmax (2*a) (Finset.mem_Ico.mpr ⟨by omega,lt⟩)
      omega
    · rw [eq] at hu2
      omega
    · exact gt
  refine ⟨a,m,ha2,am,hmn,near,by omega,haeq.trans hmeq.symm,?_,?_,?_⟩
  · intro i hi lt
    have hiS : i ∈ S := Finset.mem_Ico.mpr ⟨hi,by omega⟩
    rw [haeq]
    refine lt_of_le_of_ne (hmax i hiS) (fun e => ?_)
    exact lt.not_ge (Finset.min'_le T i (Finset.mem_filter.mpr ⟨hiS,e⟩))
  · intro i hi le
    rw [haeq]
    rcases lt_or_eq_of_le le with lt | rfl
    · exact hmax i (Finset.mem_Ico.mpr ⟨hi,lt⟩)
    exact hd.le
  · intro i lo lt
    have hiS : i ∈ S := Finset.mem_Ico.mpr ⟨by omega,lt⟩
    rw [hmeq]
    refine lt_of_le_of_ne (hmax i hiS) (fun e => ?_)
    exact lo.not_ge (Finset.le_max' T i (Finset.mem_filter.mpr ⟨hiS,e⟩))

/-- Finite integer comparison on the restricted set. Here m is the last
position attaining the previous maximum. -/
def H1 : Prop :=
  ∀ n t m : ℕ, 2 ≤ n → n < 2^641 → 12 ∣ n →
  t.Prime → n.factorization t = 1 →
  (∀ q : ℕ, q.Prime → q ∣ n → q ≤ t) →
  (∀ q : ℕ, q.Prime → t < q ^ (n.factorization q + 2)) →
  (∀ q r : ℕ, q.Prime → r.Prime → q < r → n.factorization r ≤ n.factorization q + 1) →
  (∀ q k : ℕ, q.Prime → 2*k+1 ≤ n.factorization q → Nat.lcmUpto (q^k) ∣ n) →
  2 ≤ m → m < n → n < 2*m → d n < d m →
  (∀ i : ℕ, 1 ≤ i → i ≤ n → d i ≤ d m) →
  (∀ i : ℕ, m < i → i < n → d i < d m) →
  200 * d n * (n-m) ≤ 69 * (d m - d n) * m * Nat.log 2 (m^2)

/-- A bound on the length of each later interval of constant maximum divisor
count. Here a is a strict count record, b any endpoint before the next record,
and c can be chosen to attain the second highest distinct count up to b. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 2^640 ≤ a → a < b →
  (∀ i : ℕ, 1 ≤ i → i < a → d i < d a) →
  (∀ i : ℕ, 1 ≤ i → i ≤ b → d i ≤ d a) →
  1 ≤ c → c ≤ b → d c < d a →
  3 * d c * (b-a) ≤ 2 * (d a - d c) * a * Nat.log 2 a

lemma longer_gap {a n : ℕ} (ha : 2 ≤ a)
    (h : 3 * d n * (n-a) ≤ 2 * (d a - d n) * a * Nat.log 2 a) :
    200 * d n * (n-a) ≤ 69 * (d a - d n) * a * Nat.log 2 (a^2) := by
  have hj : 2 * Nat.log 2 a ≤ Nat.log 2 (a^2) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  have hh := Nat.mul_le_mul_left (69 * (d a - d n) * a) hj
  apply le_trans _ hh
  nlinarith only [h, Nat.zero_le ((d a - d n)*a*Nat.log 2 a)]

theorem main : H1 → H2 → OMA.R_mo_44865_R2.H2 := by
  intro low high n hn _
  refine ⟨fun hr => ?_, forward⟩
  have hn' : 0 < n := by omega
  by_cases h12 : 12 ∣ n
  swap
  · exact low_record ((sparse_records hn' h12).mp hr)
  obtain ⟨t,ht,hd,top⟩ := largest hn
  have hv := ht.factorization_pos_of_dvd hn'.ne' hd
  by_cases he : 2 ≤ n.factorization t
  · exact (repeated_iff hn' ht top he).mp hr
  by_contra bad
  obtain ⟨a,m,ha,am,mn,near,drop,same,first,peak,last⟩ := endpoints hn bad
  by_cases cut : 2^640 ≤ a
  · have sep := high a n n cut (am.trans_lt mn) first peak hn' le_rfl drop
    exact gap_test ha (am.trans_lt mn) drop (longer_gap ha sep) hr
  have small : n < 2^641 := by rw [show (641:ℕ) = 640+1 by rfl, pow_succ]; omega
  have sep := low n t m hn small h12 ht (by omega) top
    (fun _ hq => prime_ceiling hn' hr ht hd hq)
    (fun _ _ hq hq' lt => exponent_order hn' hr hq hq' lt)
    (fun _ _ hq hpow => lcm_of_power hn' hr hq hpow)
    (ha.trans am) mn (by omega) (by omega)
    (fun i hi hle => (peak i hi hle).trans same.le) last
  exact gap_test (ha.trans am) mn (by omega) sep hr

end OMA.R_mo_44865_R2_H2_R2
