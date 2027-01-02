import OMAReductions.R_SolitaryNumber_is_ten_solitary_R2

/-
Step SolitaryNumber.is_ten_solitary.R2.H2:
Ward (2008): no odd square multiple of 25 not divisible by 3 can be a friend of 10 if either
  (a) it has no prime factor congruent to 1 mod 3, or
  (b) it has at most 4 distinct prime factors.

Proof:
  (a) Every prime `p ∣ m` satisfies `p % 3 = 2` (since `3 ∤ m` and `p % 3 ≠ 1`). Because `m` is
      a square, every exponent `e = m.factorization p` is even, so `σ(p^e) = ∑_{i=0}^e p^i ≡ 1 (mod 3)`.
      Multiplying over all prime factors gives `σ(m) ≡ 1 (mod 3)`, contradicting `9 ∣ σ(m)`.
  (b) From `(p - 1) * σ(p^k) < p * p^k`, multiplying over `p ∈ m.primeFactors` gives
      `(∏ (p - 1)) * σ(m) < (∏ p) * m`. Every prime in `m.primeFactors \ {5}` is an odd prime
      not equal to 3 or 5, hence lies in `{7, 11, 13, ...}`. With at most 3 such primes,
      `∏_{p ∈ m.primeFactors} p / (p - 1) ≤ (5/4) * (7/6) * (11/10) * (13/12) = 1001 / 576 < 9 / 5`
      (`5 * 1001 = 5005 < 5184 = 9 * 576`), contradicting `5 * σ(m) = 9 * m`.
-/

namespace OMA.Proof_SolitaryNumber_is_ten_solitary_R2_H2

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_SolitaryNumber_is_ten_solitary_R2

/-- For `p ≡ 2 (mod 3)` and even `2a`, `σ(p^(2a)) ≡ 1 (mod 3)`. -/
private lemma sigma_prime_pow_mod3_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) (a : ℕ) :
    σ 1 (p ^ (2 * a)) % 3 = 1 := by
  rw [sigma_prime_pow_eq hp (2 * a)]
  induction a with
  | zero => simp
  | succ a ih =>
    have hrew : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by omega
    rw [hrew, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [Nat.add_mod, Nat.add_mod (∑ i ∈ Finset.range (2 * a + 1), p ^ i), ih]
    have hp_odd : p ^ (2 * a + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp2, pow_succ, pow_mul]
      have h4 : (2 ^ 2 : ℕ) % 3 = 1 := by decide
      rw [Nat.mul_mod, Nat.pow_mod, h4, one_pow]
      decide
    have hp_even : p ^ (2 * a + 1 + 1) % 3 = 1 := by
      rw [pow_succ, Nat.mul_mod, hp_odd, hp2]
    rw [hp_odd, hp_even]

/-- If `m` is an odd square, then every prime-factor exponent of `m` is even. -/
private lemma factorization_even_of_isSquare {m : ℕ} (hm : 0 < m) (hsq : IsSquare m)
    (p : ℕ) : Even (m.factorization p) := by
  obtain ⟨r, rfl⟩ := hsq
  have hr : r ≠ 0 := by intro h; rw [h, mul_zero] at hm; exact lt_irrefl 0 hm
  rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
  exact ⟨r.factorization p, rfl⟩

/-- Product bound `576 * ∏_{p ∈ S} p ≤ 1001 * ∏_{p ∈ S} (p - 1)` when `S` has at most 3 primes `≥ 7`. -/
private lemma ratio_bound_three_primes (S : Finset ℕ) (hcard : S.card ≤ 3)
    (hprime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p) :
    576 * (5 * ∏ p ∈ S, p) ≤ 1001 * (4 * ∏ p ∈ S, (p - 1)) := by
  have h7 : ∀ p ∈ S, 7 ≤ p := fun p hp => (hprime p hp).2
  have h_no_8_9_10 : ∀ p ∈ S, p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
    intro p hp
    obtain ⟨hpr, hge⟩ := hprime p hp
    by_contra h
    have hlt : p < 17 := by omega
    have hne7 : p ≠ 7 := by omega
    have hne11 : p ≠ 11 := by omega
    have hne13 : p ≠ 13 := by omega
    interval_cases p <;> first | exact hne7 rfl | exact hne11 rfl | exact hne13 rfl | norm_num at hpr
  have hmon : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b * (a - 1) ≤ a * (b - 1) := by
    intro a b ha hab
    zify [ha, le_trans ha hab]
    nlinarith
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0]
    norm_num
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hp7 : 7 ≤ p := h7 p (Finset.mem_singleton_self p)
    simp only [Finset.prod_singleton]
    omega
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
    have hp : p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := h_no_8_9_10 p (by simp)
    have hq : q = 7 ∨ q = 11 ∨ q = 13 ∨ 17 ≤ q := h_no_8_9_10 q (by simp)
    rw [Finset.prod_pair hpq, Finset.prod_pair hpq]
    have h2_ord : ∀ x y : ℕ, x < y →
        (x = 7 ∨ x = 11 ∨ x = 13 ∨ 17 ≤ x) →
        (y = 7 ∨ y = 11 ∨ y = 13 ∨ 17 ≤ y) →
        x * y * 60 ≤ (x - 1) * (y - 1) * 77 := by
      intro x y hxy hx hy
      have hx7 : 7 ≤ x := by omega
      have hy11 : 11 ≤ y := by omega
      have h1 := hmon 7 x (by norm_num) hx7
      have h2 := hmon 11 y (by norm_num) hy11
      have h12 : (x * 6) * (y * 10) ≤ (7 * (x - 1)) * (11 * (y - 1)) := Nat.mul_le_mul h1 h2
      linarith
    have hle : p * q * 60 ≤ (p - 1) * (q - 1) * 77 := by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact h2_ord p q hlt hp hq
      · have := h2_ord q p hgt hq hp; linarith
    nlinarith
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp h3
    have hp : p = 7 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := h_no_8_9_10 p (by simp)
    have hq : q = 7 ∨ q = 11 ∨ q = 13 ∨ 17 ≤ q := h_no_8_9_10 q (by simp)
    have hr : r = 7 ∨ r = 11 ∨ r = 13 ∨ 17 ≤ r := h_no_8_9_10 r (by simp)
    have hp_not : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
    rw [Finset.prod_insert hp_not, Finset.prod_pair hqr,
      Finset.prod_insert hp_not, Finset.prod_pair hqr]
    have h3_ord : ∀ x y z : ℕ, x < y → y < z →
        (x = 7 ∨ x = 11 ∨ x = 13 ∨ 17 ≤ x) →
        (y = 7 ∨ y = 11 ∨ y = 13 ∨ 17 ≤ y) →
        (z = 7 ∨ z = 11 ∨ z = 13 ∨ 17 ≤ z) →
        720 * (x * y * z) ≤ 1001 * ((x - 1) * (y - 1) * (z - 1)) := by
      intro x y z hxy hyz hx hy hz
      have hx7 : 7 ≤ x := by omega
      have hy11 : 11 ≤ y := by omega
      have hz13 : 13 ≤ z := by omega
      have h1 := hmon 7 x (by norm_num) hx7
      have h2 := hmon 11 y (by norm_num) hy11
      have h3 := hmon 13 z (by norm_num) hz13
      have h12 : (x * 6) * (y * 10) ≤ (7 * (x - 1)) * (11 * (y - 1)) := Nat.mul_le_mul h1 h2
      have h123 : (x * 6) * (y * 10) * (z * 12) ≤
          (7 * (x - 1)) * (11 * (y - 1)) * (13 * (z - 1)) := Nat.mul_le_mul h12 h3
      linarith
    have hbound : 720 * (p * (q * r)) ≤ 1001 * ((p - 1) * ((q - 1) * (r - 1))) := by
      rcases lt_or_gt_of_ne hpq with hpq' | hqp'
      · rcases lt_or_gt_of_ne hqr with hqr' | hrq'
        · have := h3_ord p q r hpq' hqr' hp hq hr; linarith
        · rcases lt_or_gt_of_ne hpr with hpr' | hrp'
          · have := h3_ord p r q hpr' hrq' hp hr hq; linarith
          · have := h3_ord r p q hrp' hpq' hr hp hq; linarith
      · rcases lt_or_gt_of_ne hpr with hpr' | hrp'
        · have := h3_ord q p r hqp' hpr' hq hp hr; linarith
        · rcases lt_or_gt_of_ne hqr with hqr' | hrq'
          · have := h3_ord q r p hqr' hrp' hq hr hp; linarith
          · have := h3_ord r q p hrq' hqp' hr hq hp; linarith
    nlinarith

end OMA.Proof_SolitaryNumber_is_ten_solitary_R2_H2

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R2.H2 := by
  intro m hm hodd hsq h25 hnot3 hcase hfr
  open Nat ArithmeticFunction OMA.R_SolitaryNumber_is_ten_solitary_R2
    OMA.Proof_SolitaryNumber_is_ten_solitary_R2_H2 in
  rcases hcase with hcard | hnomod1
  · have h5mem : 5 ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_five, dvd_trans (by decide : 5 ∣ 25) h25, hm.ne'⟩
    let S := m.primeFactors.erase 5
    have hScard : S.card ≤ 3 := by
      have h1 : S.card = m.primeFactors.card - 1 := Finset.card_erase_of_mem h5mem
      omega
    have hSprime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
      intro p hp
      have hne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
      have hmem : p ∈ m.primeFactors := (Finset.mem_erase.mp hp).2
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
      have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
      have hne2 : p ≠ 2 := fun h => by
        rw [h] at hdvd
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)
      have hne3 : p ≠ 3 := fun h => hnot3 (h ▸ hdvd)
      have hge2 : 2 ≤ p := hpr.two_le
      have hge7 : 7 ≤ p := by
        by_contra hlt
        interval_cases p <;> first | exact hne2 rfl | exact hne3 rfl | exact hne5 rfl | norm_num at hpr
      exact ⟨hpr, hge7⟩
    have hprod_lt : (∏ p ∈ m.primeFactors, (p - 1)) * σ 1 m < (∏ p ∈ m.primeFactors, p) * m := by
      rw [sigma_eq_prod_primeFactors hm.ne']
      conv_rhs =>
        arg 2
        rw [← Nat.prod_factorization_pow_eq_self hm.ne', Finsupp.prod, Nat.support_factorization]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_lt_prod_of_nonempty (fun p hp => ?_) (fun p hp => ?_) ⟨5, h5mem⟩
      · have hpr := Nat.prime_of_mem_primeFactors hp
        exact Nat.mul_pos (by have := hpr.two_le; omega) (ArithmeticFunction.sigma_pos 1 _ (pow_pos hpr.pos _).ne')
      · exact sigma_prime_pow_lt (Nat.prime_of_mem_primeFactors hp) (m.factorization p)
    have hsplit1 : (∏ p ∈ m.primeFactors, p) = 5 * ∏ p ∈ S, p := by
      rw [← Finset.mul_prod_erase _ _ h5mem]
    have hsplit2 : (∏ p ∈ m.primeFactors, (p - 1)) = 4 * ∏ p ∈ S, (p - 1) := by
      rw [← Finset.mul_prod_erase _ _ h5mem]
    rw [hsplit1, hsplit2] at hprod_lt
    have hrb := ratio_bound_three_primes S hScard hSprime
    have h5lt : (4 * ∏ p ∈ S, (p - 1)) * (9 * m) < 5 * ((5 * ∏ p ∈ S, p) * m) := by
      calc (4 * ∏ p ∈ S, (p - 1)) * (9 * m)
          = (4 * ∏ p ∈ S, (p - 1)) * (5 * σ 1 m) := by rw [← hfr]
        _ = 5 * ((4 * ∏ p ∈ S, (p - 1)) * σ 1 m) := by ring
        _ < 5 * ((5 * ∏ p ∈ S, p) * m) := Nat.mul_lt_mul_of_pos_left hprod_lt (by norm_num)
    have hpos_prod : 0 < 4 * ∏ p ∈ S, (p - 1) := by
      refine Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => ?_)
      have := (hSprime p hp).2
      omega
    nlinarith
  · have hmod1 : σ 1 m % 3 = 1 := by
      rw [sigma_eq_prod_primeFactors hm.ne']
      have hall : ∀ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) % 3 = 1 := by
        intro p hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hne3 : p ≠ 3 := fun h => hnot3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
        have hne0 : p % 3 ≠ 0 := fun h => by
          have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
          exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h3p).symm
        have hne1 : p % 3 ≠ 1 := hnomod1 p hp
        have hp2 : p % 3 = 2 := by omega
        obtain ⟨a, ha⟩ := factorization_even_of_isSquare hm hsq p
        rw [show m.factorization p = 2 * a by omega]
        exact sigma_prime_pow_mod3_eq_one hpr hp2 a
      have hprod_mod : ∀ (t : Finset ℕ), (∀ p ∈ t, σ 1 (p ^ m.factorization p) % 3 = 1) →
          (∏ p ∈ t, σ 1 (p ^ m.factorization p)) % 3 = 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert p s hps ih =>
          intro h
          rw [Finset.prod_insert hps, Nat.mul_mod, h p (Finset.mem_insert_self p s),
            ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]
      exact hprod_mod m.primeFactors hall
    have h3sig : 3 ∣ σ 1 m := by
      have h3_5sig : 3 ∣ 5 * σ 1 m := ⟨3 * m, by linarith⟩
      exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 5) h3_5sig
    have hmod0 : σ 1 m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3sig
    rw [hmod1] at hmod0
    exact absurd hmod0 (by decide)
