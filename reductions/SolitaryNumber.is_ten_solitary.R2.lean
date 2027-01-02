import FormalConjectures.Wikipedia.SolitaryNumber

/-
Reduction SolitaryNumber.is_ten_solitary.R2.

Unconditional reduction of IsSolitary 10 beyond R1, splitting odd square friends of 10
using Ward (2008) structural theorems:
  * Inside this reduction file we unconditionally prove:
    1. Abundancy monotonicity `d ∣ m → σ 1 d * m ≤ σ 1 m * d` and strict inequality when `d < m`.
    2. Complete closure of all even friends of 10 (`Even m → Friendly m 10 → m = 10`) in a few lines
       via `10 ∣ m` and strict divisor-sum monotonicity.
    3. Complete closure of all non-square odd friends (`Odd m → Friendly m 10 → IsSquare m ∧ 25 ∣ m`).
    4. Exact prime-power factorization `σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)`
       and strict upper bound `(p - 1) * σ 1 (p ^ k) < p * p ^ k`.
  * Zero over-strengthening split of odd square friends `m` (`25 ∣ m`):
    - H1: `3 ∣ m` is impossible (Ward 2008: forces `9 ‖ m`, hence `13 ∣ m`, exceeding `9 / 5`).
    - H2: `3 ∤ m` with either `m.primeFactors.card ≤ 4` or no prime `p ≡ 1 (mod 3)` is impossible
      (Ward 2008: `σ(m) ≡ 1 (mod 3)` contradicts `9 ∣ σ(m)`, and `(5/4)(7/6)(11/10)(13/12) < 9/5`).
    - H3: open core (`0 < m`, `Odd m`, `IsSquare m`, `25 ∣ m`, `¬ 3 ∣ m`,
      `5 ≤ m.primeFactors.card`, `∃ p ∈ m.primeFactors, p % 3 = 1`).
-/

namespace OMA.R_SolitaryNumber_is_ten_solitary_R2

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Ward (2008) Case 1: no odd square multiple of 25 divisible by 3 is a friend of 10. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → IsSquare m → 25 ∣ m → 3 ∣ m → 5 * σ 1 m ≠ 9 * m

/-- Ward (2008) Case 2: no odd square multiple of 25 not divisible by 3 with at most 4 distinct
    prime factors, or with no prime divisor congruent to 1 mod 3, is a friend of 10. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → IsSquare m → 25 ∣ m → ¬ 3 ∣ m →
    (m.primeFactors.card ≤ 4 ∨ ∀ p ∈ m.primeFactors, p % 3 ≠ 1) →
    5 * σ 1 m ≠ 9 * m

/-- Open core: no odd square multiple of 25 not divisible by 3 with at least 5 distinct prime
    factors and at least one prime divisor congruent to 1 mod 3 is a friend of 10. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → IsSquare m → 25 ∣ m → ¬ 3 ∣ m →
    5 ≤ m.primeFactors.card → (∃ p ∈ m.primeFactors, p % 3 = 1) →
    5 * σ 1 m ≠ 9 * m

/-- Abundancy monotonicity: if `d ∣ m` and `0 < m`, then `σ 1 d * m ≤ σ 1 m * d`. -/
lemma sigma_ge_of_dvd {d m : ℕ} (hd : d ∣ m) (hm : 0 < m) : σ 1 d * m ≤ σ 1 m * d := by
  obtain ⟨q, hq⟩ := hd
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at hq
    omega
  have hsub : (d.divisors.image (· * q)) ⊆ m.divisors := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Nat.mem_divisors] at hx ⊢
    refine ⟨?_, hm.ne'⟩
    rw [hq]
    exact mul_dvd_mul_right hx.1 q
  have hsum : σ 1 d * q ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.sum_mul]
    calc ∑ x ∈ d.divisors, x * q
        = ∑ y ∈ d.divisors.image (· * q), y := by
          symm
          exact Finset.sum_image (fun a _ b _ hab => mul_right_cancel₀ hq_pos.ne' hab)
      _ ≤ ∑ y ∈ m.divisors, y := Finset.sum_le_sum_of_subset hsub
  calc σ 1 d * m = σ 1 d * (d * q) := by rw [hq]
    _ = (σ 1 d * q) * d := by ring
    _ ≤ σ 1 m * d := Nat.mul_le_mul_right d hsum

/-- Strict abundancy monotonicity: if `d ∣ m` and `d < m`, then `σ 1 d * m < σ 1 m * d`. -/
lemma sigma_gt_of_dvd_lt {d m : ℕ} (hd : d ∣ m) (hd_pos : 0 < d) (hlt : d < m) :
    σ 1 d * m < σ 1 m * d := by
  obtain ⟨q, hq⟩ := hd
  have hm : 0 < m := lt_trans hd_pos hlt
  have hq1 : 1 < q := by
    by_contra hle
    have hq_le : q ≤ 1 := by omega
    have : d * q ≤ d * 1 := Nat.mul_le_mul_left d hq_le
    omega
  have hsub : (insert 1 (d.divisors.image (· * q))) ⊆ m.divisors := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩
    · rw [Nat.mem_divisors] at hx ⊢
      exact ⟨hq ▸ mul_dvd_mul_right hx.1 q, hm.ne'⟩
  have hnotmem : 1 ∉ d.divisors.image (· * q) := by
    rw [Finset.mem_image]
    rintro ⟨x, hx, hxq⟩
    have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 hd_pos
    have : 1 * q ≤ x * q := Nat.mul_le_mul_right q hx_pos
    omega
  have hsum : σ 1 d * q + 1 ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.sum_mul]
    have himg : ∑ y ∈ d.divisors.image (· * q), y = ∑ x ∈ d.divisors, x * q :=
      Finset.sum_image (fun a _ b _ hab => mul_right_cancel₀ (by omega) hab)
    have hle : ∑ y ∈ insert 1 (d.divisors.image (· * q)), y ≤ ∑ y ∈ m.divisors, y :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert hnotmem, himg] at hle
    omega
  have hmul : (σ 1 d * q + 1) * d ≤ σ 1 m * d := Nat.mul_le_mul_right d hsum
  nlinarith [hq]

/-- Prime-power sum-of-divisors formula. -/
lemma sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

/-- Strict prime-power abundancy upper bound: `(p - 1) * σ 1 (p ^ k) < p * p ^ k`. -/
lemma sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * σ 1 (p ^ k) < p * p ^ k := by
  rw [sigma_prime_pow_eq hp k]
  have hgeom : (∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    induction k with
    | zero =>
      simp
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc]
      have hle : p ^ (k + 1) ≤ p ^ (k + 1) * p := Nat.le_mul_of_pos_right _ hp.pos
      zify [hp1, hle] at ih ⊢
      have hpow : (p : ℤ) ^ (k + 1 + 1) = (p : ℤ) ^ (k + 1) * (p : ℤ) := _root_.pow_succ _ _
      linarith
  rw [_root_.pow_succ'] at hgeom
  nlinarith

/-- Multiplicative factorization of `σ 1 n` over `n.primeFactors`. -/
lemma sigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  have hprod : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (f p) (f q)) →
      σ 1 (∏ p ∈ s, f p) = ∏ p ∈ s, σ 1 (f p) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hcop
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop_a : Nat.Coprime (f a) (∏ p ∈ s, f p) :=
        Nat.Coprime.prod_right fun p hp =>
          hcop a (Finset.mem_insert_self a s) p (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a,
        ih (fun p hp q hq hpq =>
          hcop p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq)]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  exact hprod n.primeFactors (fun p => p ^ n.factorization p) (fun p hp q hq hpq =>
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)

/-- Even friends of 10 must equal 10. -/
lemma even_friend_eq_ten {m : ℕ} (hm : 0 < m) (heven : Even m) (hfr : 5 * σ 1 m = 9 * m) :
    m = 10 := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp heven
  have h5 : 5 ∣ m := by
    have h59 : 5 ∣ 9 * m := ⟨σ 1 m, hfr.symm⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 9) h59)
  have h10 : 10 ∣ m := by
    have hcop : Nat.Coprime 2 5 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h2 h5
  by_contra hne
  have hge10 : 10 ≤ m := Nat.le_of_dvd hm h10
  have hlt : 10 < m := by omega
  have hgt := sigma_gt_of_dvd_lt h10 (by norm_num) hlt
  have hsig10 : σ 1 10 = 18 := by decide
  rw [hsig10] at hgt
  omega

/-- Every odd friend of 10 is a perfect square divisible by 25. -/
lemma odd_friend_isSquare_and_25_dvd {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hfr : 5 * σ 1 m = 9 * m) : IsSquare m ∧ 25 ∣ m := by
  have hodd_sig : Odd (σ 1 m) := by
    have hodd9m : Odd (9 * m) := Odd.mul (by decide) hodd
    rw [← hfr] at hodd9m
    exact (Nat.odd_mul.mp hodd9m).2
  have hfac_even : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := Odd.of_dvd_nat hodd hp_dvd
    have hsig_dvd : σ 1 (p ^ m.factorization p) ∣ σ 1 m := by
      rw [sigma_eq_prod_primeFactors hm.ne']
      exact Finset.dvd_prod_of_mem _ hp
    have hsig_odd : Odd (σ 1 (p ^ m.factorization p)) := Odd.of_dvd_nat hodd_sig hsig_dvd
    rw [sigma_prime_pow_eq hprime] at hsig_odd
    have hmod : (∑ i ∈ Finset.range (m.factorization p + 1), p ^ i) % 2 =
        (m.factorization p + 1) % 2 := by
      have hpmod : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      have hterm : ∀ i, p ^ i % 2 = 1 := fun i => by rw [Nat.pow_mod, hpmod, one_pow]; norm_num
      induction (m.factorization p + 1) with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, hterm k]
        omega
    have hsig_mod : (∑ i ∈ Finset.range (m.factorization p + 1), p ^ i) % 2 = 1 :=
      Nat.odd_iff.mp hsig_odd
    rw [hmod] at hsig_mod
    exact Nat.even_iff.mpr (by omega)
  have hsq : IsSquare m := by
    refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨k, hk⟩ := hfac_even p hp
    have hdiv : m.factorization p / 2 = k := by omega
    rw [hdiv, hk, pow_add]
  have h5 : 5 ∣ m :=
    (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 9) ⟨σ 1 m, hfr.symm⟩)
  have h25 : 25 ∣ m := by
    obtain ⟨r, rfl⟩ := hsq
    have h5r : 5 ∣ r := (Nat.prime_five.dvd_mul.mp h5).elim id id
    obtain ⟨s, rfl⟩ := h5r
    exact ⟨s * s, by ring⟩
  exact ⟨hsq, h25⟩

theorem main : H1 → H2 → H3 → type_of% @SolitaryNumber.is_ten_solitary := by
  intro h1 h2 h3
  refine ⟨by norm_num, ?_⟩
  intro m ⟨hm, _, hfr⟩
  have hsig10 : σ 1 10 = 18 := by decide
  rw [hsig10] at hfr
  have hfr5 : 5 * σ 1 m = 9 * m := by omega
  rcases Nat.even_or_odd m with heven | hodd
  · exact even_friend_eq_ten hm heven hfr5
  · exfalso
    obtain ⟨hsq, h25⟩ := odd_friend_isSquare_and_25_dvd hm hodd hfr5
    by_cases h3dvd : 3 ∣ m
    · exact h1 m hm hodd hsq h25 h3dvd hfr5
    · by_cases hsmall : m.primeFactors.card ≤ 4 ∨ ∀ p ∈ m.primeFactors, p % 3 ≠ 1
      · exact h2 m hm hodd hsq h25 h3dvd hsmall hfr5
      · have h5 : 5 ≤ m.primeFactors.card := by
          by_contra hlt
          exact hsmall (Or.inl (by omega))
        have hex : ∃ p ∈ m.primeFactors, p % 3 = 1 := by
          by_contra hall
          exact hsmall (Or.inr fun p hp h1 => hall ⟨p, hp, h1⟩)
        exact h3 m hm hodd hsq h25 h3dvd h5 hex hfr5

end OMA.R_SolitaryNumber_is_ten_solitary_R2
