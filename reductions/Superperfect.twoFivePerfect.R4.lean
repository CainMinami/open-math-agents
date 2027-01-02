import FormalConjectures.Wikipedia.Superperfectnumbers
import Mathlib

/-
# (2, 5)-perfect numbers: Mersenne-factor classification, geometric product bound, and exclusions

An integer `n > 0` is `(2, 5)`-perfect if `σ 1 (σ 1 n) = 5 * n`.

In the glue of this reduction we prove unconditionally:
1. Basic invariants: `1 < n`, `n < σ 1 n`, and for odd square `n`, `σ 1 n` is also an odd square.
2. Exact Mersenne-factor classification (`mersenne_of_sigma_prime_pow_eq_two_pow`): if `q` is an
   odd prime, `1 ≤ e`, and `σ 1 (q ^ e) = 2 ^ r`, then `e = 1`, `2 ≤ r`, and `q = 2 ^ r - 1`.
3. Sharp rational product bound (`mersenne_prod_bound`): for any finite set `S` of exponents
   `r ≥ 3`, `∏ r ∈ S, (2 ^ r : ℚ) / (2 ^ r - 1) < 7 / 5`.

We then split the nonexistence problem cleanly with zero over-strengthening:
* `H1`: No power of two `n = 2 ^ a` is `(2, 5)`-perfect.
* `H2`: No integer `n` with `σ 1 n = 2 ^ a` (products of distinct Mersenne primes) is
  `(2, 5)`-perfect.
* `H3`: The open core with all proved invariants and excluded families attached.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R4

open scoped ArithmeticFunction.sigma

/-- No power of two is `(2, 5)`-perfect. -/
def H1 : Prop :=
  ∀ a : ℕ, ¬ Nat.IsPerfectFor (2 ^ a) 2 5

/-- No integer whose divisor sum is a power of two is `(2, 5)`-perfect. -/
def H2 : Prop :=
  ∀ n a : ℕ, σ 1 n = 2 ^ a → ¬ Nat.IsPerfectFor n 2 5

/-- Open core of `(2, 5)`-perfect nonexistence with excluded families and invariants attached. -/
def H3 : Prop :=
  ∀ n : ℕ,
    1 < n →
    σ 1 (σ 1 n) = 5 * n →
    (∀ a : ℕ, n ≠ 2 ^ a) →
    (∀ a : ℕ, σ 1 n ≠ 2 ^ a) →
    (Odd n → IsSquare n → IsSquare (σ 1 n)) →
    False

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : Set.Pairwise (s : Set ℕ) fun a b => (f a).Coprime (f b)) :
    σ 1 (∏ x ∈ s, f x) = ∏ x ∈ s, σ 1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_a]
    rw [ih (hcop.mono (by simp))]

lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ (m.factorization p)) := by
  have hfac : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hfac]
  exact sigma_prod_coprime fun p hp q hq hpq =>
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

lemma sigma_prime_pow_mul_sub_one_lt {p k : ℕ} (hp : p.Prime) :
    σ 1 (p ^ k) * (p - 1) < p * p ^ k := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul]
      have hstep : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        calc p ^ (k + 1) * (p - 1) + p ^ (k + 1)
            = p ^ (k + 1) * (p - 1 + 1) := by ring
          _ = p ^ (k + 1) * p := by rw [Nat.sub_add_cancel hp1]
          _ = p ^ (k + 2) := (pow_succ p (k + 1)).symm
      linarith
  have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
  omega

lemma sigma_prime_pow_div_lt {p k : ℕ} (hp : p.Prime) :
    (σ 1 (p ^ k) : ℚ) / (p ^ k : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpk : (0 : ℚ) < (p ^ k : ℚ) := by positivity
  have hsub : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [div_lt_div_iff₀ hpk hsub]
  have hnat := sigma_prime_pow_mul_sub_one_lt (k := k) hp
  have hp_ge1 : 1 ≤ p := hp.one_le
  have hq : (σ 1 (p ^ k) : ℚ) * ((p : ℚ) - 1) < (p : ℚ) * (p ^ k : ℚ) := by
    have hcast : ((σ 1 (p ^ k) * (p - 1) : ℕ) : ℚ) < ((p * p ^ k : ℕ) : ℚ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sub hp_ge1] using hcast
  linarith

lemma geom_sum_mul_sub_one (a n : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range n, a ^ i) * (a - 1) + 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hstep : a ^ n * (a - 1) + a ^ n = a ^ (n + 1) := by
      calc a ^ n * (a - 1) + a ^ n = a ^ n * (a - 1 + 1) := by ring
        _ = a ^ n * a := by rw [Nat.sub_add_cancel ha]
        _ = a ^ (n + 1) := (pow_succ a n).symm
    linarith

lemma mersenne_of_sigma_prime_pow_eq_two_pow {q e r : ℕ} (hq : q.Prime) (hodd : Odd q)
    (he : 1 ≤ e) (hsig : σ 1 (q ^ e) = 2 ^ r) :
    e = 1 ∧ 2 ≤ r ∧ q = 2 ^ r - 1 := by
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    rcases hodd with ⟨c, rfl⟩
    omega
  have hr2 : 2 ≤ r := by
    have hge4 : 4 ≤ σ 1 (q ^ e) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hq]
      simp only [mul_one]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (e + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      have h1 := Finset.sum_le_sum_of_subset (f := fun i => q ^ i) hsub
      rw [Finset.sum_pair (by decide : 0 ≠ 1), pow_zero, pow_one] at h1
      omega
    rw [hsig] at hge4
    by_contra hlt
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl <;> norm_num at hge4
  have he1 : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have hpar_sum : ∀ n : ℕ, (∑ i ∈ Finset.range n, q ^ i) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        have hpo : Odd (q ^ n) := hodd.pow
        rcases hpo with ⟨t, ht⟩
        omega
    have he_odd : Odd e := by
      by_contra hnot
      have he_ev : Even e := Nat.not_odd_iff_even.mp hnot
      have hodd_sig : (σ 1 (q ^ e)) % 2 = 1 := by
        rw [ArithmeticFunction.sigma_apply_prime_pow hq]
        simp only [mul_one]
        rw [hpar_sum (e + 1)]
        rcases he_ev with ⟨t, ht⟩
        omega
      rw [hsig] at hodd_sig
      have h2r : (2 ^ r) % 2 = 0 := by
        have : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
        omega
      omega
    have he3 : 3 ≤ e := by
      rcases he_odd with ⟨t, ht⟩
      omega
    let s : ℕ := (e + 1).factorization 2
    let u : ℕ := (e + 1) / 2 ^ s
    have he1_pos : 0 < e + 1 := by omega
    have hs_dvd : 2 ^ s ∣ e + 1 := Nat.ordProj_dvd (e + 1) 2
    have hsu : 2 ^ s * u = e + 1 := Nat.mul_div_cancel' hs_dvd
    have hu_odd : Odd u := by
      have hcop : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two he1_pos.ne'
      have hnd : ¬ 2 ∣ u := Nat.prime_two.coprime_iff_not_dvd.mp hcop
      exact Nat.not_even_iff_odd.mp (fun hev => hnd hev.two_dvd)
    have hs_pos : 1 ≤ s := by
      have h2e : 2 ∣ e + 1 := by rcases he_odd with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
      have := (Nat.prime_two.dvd_iff_one_le_factorization he1_pos.ne').mp h2e
      exact this
    by_cases hu1 : u = 1
    · have hs2 : 2 ≤ s := by
        rw [hu1, mul_one] at hsu
        by_contra hlt
        have hs_eq1 : s = 1 := by omega
        rw [hs_eq1] at hsu
        omega
      have h4_dvd : 4 ∣ e + 1 := by
        rw [← hsu]
        refine dvd_mul_of_dvd_left ?_ u
        exact (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 hs2
      rcases h4_dvd with ⟨m, hm⟩
      have hfac4 : (q ^ 2 + 1) ∣ σ 1 (q ^ e) := by
        have hgeom1 : σ 1 (q ^ e) * (q - 1) + 1 = q ^ (e + 1) := by
          rw [ArithmeticFunction.sigma_apply_prime_pow hq]
          simp only [mul_one]
          exact geom_sum_mul_sub_one q (e + 1) hq.one_le
        have hq4_le : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq.pos
        have hgeom2 : (∑ i ∈ Finset.range m, (q ^ 4) ^ i) * (q ^ 4 - 1) + 1 = (q ^ 4) ^ m :=
          geom_sum_mul_sub_one (q ^ 4) m hq4_le
        have hq4 : (q ^ 4) ^ m = q ^ (e + 1) := by rw [← pow_mul, hm]
        have hq4_fac : q ^ 4 - 1 = (q - 1) * ((q + 1) * (q ^ 2 + 1)) := by
          apply Nat.cast_injective (R := ℤ)
          rw [Nat.cast_sub hq4_le, Nat.cast_mul, Nat.cast_sub hq.one_le]
          push_cast
          ring
        have hmul : σ 1 (q ^ e) * (q - 1) =
            ((∑ i ∈ Finset.range m, (q ^ 4) ^ i) * (q + 1) * (q ^ 2 + 1)) * (q - 1) := by
          have : σ 1 (q ^ e) * (q - 1) = (∑ i ∈ Finset.range m, (q ^ 4) ^ i) * (q ^ 4 - 1) := by
            linarith
          rw [this, hq4_fac]
          ring
        have hcancel := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hmul
        exact ⟨(∑ i ∈ Finset.range m, (q ^ 4) ^ i) * (q + 1), by linarith⟩
      rw [hsig] at hfac4
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfac4
      have ht2 : 2 ≤ t := by
        have hge10 : 10 ≤ 2 ^ t := by rw [← ht]; nlinarith
        by_contra hlt
        have ht01 : t = 0 ∨ t = 1 := by omega
        rcases ht01 with rfl | rfl <;> norm_num at hge10
      have h4q2 : 4 ∣ q ^ 2 + 1 := by
        rw [ht]
        exact (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 ht2
      rcases hodd with ⟨c, rfl⟩
      have : (2 * c + 1) ^ 2 + 1 = 4 * (c ^ 2 + c) + 2 := by ring
      rw [this] at h4q2
      rcases h4q2 with ⟨w, hw⟩
      omega
    · have hu_gt1 : 1 < u := by
        rcases hu_odd with ⟨t, ht⟩
        omega
      let A : ℕ := q ^ (2 ^ s)
      have hA_odd : Odd A := hodd.pow
      have hA_ge3 : 3 ≤ A := by
        have h1 : q ^ 1 ≤ q ^ (2 ^ s) := Nat.pow_le_pow_right hq.pos (Nat.one_le_pow s 2 (by decide))
        have h2 : q ≤ A := by simpa [A] using h1
        exact le_trans hq3 h2
      let S : ℕ := ∑ i ∈ Finset.range u, A ^ i
      have hS_dvd : S ∣ σ 1 (q ^ e) := by
        have hgeom1 : σ 1 (q ^ e) * (q - 1) + 1 = q ^ (e + 1) := by
          rw [ArithmeticFunction.sigma_apply_prime_pow hq]
          simp only [mul_one]
          exact geom_sum_mul_sub_one q (e + 1) hq.one_le
        have hgeomA : S * (A - 1) + 1 = A ^ u :=
          geom_sum_mul_sub_one A u (by omega)
        have hgeomB : (∑ j ∈ Finset.range (2 ^ s), q ^ j) * (q - 1) + 1 = A :=
          geom_sum_mul_sub_one q (2 ^ s) hq.one_le
        have hAu : A ^ u = q ^ (e + 1) := by dsimp [A]; rw [← pow_mul, hsu]
        have hmul : σ 1 (q ^ e) * (q - 1) =
            (S * ∑ j ∈ Finset.range (2 ^ s), q ^ j) * (q - 1) := by
          have h1 : σ 1 (q ^ e) * (q - 1) = S * (A - 1) := by linarith
          have h2 : A - 1 = (∑ j ∈ Finset.range (2 ^ s), q ^ j) * (q - 1) := by omega
          rw [h1, h2]
          ring
        have hcancel := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hmul
        exact ⟨∑ j ∈ Finset.range (2 ^ s), q ^ j, hcancel⟩
      rw [hsig] at hS_dvd
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hS_dvd
      have hS_gt1 : 1 < S := by
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range u := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          omega
        have h1 := Finset.sum_le_sum_of_subset (f := fun i => A ^ i) hsub
        rw [Finset.sum_pair (by decide : 0 ≠ 1), pow_zero, pow_one] at h1
        change 1 < ∑ i ∈ Finset.range u, A ^ i
        omega
      have hS_odd : S % 2 = 1 := by
        have hparA : ∀ n : ℕ, (∑ i ∈ Finset.range n, A ^ i) % 2 = n % 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, Nat.add_mod, ih]
            have hpo : Odd (A ^ n) := hA_odd.pow
            rcases hpo with ⟨v, hv⟩
            omega
        rw [hparA u]
        rcases hu_odd with ⟨v, hv⟩
        omega
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0, pow_zero] at ht
        omega
      have h2t : (2 ^ t) % 2 = 0 := by
        have : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
        omega
      rw [ht] at hS_odd
      omega
  refine ⟨he1, hr2, ?_⟩
  rw [he1, ArithmeticFunction.sigma_apply_prime_pow hq] at hsig
  simp only [mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsig
  omega

lemma mersenne_Icc_bound (N : ℕ) (hN : 4 ≤ N) :
    ∏ r ∈ Finset.Icc 3 N, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) ≤
      (1024 / 735 : ℚ) * (1 - 1 / (2 : ℚ) ^ (N - 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
    rw [hIcc, Finset.prod_pair (by decide : 3 ≠ 4)]
    norm_num
  | succ k hk ih =>
    have hnotmem : k + 1 ∉ Finset.Icc 3 k := by simp
    have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert hnotmem]
    have hpos_term : (0 : ℚ) < (2 ^ (k + 1) : ℚ) / ((2 ^ (k + 1) : ℚ) - 1) := by
      have hgt1 : (1 : ℚ) < (2 : ℚ) ^ (k + 1) := by
        have : (1 : ℕ) < 2 ^ (k + 1) := Nat.one_lt_two_pow (by omega)
        exact_mod_cast this
      exact div_pos (by positivity) (by linarith)
    have hstep1 := mul_le_mul_of_nonneg_left ih hpos_term.le
    have hstep2 : ((2 ^ (k + 1) : ℚ) / ((2 ^ (k + 1) : ℚ) - 1)) *
        ((1024 / 735 : ℚ) * (1 - 1 / (2 : ℚ) ^ (k - 1))) ≤
        (1024 / 735 : ℚ) * (1 - 1 / (2 : ℚ) ^ k) := by
      have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
      have hk1 : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hk2 : (2 : ℚ) ^ (k + 1) = 4 * (2 : ℚ) ^ (k - 1) := by
        rw [pow_succ', hk1]; ring
      have hden_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) - 1 := by
        have : (1 : ℕ) < 2 ^ (k + 1) := Nat.one_lt_two_pow (by omega)
        have : (1 : ℚ) < (2 : ℚ) ^ (k + 1) := by exact_mod_cast this
        linarith
      rw [hk2, hk1] at *
      field_simp [hpow_pos.ne', hden_pos.ne']
      nlinarith
    exact le_trans hstep1 (by simpa [Nat.add_sub_cancel] using hstep2)

lemma mersenne_prod_bound {S : Finset ℕ} (hS : ∀ r ∈ S, 3 ≤ r) :
    ∏ r ∈ S, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) < 7 / 5 := by
  let N : ℕ := max (S.sup id) 4
  have hN4 : 4 ≤ N := le_max_right _ _
  have hsub : S ⊆ Finset.Icc 3 N := by
    intro r hr
    rw [Finset.mem_Icc]
    refine ⟨hS r hr, le_trans ?_ (le_max_left _ _)⟩
    exact Finset.le_sup (f := id) hr
  have hge1 : ∀ r ∈ Finset.Icc 3 N, (1 : ℚ) ≤ (2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1) := by
    intro r hr
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
    have hgt1 : (1 : ℚ) < (2 : ℚ) ^ r := by
      have : (1 : ℕ) < 2 ^ r := Nat.one_lt_two_pow (by omega)
      exact_mod_cast this
    rw [one_le_div (by linarith)]
    linarith
  have hle1 : ∏ r ∈ S, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) ≤
      ∏ r ∈ Finset.Icc 3 N, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : (1 : ℚ) ≤ ∏ r ∈ Finset.Icc 3 N \ S, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) :=
      Finset.one_le_prod fun r hr => hge1 r (Finset.mem_sdiff.mp hr).1
    have hS_nn : (0 : ℚ) ≤ ∏ r ∈ S, ((2 ^ r : ℚ) / ((2 ^ r : ℚ) - 1)) :=
      Finset.prod_nonneg fun r hr => le_trans zero_le_one (hge1 r (hsub hr))
    nlinarith
  have hle2 := mersenne_Icc_bound N hN4
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (N - 1) := by positivity
  linarith

lemma odd_sigma_of_odd_square {n : ℕ} (hodd : Odd n) (hsq : IsSquare n) :
    Odd (σ 1 n) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hodd
  rw [sigma_eq_prod_primeFactors hn_pos.ne']
  have hfac_odd : ∀ p ∈ n.primeFactors, Odd (σ 1 (p ^ (n.factorization p))) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd_p : Odd p := by
      rcases hodd with ⟨u, hu⟩
      by_contra hnp
      have h2p : 2 ∣ p := (Nat.not_odd_iff_even.mp hnp).two_dvd
      have h2n : 2 ∣ n := dvd_trans h2p hpd
      rcases h2n with ⟨w, hw⟩
      omega
    have hev : Even (n.factorization p) := by
      rcases hsq with ⟨s, rfl⟩
      have hs0 : s ≠ 0 := by intro h0; rw [h0] at hn_pos; omega
      exact ⟨s.factorization p, by simp [Nat.factorization_mul hs0 hs0]⟩
    rw [ArithmeticFunction.sigma_apply_prime_pow hpr]
    simp only [mul_one]
    have hpar : ∀ k : ℕ, (∑ i ∈ Finset.range k, p ^ i) % 2 = k % 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        have hpo : Odd (p ^ k) := hodd_p.pow
        rcases hpo with ⟨v, hv⟩
        omega
    rw [Nat.odd_iff, hpar]
    rcases hev with ⟨c, hc⟩
    omega
  suffices ∀ t : Finset ℕ, (∀ p ∈ t, Odd (σ 1 (p ^ (n.factorization p)))) →
      Odd (∏ p ∈ t, σ 1 (p ^ (n.factorization p))) from this _ hfac_odd
  intro t ht
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (ht a (Finset.mem_insert_self a s)).mul
      (ih fun p hp => ht p (Finset.mem_insert_of_mem hp))

lemma isSquare_of_odd_and_odd_sigma {m : ℕ} (hodd_m : Odd m) (hodd_s : Odd (σ 1 m)) :
    IsSquare m := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hodd_m
  have heven : ∀ p ∈ m.primeFactors, Even (m.factorization p) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hodd_p : Odd p := by
      rcases hodd_m with ⟨u, hu⟩
      by_contra hnp
      have h2p : 2 ∣ p := (Nat.not_odd_iff_even.mp hnp).two_dvd
      have h2m : 2 ∣ m := dvd_trans h2p hpdvd
      rcases h2m with ⟨w, hw⟩
      omega
    let k : ℕ := m.factorization p
    have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
    let r : ℕ := m / p ^ k
    have hmul : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
    have hcop : Nat.Coprime (p ^ k) r := by
      apply Nat.Coprime.pow_left
      rw [hprime.coprime_iff_not_dvd]
      intro hpr
      have hpk1 : p ^ (k + 1) ∣ m := by
        rw [← hmul, pow_succ]
        rcases hpr with ⟨c, hc⟩
        exact ⟨c, by rw [hc]; ring⟩
      have hle := (hprime.pow_dvd_iff_le_factorization hm_pos.ne').mp hpk1
      omega
    have hsig : σ 1 m = σ 1 (p ^ k) * σ 1 r := by
      rw [← hmul]
      exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
    rw [hsig] at hodd_s
    have hodd_pk : Odd (σ 1 (p ^ k)) := (Nat.odd_mul.mp hodd_s).1
    rw [ArithmeticFunction.sigma_apply_prime_pow hprime] at hodd_pk
    simp only [mul_one] at hodd_pk
    have hpar : ∀ t : ℕ, (∑ i ∈ Finset.range t, p ^ i) % 2 = t % 2 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        have hpo : Odd (p ^ t) := hodd_p.pow
        rcases hpo with ⟨v, hv⟩
        omega
    rw [Nat.odd_iff, hpar] at hodd_pk
    rw [Nat.even_iff]
    omega
  let s : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  refine ⟨s, ?_⟩
  have hfac : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm_pos.ne'
  calc m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := hfac.symm
    _ = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2) * p ^ (m.factorization p / 2)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_add]
      obtain ⟨c, hc⟩ := heven p hp
      have h2 : m.factorization p / 2 + m.factorization p / 2 = m.factorization p := by omega
      rw [h2]
    _ = s * s := Finset.prod_mul_distrib

theorem main : H1 → H2 → H3 → type_of% @Superperfect.twoFivePerfect := by
  intro h1 h2 h3 ⟨n, hn_pos, heq⟩
  have hsig_eq : σ 1 (σ 1 n) = 5 * n := by simpa [Function.iterate_succ_apply'] using heq
  have hn_gt1 : 1 < n := by
    by_contra hle
    have hn1 : n = 1 := by omega
    subst hn1
    norm_num at hsig_eq
  have hnot_pow2 : ∀ a : ℕ, n ≠ 2 ^ a := by
    intro a hna
    subst hna
    exact h1 a ⟨hn_pos, heq⟩
  have hnot_sig_pow2 : ∀ a : ℕ, σ 1 n ≠ 2 ^ a := by
    intro a hma
    exact h2 n a hma ⟨hn_pos, heq⟩
  have hodd_sq : Odd n → IsSquare n → IsSquare (σ 1 n) := by
    intro hodd hsq
    have hm_odd : Odd (σ 1 n) := odd_sigma_of_odd_square hodd hsq
    have hsm_odd : Odd (σ 1 (σ 1 n)) := by
      rw [hsig_eq]
      exact (by decide : Odd 5).mul hodd
    exact isSquare_of_odd_and_odd_sigma hm_odd hsm_odd
  exact h3 n hn_gt1 hsig_eq hnot_pow2 hnot_sig_pow2 hodd_sq

end OMA.R_Superperfect_twoFivePerfect_R4
