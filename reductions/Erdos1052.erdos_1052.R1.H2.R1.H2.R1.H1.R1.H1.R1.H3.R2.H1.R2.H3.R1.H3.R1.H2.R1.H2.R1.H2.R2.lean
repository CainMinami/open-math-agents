import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/1052
-- Uses the unitary divisor product proved by @adammcarter in R1.

/-
Write a = v₂(n). The five possible witnesses force 3 or 5 to divide a.
In the first case 12289 divides 2^a+1, in the second the original
witness must be 40961 if 3 does not divide a. Thus the variable witness
can be removed from the remaining statements.

For p dividing n, p^e+1 divides 2n where e is its exact exponent.
An excluded odd prime dividing p^d+1 rules out e/d odd. Six such
exclusions for p = 45592577 force 64 to divide its exponent. The same
argument forces 8 to divide the exponent of 12289 in the first case.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

theorem order_test {p q a k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hq2 : 2 < q) (e : p-1 = q*k)
    (test : 2^k % p ≠ 1 % p) (h : p ∣ 2^a+1) : q ∣ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have neg : (2 : ZMod p)^a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr h
  have hd : orderOf (2 : ZMod p) ∣ a*2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, neg]
    norm_num
  have h2 : (2 : ZMod p) ≠ 0 := by
    have ne : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp2
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ne
  have full := ZMod.orderOf_dvd_card_sub_one h2
  rw [e] at full
  have need : q ∣ orderOf (2 : ZMod p) := by
    by_contra hn
    have hc := (hq.coprime_iff_not_dvd.mpr hn).symm
    have small := hc.dvd_of_dvd_mul_left full
    have one := orderOf_dvd_iff_pow_eq_one.mp small
    apply test
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa using one
  exact (hq.dvd_mul.mp (need.trans hd)).resolve_right
    (Nat.not_dvd_of_pos_of_lt (by decide) hq2)

theorem split_order {r a : ℕ} (hd : r ∣ 2^a+1)
    (cases : r = 12289 ∨ r = 40961 ∨ r = 86017 ∨ r = 147457 ∨ r = 184321) :
    3 ∣ a ∨ (r = 40961 ∧ 5 ∣ a) := by
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · left
    exact order_test (k := 4096) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hd
  · refine Or.inr ⟨rfl, ?_⟩
    exact order_test (k := 8192) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hd
  · left
    exact order_test (k := 28672) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hd
  · left
    exact order_test (k := 49152) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hd
  · left
    exact order_test (k := 61440) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) hd

theorem promote {p q d e : ℕ} (he : d ∣ e)
    (hd : q ∣ p^d+1) (bad : ¬ q ∣ p^e+1) : 2*d ∣ e := by
  obtain ⟨s,rfl⟩ := he
  rcases Nat.even_or_odd s with even|odd
  · rw [mul_comm 2]
    exact Nat.mul_dvd_mul_left d (even_iff_two_dvd.mp even)
  · have h := Odd.nat_add_dvd_pow_add_pow (p^d) 1 odd
    rw [one_pow, ← pow_mul] at h
    exact (bad (hd.trans h)).elim

theorem power_sum {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : p ^ n.factorization p + 1 ∣ 2*n := by
  obtain ⟨pos,eq⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← eq, sum_udiv_eq_prod pos.ne', add_comm]
  exact Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩)

theorem excludes {n : ℕ} (small : (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
    {q : ℕ} (hq : q.Prime) (bound : q < 1899)
    (away : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧
      q ≠ 223 ∧ q ≠ 991 ∧ q ≠ 1783) : ¬ q ∣ 2*n := by
  intro h
  have hn := (hq.dvd_mul.mp h).resolve_left
    (fun e => away.1 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e))
  have := small q hq hn bound
  omega

theorem sieve_45592577 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
    (hd : 45592577 ∣ n) :
    64 ∣ n.factorization 45592577 ∧ n.factorization 45592577 % 256 ≠ 128 := by
  have hs := power_sum hn (by norm_num : Nat.Prime 45592577) hd
  have h1 : 1 ∣ n.factorization 45592577 := one_dvd _
  have h2 : 2 ∣ n.factorization 45592577 := promote (p := 45592577) h1
    (by decide +kernel : 23 ∣ 45592577^1+1)
    (fun h => excludes (q := 23) small (by norm_num) (by decide) (by decide) (h.trans hs))
  have h4 : 4 ∣ n.factorization 45592577 := promote (p := 45592577) h2
    (by decide +kernel : 113 ∣ 45592577^2+1)
    (fun h => excludes (q := 113) small (by norm_num) (by decide) (by decide) (h.trans hs))
  have h8 : 8 ∣ n.factorization 45592577 := promote (p := 45592577) h4
    (by decide +kernel : 41 ∣ 45592577^4+1)
    (fun h => excludes (q := 41) small (by norm_num) (by decide) (by decide) (h.trans hs))
  have h16 : 16 ∣ n.factorization 45592577 := promote (p := 45592577) h8
    (by decide +kernel : 17 ∣ 45592577^8+1)
    (fun h => excludes (q := 17) small (by norm_num) (by decide) (by decide) (h.trans hs))
  have h32 : 32 ∣ n.factorization 45592577 := promote (p := 45592577) h16
    (by decide +kernel : 97 ∣ 45592577^16+1)
    (fun h => excludes (q := 97) small (by norm_num) (by decide) (by decide) (h.trans hs))
  have h64 : 64 ∣ n.factorization 45592577 := promote (p := 45592577) h32
    (by decide +kernel : 577 ∣ 45592577^32+1)
    (fun h => excludes (q := 577) small (by norm_num) (by decide) (by decide) (h.trans hs))
  refine ⟨h64, fun eq => ?_⟩
  have h128 : 128 ∣ n.factorization 45592577 := by omega
  have h256 := promote (p := 45592577) h128 (by decide +kernel : 257 ∣ 45592577^128+1)
    (fun h => excludes (q := 257) small (by norm_num) (by decide) (by decide) (h.trans hs))
  omega

theorem sieve_12289 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783))
    (hd : 12289 ∣ n) :
    8 ∣ n.factorization 12289 := by
  have hs := power_sum hn (by norm_num : Nat.Prime 12289) hd
  have h1 : 1 ∣ n.factorization 12289 := one_dvd _
  have h2 : 2 ∣ n.factorization 12289 := promote (p := 12289) h1
    (by decide +kernel : 1229 ∣ 12289^1+1)
    (fun h => excludes (q := 1229) small (by norm_num) (by decide) (by decide) (h.trans hs))
  have h4 : 4 ∣ n.factorization 12289 := promote (p := 12289) h2
    (by decide +kernel : 181 ∣ 12289^2+1)
    (fun h => excludes (q := 181) small (by norm_num) (by decide) (by decide) (h.trans hs))
  have h8 : 8 ∣ n.factorization 12289 := promote (p := 12289) h4
    (by decide +kernel : 17 ∣ 12289^4+1)
    (fun h => excludes (q := 17) small (by norm_num) (by decide) (by decide) (h.trans hs))
  exact h8

theorem layer_div {a : ℕ} (hm : a%2048 = 1024) :
    (3 ∣ a → 3072 ∣ a) ∧ (5 ∣ a → 5120 ∣ a) := by
  have hd : 1024 ∣ a := by omega
  exact ⟨fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 1024) h hd,
    fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 1024) h hd⟩

theorem force_three {a : ℕ} (hm : a%2048 = 1024) (m : 3072 ∣ a) :
    12289 ∣ 2^a + 1 := by
  obtain ⟨s,rfl⟩ := m
  have odd : Odd s := by
    rcases Nat.even_or_odd s with ⟨t,rfl⟩ | odd
    · have h : 2048 ∣ 3072*(t+t) := ⟨3*t, by ring⟩
      rw [Nat.mod_eq_zero_of_dvd h] at hm
      contradiction
    · exact odd
  have h := Odd.nat_add_dvd_pow_add_pow (2^3072) 1 odd
  rw [one_pow, ← pow_mul] at h
  exact dvd_trans (by decide +kernel : 12289 ∣ 2^3072+1) h

theorem two_le {a : ℕ} (h : 8 ∣ a) (pos : 1 ≤ a) : 2 ≤ a := by omega

/-- The layer with 3 dividing the odd multiplier. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 2048 = 1024 →
    45592577 ^ 2 ∣ n → 64 ∣ n.factorization 45592577 →
    n.factorization 45592577 % 256 ≠ 128 →
    3072 ∣ padicValNat 2 n → 12289 ∈ S →
    12289 ∣ 2 ^ padicValNat 2 n + 1 → 8 ∣ n.factorization 12289 →
    padicValNat 2 n ≤ A

/-- The remaining layer has 5 dividing the odd multiplier. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 2048 = 1024 →
    45592577 ^ 2 ∣ n → 64 ∣ n.factorization 45592577 →
    n.factorization 45592577 % 256 ≠ 128 →
    ¬ 3 ∣ padicValNat 2 n → 5120 ∣ padicValNat 2 n → 40961 ∈ S →
    40961 ∣ 2 ^ padicValNat 2 n + 1 → Even (n.factorization 40961) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩ r _ _
  refine ⟨max A B, ?_⟩
  intro n hn ns S set big prod m4 d3 d5 d7 d19 ext m16 nm d31 small
    d223 d991 d1783 lo mass size mem div _ _ lower _ _ _ _ _ _ layer candidates _ sq
  obtain ⟨h64,h256⟩ := sieve_45592577 hn small
    (dvd_trans (dvd_pow_self (45592577 : ℕ) (by decide : 2 ≠ 0)) sq)
  by_cases three : 3 ∣ padicValNat 2 n
  · have m : 3072 ∣ padicValNat 2 n := (layer_div layer).1 three
    have mul := force_three layer m
    have two : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) lo)
    have h := power_sum hn Nat.prime_two two
    rw [Nat.factorization_def n Nat.prime_two] at h
    have hp : Nat.Prime 12289 := by norm_num
    have hd := (hp.dvd_mul.mp (mul.trans h)).resolve_left (by decide)
    have e := sieve_12289 hn small hd
    have member : 12289 ∈ S := by
      apply (set _).mpr
      refine ⟨hp, by decide, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr ?_⟩
      have := (hp.pow_dvd_iff_le_factorization hn.2.ne' (k := 1)).mp (by simpa using hd)
      exact two_le e this
    exact (ha n hn ns S set big prod m4 d3 d5 d7 d19 ext m16 nm d31 small
      d223 d991 d1783 lo mass size lower layer sq h64 h256 m member mul e).trans (le_max_left _ _)
  · obtain ⟨rfl,five⟩ := (split_order div candidates).resolve_left three
    have m : 5120 ∣ padicValNat 2 n := (layer_div layer).2 five
    have even := (ext S (Finset.Subset.refl S)
      (fun z hz => ⟨((set z).mp hz).1, big z hz⟩) prod).2 40961 mem (by decide)
    exact (hb n hn ns S set big prod m4 d3 d5 d7 d19 ext m16 nm d31 small
      d223 d991 d1783 lo mass size lower layer sq h64 h256 three m mem div even).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R2
