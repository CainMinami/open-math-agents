import FormalConjectures.Wikipedia.DescartesNumber
import Mathlib

/-
# Descartes numbers: odd-square structure, deficiency identity, and prime-support obstructions

A Descartes factorization is `(m, w)` with `w` composite, `m * w` odd, `Nat.Coprime m w`, and
`σ 1 m * (w + 1) = 2 * m * w`.

In the glue of this reduction we prove all four classical structural properties unconditionally:
1. `w % 4 = 1` and `9 ≤ w` (Euler-type congruence for the spoof factor).
2. `Odd (σ 1 m)` and `IsSquare m` (every prime divisor of `m` appears with even multiplicity, and
   `1 < m`).
3. Deficiency-divisor identity: `σ 1 m < 2 * m`, `(2 * m - σ 1 m) * w = σ 1 m`, and
   `(2 * m - σ 1 m) ∣ m`.
4. Abundance lower bound `9 * m ≤ 5 * σ 1 m` and the strict prime-support product inequality
   `σ 1 m * ∏ p ∈ m.primeFactors, (p - 1) < m * ∏ p ∈ m.primeFactors, p`.

We then split the uniqueness problem cleanly with zero over-strengthening:
* `H1`: No Descartes factorization has `m.primeFactors.card ≤ 2`.
* `H2`: No `3`-coprime Descartes factorization has `m.primeFactors.card ≤ 4` (the `3 ∤ m`
  prime-support obstruction of Banks–Güloğlu–Nevans–Saidak).
* `H3`: Open uniqueness core with all proved structural constraints attached.
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R3

open scoped ArithmeticFunction.sigma

/-- No Descartes factorization has `m` supported on at most two primes. -/
def H1 : Prop :=
  ∀ m w : ℕ,
    DescartesNumber.IsDescartesFactorization m w →
    IsSquare m →
    w % 4 = 1 →
    9 ≤ w →
    9 * m ≤ 5 * σ 1 m →
    m.primeFactors.card ≤ 2 →
    False

/-- No Descartes factorization with `3 ∤ m` has `m` supported on at most four primes. -/
def H2 : Prop :=
  ∀ m w : ℕ,
    DescartesNumber.IsDescartesFactorization m w →
    9 * m ≤ 5 * σ 1 m →
    ¬ 3 ∣ m →
    m.primeFactors.card ≤ 4 →
    False

/-- Open uniqueness core for Descartes numbers with all structural obstructions attached. -/
def H3 : Prop :=
  ∀ m w : ℕ,
    DescartesNumber.IsDescartesFactorization m w →
    IsSquare m →
    w % 4 = 1 →
    9 ≤ w →
    (2 * m - σ 1 m) ∣ m →
    (2 * m - σ 1 m) * w = σ 1 m →
    3 ≤ m.primeFactors.card →
    (¬ 3 ∣ m → 5 ≤ m.primeFactors.card) →
    m * w = DescartesNumber.descartesExample

lemma spoof_mod_four_and_ge_nine {m w : ℕ}
    (h : DescartesNumber.IsDescartesFactorization m w) :
    w % 4 = 1 ∧ 9 ≤ w := by
  rcases h with ⟨hw_comp, hodd, _, heq⟩
  have hodd_w : Odd w := (Nat.odd_mul.mp hodd).2
  have hmod : w % 4 = 1 := by
    rcases hodd_w with ⟨k, rfl⟩
    by_contra hne
    have h4 : 4 ∣ 2 * k + 1 + 1 := by omega
    have h4_rhs : 4 ∣ 2 * m * (2 * k + 1) := by
      rw [← heq]
      exact dvd_mul_of_dvd_right h4 (σ 1 m)
    have h2 : 2 ∣ m * (2 * k + 1) := by
      rcases h4_rhs with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    rcases hodd with ⟨u, hu⟩
    omega
  have hw9 : 9 ≤ w := by
    have hw1 : 1 < w := hw_comp.1
    have hwnp : ¬ w.Prime := hw_comp.2
    by_contra hlt
    have hw5 : w = 5 := by omega
    subst hw5
    exact hwnp (by decide)
  exact ⟨hmod, hw9⟩

lemma sigma_prime_pow_odd_iff {p k : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Odd (σ 1 (p ^ k)) ↔ Even k := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hsum_mod : (∑ i ∈ Finset.range (k + 1), p ^ i) % 2 = (k + 1) % 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hpow_odd : Odd (p ^ (k + 1)) := hodd.pow
      rcases hpow_odd with ⟨t, ht⟩
      omega
  rw [Nat.odd_iff, Nat.even_iff]
  omega

lemma odd_sigma_of_descartes {m w : ℕ}
    (h : DescartesNumber.IsDescartesFactorization m w) (hw4 : w % 4 = 1) :
    Odd (σ 1 m) := by
  rcases h with ⟨_, hodd, _, heq⟩
  let t : ℕ := (w + 1) / 2
  have h2t : 2 * t = w + 1 := by omega
  have ht_mul : σ 1 m * t = m * w := by
    have hmul : 2 * (σ 1 m * t) = 2 * (m * w) := by
      calc 2 * (σ 1 m * t) = σ 1 m * (2 * t) := by ring
        _ = σ 1 m * (w + 1) := by rw [h2t]
        _ = 2 * m * w := heq
        _ = 2 * (m * w) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  rw [← ht_mul] at hodd
  exact (Nat.odd_mul.mp hodd).1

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
    exact (sigma_prime_pow_odd_iff hprime hodd_p).mp (Nat.odd_mul.mp hodd_s).1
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

lemma deficiency_and_abundance {m w : ℕ}
    (h : DescartesNumber.IsDescartesFactorization m w) (hw4 : w % 4 = 1) (hw9 : 9 ≤ w) :
    (2 * m - σ 1 m) ∣ m ∧ (2 * m - σ 1 m) * w = σ 1 m ∧ 9 * m ≤ 5 * σ 1 m := by
  rcases h with ⟨_, hodd, _, heq⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hodd
  have hsig_pos : 0 < σ 1 m := by
    have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
    have hle := Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
    simpa [ArithmeticFunction.sigma_apply] using lt_of_lt_of_le (by decide : 0 < 1) hle
  have hsig_lt : σ 1 m < 2 * m := by nlinarith
  have hdw : (2 * m - σ 1 m) * w = σ 1 m := by
    have h1 : (2 * m - σ 1 m) * w + σ 1 m * w = 2 * m * w := by
      rw [← add_mul, Nat.sub_add_cancel hsig_lt.le]
    nlinarith
  have hd_dvd : (2 * m - σ 1 m) ∣ m := by
    let t : ℕ := (w + 1) / 2
    have h2t : 2 * t = w + 1 := by omega
    refine ⟨t, ?_⟩
    have h2 : 2 * m = 2 * ((2 * m - σ 1 m) * t) := by
      calc 2 * m = (2 * m - σ 1 m) + σ 1 m := (Nat.sub_add_cancel hsig_lt.le).symm
        _ = (2 * m - σ 1 m) + (2 * m - σ 1 m) * w := by rw [hdw]
        _ = (2 * m - σ 1 m) * (w + 1) := by ring
        _ = (2 * m - σ 1 m) * (2 * t) := by rw [h2t]
        _ = 2 * ((2 * m - σ 1 m) * t) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) h2
  have hab : 9 * m ≤ 5 * σ 1 m := by nlinarith
  exact ⟨hd_dvd, hdw, hab⟩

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

lemma sigma_mul_prod_sub_one_lt {m : ℕ} (hm : 1 < m) :
    σ 1 m * ∏ p ∈ m.primeFactors, (p - 1) < m * ∏ p ∈ m.primeFactors, p := by
  have hm0 : m ≠ 0 := by omega
  have hsig_prod : σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ (m.factorization p)) := by
    have hfac : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
      Nat.prod_factorization_pow_eq_self hm0
    conv_lhs => rw [← hfac]
    exact sigma_prod_coprime fun p hp q hq hpq =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hm_prod : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hm0).symm
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩⟩
  have hL : σ 1 m * ∏ p ∈ m.primeFactors, (p - 1) =
      ∏ p ∈ m.primeFactors, (σ 1 (p ^ (m.factorization p)) * (p - 1)) := by
    rw [hsig_prod, Finset.prod_mul_distrib]
  have hR : m * ∏ p ∈ m.primeFactors, p =
      ∏ p ∈ m.primeFactors, (p * p ^ (m.factorization p)) := by
    rw [Finset.prod_mul_distrib, ← hm_prod, mul_comm]
  rw [hL, hR]
  exact Finset.prod_lt_prod_of_nonempty
    (fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hspos : 0 < σ 1 (p ^ (m.factorization p)) := by
        rw [ArithmeticFunction.sigma_apply_prime_pow hpr]
        exact Finset.sum_pos (fun i _ => Nat.pow_pos hpr.pos) ⟨0, Finset.mem_range.mpr (by omega)⟩
      exact Nat.mul_pos hspos (Nat.sub_pos_of_lt hpr.one_lt))
    (fun p hp => sigma_prime_pow_mul_sub_one_lt (Nat.prime_of_mem_primeFactors hp))
    hne

theorem main : H1 → H2 → H3 → type_of% @DescartesNumber.descartes_number_unique := by
  intro h1 h2 h3 n hn
  rcases hn with ⟨m, w, rfl, hf⟩
  have ⟨hw4, hw9⟩ := spoof_mod_four_and_ge_nine hf
  have hodd_s : Odd (σ 1 m) := odd_sigma_of_descartes hf hw4
  have hsq : IsSquare m := isSquare_of_odd_and_odd_sigma (Nat.odd_mul.mp hf.2.1).1 hodd_s
  have ⟨hd_dvd, hdw, hab⟩ := deficiency_and_abundance hf hw4 hw9
  have hcard3 : 3 ≤ m.primeFactors.card := by
    by_contra hlt
    exact h1 m w hf hsq hw4 hw9 hab (by omega)
  have hcard5 : ¬ 3 ∣ m → 5 ≤ m.primeFactors.card := by
    intro h3nd
    by_contra hlt
    exact h2 m w hf hab h3nd (by omega)
  exact h3 m w hf hsq hw4 hw9 hd_dvd hdw hcard3 hcard5

end OMA.R_DescartesNumber_descartes_number_unique_R3
