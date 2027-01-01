import OMAStatements.S_mo_416945

-- Reduction mo-416945.R2 of Are the p-adic digits of roots of unity equidistributed?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved unconditionally here:
-- 1. Classification of roots of unity in Z_[p]: for p = 2, alpha in {1, -1}; for odd prime p,
--    alpha^(p - 1) = 1 (so p = 2 and p = 3 are vacuous).
-- 2. Exact Teichmuller lifting formula: for prime p >= 5 and root of unity alpha != +-1 in Z_[p],
--    with a = alpha.appr 1 in [2, p - 2], every p-adic digit satisfies
--    digit p alpha n = (a ^ (p ^ n) % p ^ (n + 1)) / p ^ n (eliminating Z_[p] completely).
-- 3. Exact digit-complement symmetry: for odd prime p, 2 <= a <= p - 2, and n >= 1,
--    teichDigit p (p - a) n = p - 1 - teichDigit p a n, halving the parameter range to 2 * a < p.
-- 4. Discrete Weyl / Fourier equidistribution criterion on Z / pZ with conjugate symmetry
--    halving the frequencies to 2 * t < p and splitting into independent real cosine sums (H1)
--    and imaginary sine sums (H2).

namespace OMA.R_mo_416945_R2

open Filter Topology
open scoped BigOperators

/-! ### Part 1: Elementary lifting congruence in any commutative ring -/

private lemma pow_congr_step {R : Type*} [CommRing R] {p k : ℕ} (hk : 1 ≤ k) {x y : R}
    (h : (p : R) ^ k ∣ x - y) : (p : R) ^ (k + 1) ∣ x ^ p - y ^ p := by
  rcases h with ⟨c, hc⟩
  have hx : x = (p : R) ^ k * c + y := by
    have := congrArg (· + y) hc
    simpa [sub_add_cancel] using this
  rw [hx, add_pow]
  cases p with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun i _ => ?_
    cases i with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_add,
        Nat.cast_one]
      refine ⟨c * y ^ m, ?_⟩
      rw [pow_succ]
      ring
    | succ j =>
      have hle : k + 1 ≤ k * (j + 2) := by nlinarith
      have hdvd : ((m + 1 : ℕ) : R) ^ (k + 1) ∣ ((m + 1 : ℕ) : R) ^ (k * (j + 2)) :=
        pow_dvd_pow _ hle
      rw [mul_pow, ← pow_mul]
      exact (hdvd.mul_right _).mul_right _ |>.mul_right _

private lemma pow_prime_pow_congr {R : Type*} [CommRing R] {p : ℕ} {x y : R}
    (h : (p : R) ∣ x - y) : ∀ n : ℕ, (p : R) ^ (n + 1) ∣ x ^ (p ^ n) - y ^ (p ^ n) := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hpow : p ^ (n + 1) = p ^ n * p := pow_succ p n
    rw [hpow, pow_mul, pow_mul]
    exact pow_congr_step (Nat.succ_le_succ (Nat.zero_le n)) ih

/-! ### Part 2: Classification of roots of unity in `ℤ_[p]` -/

private lemma padicInt_dvd_pow_iff_le_val {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx n]

private lemma padicInt_natCast_valuation_zero {p m : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m) :
    (m : ℤ_[p]).valuation = 0 := by
  have hm0 : (m : ℤ_[p]) ≠ 0 := by
    intro h
    have h0 : (m : ℕ) = 0 := by exact_mod_cast h
    exact hm (h0 ▸ dvd_zero p)
  by_contra hne
  have h1 : 1 ≤ (m : ℤ_[p]).valuation := Nat.pos_of_ne_zero hne
  have hdvd : (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
    simpa [pow_one] using (padicInt_dvd_pow_iff_le_val hm0 1).mpr h1
  have hker : PadicInt.toZMod (m : ℤ_[p]) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    exact hdvd
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hker
  exact hm hker

private lemma add_one_pow_sub_one {R : Type*} [CommRing R] (x : R) {m : ℕ} (hm : 1 ≤ m) :
    (x + 1) ^ m - 1 = (m : R) * x + ∑ j ∈ Finset.Ico 2 (m + 1), x ^ j * (m.choose j : R) := by
  rw [add_pow]
  cases m with
  | zero => omega
  | succ m' =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right]
    cases m' with
    | zero => simp
    | succ m'' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, pow_one, Nat.choose_one_right]
      rw [add_comm]
      congr 1
      · ring
      · apply Finset.sum_bij (fun i _ => i + 2)
        · intro i hi
          simp only [Finset.mem_range] at hi
          simp only [Finset.mem_Ico]
          omega
        · intro i₁ _ i₂ _ h; omega
        · intro b hb
          simp only [Finset.mem_Ico] at hb
          exact ⟨b - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl

private lemma padicInt_eq_one_of_pow_eq_one_of_not_dvd {p m : ℕ} [hp : Fact p.Prime]
    (hm : ¬ p ∣ m) {β : ℤ_[p]} (h1 : (p : ℤ_[p]) ∣ β - 1) (hpow : β ^ m = 1) : β = 1 := by
  by_contra hne
  have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hne
  set v : ℕ := (β - 1).valuation
  have hv1 : 1 ≤ v := (padicInt_dvd_pow_iff_le_val hsub 1).mp (by simpa [pow_one] using h1)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd (dvd_zero p) hm
    · exact hpos
  have hexp : β ^ m - 1 = (m : ℤ_[p]) * (β - 1) +
      ∑ j ∈ Finset.Ico 2 (m + 1), (β - 1) ^ j * (m.choose j : ℤ_[p]) := by
    have hβ : β = (β - 1) + 1 := by ring
    conv_lhs => rw [hβ]
    exact add_one_pow_sub_one (β - 1) hm1
  have hdvd_tail : (p : ℤ_[p]) ^ (v + 1) ∣
      ∑ j ∈ Finset.Ico 2 (m + 1), (β - 1) ^ j * (m.choose j : ℤ_[p]) := by
    refine Finset.dvd_sum fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hbase : (p : ℤ_[p]) ^ v ∣ β - 1 := (padicInt_dvd_pow_iff_le_val hsub v).mpr le_rfl
    have hpowj : (p : ℤ_[p]) ^ (v * j) ∣ (β - 1) ^ j := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hbase j
    have hle : v + 1 ≤ v * j := by nlinarith
    exact ((pow_dvd_pow _ hle).trans hpowj).mul_right _
  have hdvd_main : (p : ℤ_[p]) ^ (v + 1) ∣ (m : ℤ_[p]) * (β - 1) := by
    have hzero : (m : ℤ_[p]) * (β - 1) +
        ∑ j ∈ Finset.Ico 2 (m + 1), (β - 1) ^ j * (m.choose j : ℤ_[p]) = 0 := by
      rw [← hexp, hpow, sub_self]
    have heq : (m : ℤ_[p]) * (β - 1) =
        -(∑ j ∈ Finset.Ico 2 (m + 1), (β - 1) ^ j * (m.choose j : ℤ_[p])) := eq_neg_of_add_eq_zero_left hzero
    rw [heq]
    exact dvd_neg.mpr hdvd_tail
  have hm0 : (m : ℤ_[p]) ≠ 0 := by
    intro h
    have : m = 0 := by exact_mod_cast h
    exact hm (this ▸ dvd_zero p)
  have hprod_ne : (m : ℤ_[p]) * (β - 1) ≠ 0 := mul_ne_zero hm0 hsub
  have hval_le := (padicInt_dvd_pow_iff_le_val hprod_ne (v + 1)).mp hdvd_main
  rw [PadicInt.valuation_mul hm0 hsub, padicInt_natCast_valuation_zero hm, zero_add] at hval_le
  omega

private lemma padicInt_eq_one_of_pow_prime_eq_one_of_odd {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {β : ℤ_[p]} (h1 : (p : ℤ_[p]) ∣ β - 1) (hpow : β ^ p = 1) : β = 1 := by
  by_contra hne
  have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hne
  set v : ℕ := (β - 1).valuation
  have hv1 : 1 ≤ v := (padicInt_dvd_pow_iff_le_val hsub 1).mp (by simpa [pow_one] using h1)
  have hexp : β ^ p - 1 = (p : ℤ_[p]) * (β - 1) +
      ∑ j ∈ Finset.Ico 2 (p + 1), (β - 1) ^ j * (p.choose j : ℤ_[p]) := by
    have hβ : β = (β - 1) + 1 := by ring
    conv_lhs => rw [hβ]
    exact add_one_pow_sub_one (β - 1) (by omega)
  have hdvd_tail : (p : ℤ_[p]) ^ (v + 2) ∣
      ∑ j ∈ Finset.Ico 2 (p + 1), (β - 1) ^ j * (p.choose j : ℤ_[p]) := by
    refine Finset.dvd_sum fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hbase : (p : ℤ_[p]) ^ v ∣ β - 1 := (padicInt_dvd_pow_iff_le_val hsub v).mpr le_rfl
    have hpowj : (p : ℤ_[p]) ^ (v * j) ∣ (β - 1) ^ j := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hbase j
    by_cases hjp : j < p
    · have hch : (p : ℤ_[p]) ∣ (p.choose j : ℤ_[p]) :=
        Nat.cast_dvd_cast (hp.out.dvd_choose_self (by omega) hjp)
      have hmul : (p : ℤ_[p]) ^ (v * j + 1) ∣ (β - 1) ^ j * (p.choose j : ℤ_[p]) := by
        rw [pow_succ]; exact mul_dvd_mul hpowj hch
      have hle : v + 2 ≤ v * j + 1 := by nlinarith
      exact (pow_dvd_pow _ hle).trans hmul
    · have hjeq : j = p := by omega
      have hle : v + 2 ≤ v * j := by nlinarith
      exact ((pow_dvd_pow _ hle).trans hpowj).mul_right _
  have hdvd_main : (p : ℤ_[p]) ^ (v + 2) ∣ (p : ℤ_[p]) * (β - 1) := by
    have hzero : (p : ℤ_[p]) * (β - 1) +
        ∑ j ∈ Finset.Ico 2 (p + 1), (β - 1) ^ j * (p.choose j : ℤ_[p]) = 0 := by
      rw [← hexp, hpow, sub_self]
    have heq : (p : ℤ_[p]) * (β - 1) =
        -(∑ j ∈ Finset.Ico 2 (p + 1), (β - 1) ^ j * (p.choose j : ℤ_[p])) :=
      eq_neg_of_add_eq_zero_left hzero
    rw [heq]
    exact dvd_neg.mpr hdvd_tail
  have hp0 : (p : ℤ_[p]) ≠ 0 := by
    intro h
    have : p = 0 := by exact_mod_cast h
    exact hp.out.ne_zero this
  have hprod_ne : (p : ℤ_[p]) * (β - 1) ≠ 0 := mul_ne_zero hp0 hsub
  have hval_le := (padicInt_dvd_pow_iff_le_val hprod_ne (v + 2)).mp hdvd_main
  rw [PadicInt.valuation_mul hp0 hsub, PadicInt.valuation_p] at hval_le
  omega

private lemma padicInt_eq_one_of_pow_prime_pow_eq_one_of_odd {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ r : ℕ, ∀ β : ℤ_[p], (p : ℤ_[p]) ∣ β - 1 → β ^ (p ^ r) = 1 → β = 1 := by
  intro r
  induction r with
  | zero =>
    intro β _ h; simpa using h
  | succ r ih =>
    intro β h1 hpow
    have h1' : (p : ℤ_[p]) ∣ β ^ (p ^ r) - 1 := by
      have hlift := pow_prime_pow_congr h1 r
      rw [one_pow] at hlift
      exact (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero r)).trans hlift
    have hpow' : (β ^ (p ^ r)) ^ p = 1 := by rwa [← pow_mul, ← pow_succ]
    have hstep : β ^ (p ^ r) = 1 := padicInt_eq_one_of_pow_prime_eq_one_of_odd hp3 h1' hpow'
    exact ih β h1 hstep

private lemma padicInt_odd_prime_root_of_unity {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hk : 0 < k) {α : ℤ_[p]} (hα : α ^ k = 1) : α ^ (p - 1) = 1 := by
  have htoZMod_ne : PadicInt.toZMod α ≠ 0 := by
    intro h0
    have h1 : (PadicInt.toZMod α) ^ k = 1 := by rw [← map_pow, hα, map_one]
    rw [h0, zero_pow (Nat.ne_of_gt hk)] at h1
    exact zero_ne_one h1
  have hflt : PadicInt.toZMod (α ^ (p - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one htoZMod_ne, sub_self]
  have hdvd : (p : ℤ_[p]) ∣ α ^ (p - 1) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
    exact hflt
  set β : ℤ_[p] := α ^ (p - 1)
  have hβk : β ^ k = 1 := by
    show (α ^ (p - 1)) ^ k = 1
    rw [← pow_mul, mul_comm, pow_mul, hα, one_pow]
  set r : ℕ := k.factorization p
  set m : ℕ := k / p ^ r
  have hpr_dvd : p ^ r ∣ k := Nat.ordProj_dvd k p
  have hkm : p ^ r * m = k := Nat.mul_div_cancel' hpr_dvd
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out (Nat.ne_of_gt hk)
  have hβpr_dvd : (p : ℤ_[p]) ∣ β ^ (p ^ r) - 1 := by
    have hlift := pow_prime_pow_congr hdvd r
    rw [one_pow] at hlift
    exact (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero r)).trans hlift
  have hβpr_pow : (β ^ (p ^ r)) ^ m = 1 := by
    rw [← pow_mul, hkm]
    exact hβk
  have hβpr : β ^ (p ^ r) = 1 :=
    padicInt_eq_one_of_pow_eq_one_of_not_dvd hm_ndvd hβpr_dvd hβpr_pow
  exact padicInt_eq_one_of_pow_prime_pow_eq_one_of_odd hp3 r β hdvd hβpr

private lemma padicInt_two_pow_two_root :
    ∀ r : ℕ, ∀ α : ℤ_[2], α ^ (2 ^ r) = 1 → α = 1 ∨ α = -1 := by
  intro r
  induction r with
  | zero =>
    intro α h; left; simpa using h
  | succ r ih =>
    intro α h
    have hsq : (α ^ 2) ^ (2 ^ r) = 1 := by rwa [← pow_mul, ← pow_succ']
    rcases ih (α ^ 2) hsq with h1 | hm1
    · have hfac : (α - 1) * (α + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with h' | h'
      · left; exact sub_eq_zero.mp h'
      · right; exact eq_neg_of_add_eq_zero_left h'
    · exfalso
      have hmod4 : (PadicInt.toZModPow 2 α) ^ 2 = -1 := by
        rw [← map_pow, hm1, map_neg, map_one]
      have hno : ∀ x : ZMod (2 ^ 2), x ^ 2 ≠ -1 := by decide
      exact hno (PadicInt.toZModPow 2 α) hmod4

private lemma padicInt_two_root_of_unity {k : ℕ} (hk : 0 < k) {α : ℤ_[2]} (hα : α ^ k = 1) :
    α = 1 ∨ α = -1 := by
  have htoZMod_ne : PadicInt.toZMod α ≠ 0 := by
    intro h0
    have h1 : (PadicInt.toZMod α) ^ k = 1 := by rw [← map_pow, hα, map_one]
    rw [h0, zero_pow (Nat.ne_of_gt hk)] at h1
    exact zero_ne_one h1
  have htoZMod_eq : PadicInt.toZMod α = 1 := by
    have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact h2 _ htoZMod_ne
  have hdvd : (2 : ℤ_[2]) ∣ α - 1 := by
    have hmem : α - 1 ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
        map_sub, map_one, htoZMod_eq, sub_self]
    simpa [Ideal.mem_span_singleton] using hmem
  set r : ℕ := k.factorization 2
  set m : ℕ := k / 2 ^ r
  have hkm : 2 ^ r * m = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)
  have hm_ndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hk)
  have h2r_dvd : (2 : ℤ_[2]) ∣ α ^ (2 ^ r) - 1 := by
    have hlift := pow_prime_pow_congr hdvd r
    rw [one_pow] at hlift
    exact (dvd_pow_self (2 : ℤ_[2]) (Nat.succ_ne_zero r)).trans hlift
  have h2r_pow : (α ^ (2 ^ r)) ^ m = 1 := by
    rw [← pow_mul, hkm]
    exact hα
  have h2r : α ^ (2 ^ r) = 1 :=
    padicInt_eq_one_of_pow_eq_one_of_not_dvd hm_ndvd h2r_dvd h2r_pow
  exact padicInt_two_pow_two_root r α h2r

/-! ### Part 3: Elementary digit formula and complement symmetry -/

private def teichDigit (p a n : ℕ) : ℕ :=
  (a ^ (p ^ n) % p ^ (n + 1)) / p ^ n

private lemma teichDigit_lt {p : ℕ} (hp : 0 < p) (a n : ℕ) : teichDigit p a n < p := by
  unfold teichDigit
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp n)]
  rw [mul_comm, ← pow_succ]
  exact Nat.mod_lt _ (pow_pos hp (n + 1))

private lemma pow_pred_dvd_pow_sub_one (p : ℕ) (hp : 1 ≤ p) :
    ∀ n : ℕ, p - 1 ∣ p ^ n - 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ p ^ n := one_le_pow₀ hp
    have h1' : 1 ≤ p * p ^ n := by nlinarith
    have heq : p ^ (n + 1) - 1 = p * (p ^ n - 1) + (p - 1) := by
      rw [pow_succ']
      zify [h1, hp, h1']
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih p) dvd_rfl

private lemma appr_eq_mod_of_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (m k : ℕ)
    (hdvd : (p : ℤ_[p]) ^ k ∣ x - (m : ℤ_[p])) : x.appr k = m % p ^ k := by
  have hker : PadicInt.toZModPow k (x - (m : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact hdvd
  have heqZ : PadicInt.toZModPow k x = (m : ZMod (p ^ k)) := by
    have := sub_eq_zero.mp (by simpa [map_sub, map_natCast] using hker)
    exact this
  have hval := congrArg ZMod.val heqZ
  have hpk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt hpk⟩
  have hlhs : (PadicInt.toZModPow k x).val = x.appr k := by
    change ((x.appr k : ZMod (p ^ k))).val = x.appr k
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt x k)]
  rw [hlhs, ZMod.val_natCast] at hval
  exact hval

private lemma digit_eq_teichDigit {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {α : ℤ_[p]} (hpow : α ^ (p - 1) = 1) (h1 : α ≠ 1) (hm1 : α ≠ -1) :
    2 ≤ α.appr 1 ∧ α.appr 1 ≤ p - 2 ∧
      ∀ n : ℕ, OMA.S_mo_416945.digit p α n = teichDigit p (α.appr 1) n := by
  set a : ℕ := α.appr 1
  have halt : a < p := by simpa [pow_one] using PadicInt.appr_lt α 1
  have hspec1 : (p : ℤ_[p]) ∣ α - (a : ℤ_[p]) := by
    simpa [pow_one, Ideal.mem_span_singleton] using PadicInt.appr_spec 1 α
  have hndvd_pred : ¬ p ∣ p - 1 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have ha0 : a ≠ 0 := by
    intro ha0
    have hpa : (p : ℤ_[p]) ∣ α := by simpa [ha0] using hspec1
    have h0 : PadicInt.toZMod α = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
      exact hpa
    have h1z : (PadicInt.toZMod α) ^ (p - 1) = 1 := by rw [← map_pow, hpow, map_one]
    rw [h0, zero_pow (by omega)] at h1z
    exact zero_ne_one h1z
  have ha1 : a ≠ 1 := by
    intro ha1
    have hpa : (p : ℤ_[p]) ∣ α - 1 := by simpa [ha1] using hspec1
    exact h1 (padicInt_eq_one_of_pow_eq_one_of_not_dvd hndvd_pred hpa hpow)
  have hapm1 : a ≠ p - 1 := by
    intro hapm1
    have hpa : (p : ℤ_[p]) ∣ (-α) - 1 := by
      have hcast : ((p - 1 : ℕ) : ℤ_[p]) = (p : ℤ_[p]) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have h1' : (p : ℤ_[p]) ∣ α - ((p : ℤ_[p]) - 1) := by rwa [hapm1, hcast] at hspec1
      have h2' : (p : ℤ_[p]) ∣ α + 1 := by
        have : α + 1 = (α - ((p : ℤ_[p]) - 1)) + (p : ℤ_[p]) := by ring
        rw [this]
        exact dvd_add h1' dvd_rfl
      have : (-α) - 1 = -(α + 1) := by ring
      rw [this]
      exact dvd_neg.mpr h2'
    have heven : Even (p - 1) := by
      have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩
    have hneg_pow : (-α) ^ (p - 1) = 1 := by
      rw [Even.neg_pow heven, hpow]
    have hneg1 : -α = 1 := padicInt_eq_one_of_pow_eq_one_of_not_dvd hndvd_pred hpa hneg_pow
    exact hm1 (by linear_combination -hneg1)
  refine ⟨by omega, by omega, fun n => ?_⟩
  have hα_pn : α ^ (p ^ n) = α := by
    obtain ⟨q, hq⟩ := pow_pred_dvd_pow_sub_one p (by omega) n
    have hpn : p ^ n = 1 + (p - 1) * q := by
      have h1le : 1 ≤ p ^ n := one_le_pow₀ (by omega)
      omega
    rw [hpn, pow_add, pow_one, pow_mul, hpow, one_pow, mul_one]
  have hlift : (p : ℤ_[p]) ^ (n + 1) ∣ α - ((a ^ (p ^ n) : ℕ) : ℤ_[p]) := by
    have := pow_prime_pow_congr hspec1 n
    rw [hα_pn] at this
    rwa [Nat.cast_pow]
  unfold OMA.S_mo_416945.digit teichDigit
  rw [appr_eq_mod_of_dvd α (a ^ (p ^ n)) (n + 1) hlift]

private lemma teichDigit_sub {p a n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha1 : 2 ≤ a) (ha2 : a ≤ p - 2) (hn : 1 ≤ n) :
    teichDigit p (p - a) n = p - 1 - teichDigit p a n := by
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hodd_pn : Odd (p ^ n) := hodd_p.pow
  have hbaseZ : (p : ℤ) ∣ ((p - a : ℕ) : ℤ) - (-(a : ℤ)) := by
    refine ⟨1, ?_⟩
    rw [Nat.cast_sub (by omega : a ≤ p)]
    ring
  have hliftZ : (p : ℤ) ^ (n + 1) ∣ ((p - a : ℕ) : ℤ) ^ (p ^ n) - (-(a : ℤ)) ^ (p ^ n) :=
    pow_prime_pow_congr hbaseZ n
  rw [Odd.neg_pow hodd_pn, sub_neg_eq_add] at hliftZ
  have hdvdN : p ^ (n + 1) ∣ (p - a) ^ (p ^ n) + a ^ (p ^ n) := by
    exact_mod_cast hliftZ
  set r : ℕ := a ^ (p ^ n) % p ^ (n + 1)
  have hMpos : 0 < p ^ (n + 1) := pow_pos hp.pos (n + 1)
  have hr_lt : r < p ^ (n + 1) := Nat.mod_lt _ hMpos
  have hpa_ndvd : ¬ p ∣ a := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hpow_ndvd : ¬ p ∣ a ^ (p ^ n) := fun h => hpa_ndvd (hp.dvd_of_dvd_pow h)
  have hpn_ndvd_r : ¬ p ^ n ∣ r := by
    intro hr
    have hpr : p ∣ r := (dvd_pow_self p (by omega : n ≠ 0)).trans hr
    have hpM : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
    have hdiv : a ^ (p ^ n) = p ^ (n + 1) * (a ^ (p ^ n) / p ^ (n + 1)) + r :=
      (Nat.div_add_mod _ _).symm
    exact hpow_ndvd (hdiv ▸ dvd_add (dvd_mul_of_dvd_left hpM _) hpr)
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · exact absurd (hr0 ▸ dvd_zero _) hpn_ndvd_r
    · exact hrpos
  have hmod_comp : (p - a) ^ (p ^ n) % p ^ (n + 1) = p ^ (n + 1) - r := by
    have hsum_mod : ((p - a) ^ (p ^ n) + r) % p ^ (n + 1) = 0 := by
      have : (p - a) ^ (p ^ n) + r ≡ (p - a) ^ (p ^ n) + a ^ (p ^ n) [MOD p ^ (n + 1)] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      rw [Nat.ModEq] at this
      rw [this, Nat.mod_eq_zero_of_dvd hdvdN]
    have hmod_add : (((p - a) ^ (p ^ n) % p ^ (n + 1)) + r) % p ^ (n + 1) = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hsum_mod
    set s := (p - a) ^ (p ^ n) % p ^ (n + 1)
    have hs_lt : s < p ^ (n + 1) := Nat.mod_lt _ hMpos
    have hsr_lt : s + r < 2 * p ^ (n + 1) := by omega
    have hsr_dvd : p ^ (n + 1) ∣ s + r := Nat.dvd_of_mod_eq_zero hmod_add
    rcases hsr_dvd with ⟨t, ht⟩
    have ht1 : t = 1 := by nlinarith
    subst ht1
    rw [mul_one] at ht
    omega
  unfold teichDigit
  rw [hmod_comp]
  set P := p ^ n
  have hPpos : 0 < P := pow_pos hp.pos n
  have hPsucc : p ^ (n + 1) = p * P := by rw [pow_succ']
  set q := r / P
  set rem := r % P
  have hr_eq : r = P * q + rem := (Nat.div_add_mod r P).symm
  have hrem_lt : rem < P := Nat.mod_lt r hPpos
  have hrem_pos : 0 < rem := by
    rcases Nat.eq_zero_or_pos rem with h0 | hpos
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hpn_ndvd_r
    · exact hpos
  have hq_lt : q < p := by
    rw [Nat.div_lt_iff_lt_mul hPpos, ← hPsucc]
    exact hr_lt
  have hsub_eq : p ^ (n + 1) - r = P * (p - 1 - q) + (P - rem) := by
    rw [hPsucc, hr_eq]
    zify [hq_lt.le, (show 1 ≤ p by omega), (show q ≤ p - 1 by omega), hrem_lt.le,
      (show P * q + rem ≤ p * P by rw [← hr_eq, ← hPsucc]; exact hr_lt.le)]
    ring
  rw [hsub_eq, Nat.mul_add_div hPpos, Nat.div_eq_of_lt (by omega : P - rem < P), add_zero]

/-! ### Part 4: Cesàro stability and discrete Weyl / Fourier equidistribution -/

private lemma tendsto_count_of_eq_of_ge_one {u v : ℕ → ℕ} (huv : ∀ n, 1 ≤ n → u n = v n)
    {b : ℕ} {L : ℝ}
    (hu : Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => u n = b).card : ℝ) / N)
      atTop (nhds L)) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => v n = b).card : ℝ) / N)
      atTop (nhds L) := by
  have hdiff : Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => v n = b).card : ℝ) / N -
      (((Finset.range N).filter fun n => u n = b).card : ℝ) / N) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => (1 : ℝ) / N) ?_
      (tendsto_one_div_atTop_nhds_zero_nat)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    set su := (Finset.range N).filter (fun n => u n = b)
    set sv := (Finset.range N).filter (fun n => v n = b)
    have hsub1 : sv \ {0} = su \ {0} := by
      ext n
      simp only [su, sv, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hn, hvn⟩, hn0⟩
        exact ⟨⟨hn, by rw [huv n (by omega)]; exact hvn⟩, hn0⟩
      · rintro ⟨⟨hn, hun⟩, hn0⟩
        exact ⟨⟨hn, by rw [← huv n (by omega)]; exact hun⟩, hn0⟩
    have hcard_le1 : sv.card ≤ su.card + 1 := by
      have h1 : sv.card ≤ (sv \ {0}).card + ({0} : Finset ℕ).card := by
        calc sv.card ≤ ((sv \ {0}) ∪ {0}).card :=
              Finset.card_le_card (fun x hx => by by_cases hx0 : x = 0 <;> simp [hx, hx0])
          _ ≤ (sv \ {0}).card + ({0} : Finset ℕ).card := Finset.card_union_le _ _
      rw [hsub1, Finset.card_singleton] at h1
      have h2 : (su \ {0}).card ≤ su.card := Finset.card_le_card Finset.sdiff_subset
      omega
    have hcard_le2 : su.card ≤ sv.card + 1 := by
      have h1 : su.card ≤ (su \ {0}).card + ({0} : Finset ℕ).card := by
        calc su.card ≤ ((su \ {0}) ∪ {0}).card :=
              Finset.card_le_card (fun x hx => by by_cases hx0 : x = 0 <;> simp [hx, hx0])
          _ ≤ (su \ {0}).card + ({0} : Finset ℕ).card := Finset.card_union_le _ _
      rw [← hsub1, Finset.card_singleton] at h1
      have h2 : (sv \ {0}).card ≤ sv.card := Finset.card_le_card Finset.sdiff_subset
      omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hNpos]
    apply div_le_div_of_nonneg_right _ hNpos.le
    rw [abs_le]
    have h1R : (sv.card : ℝ) ≤ (su.card : ℝ) + 1 := by exact_mod_cast hcard_le1
    have h2R : (su.card : ℝ) ≤ (sv.card : ℝ) + 1 := by exact_mod_cast hcard_le2
    constructor <;> linarith
  have hsum := hdiff.add hu
  simpa using hsum

private noncomputable def eChar (p : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ))

private lemma eChar_eq_cos_sin (p : ℕ) (m : ℕ) :
    eChar p (m : ℤ) =
      (Real.cos (2 * Real.pi * (m : ℝ) / p) : ℂ) +
      (Real.sin (2 * Real.pi * (m : ℝ) / p) : ℂ) * Complex.I := by
  unfold eChar
  have harg : (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * (m : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma eChar_add (p : ℕ) (a b : ℤ) :
    eChar p (a + b) = eChar p a * eChar p b := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_neg (p : ℕ) (a : ℤ) :
    eChar p (-a) = starRingEnd ℂ (eChar p a) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

private lemma eChar_mul_p (p : ℕ) (hp : p ≠ 0) (k : ℤ) :
    eChar p ((p : ℤ) * k) = 1 := by
  unfold eChar
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have harg : 2 * Real.pi * Complex.I * (((p : ℤ) * k : ℤ) : ℂ) / (p : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hpC]
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma eChar_pow (p : ℕ) (a : ℤ) (t : ℕ) :
    (eChar p a) ^ t = eChar p ((t : ℤ) * a) := by
  unfold eChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma eChar_ne_one_of_abs_lt {p : ℕ} (hp : 0 < p) {d : ℤ}
    (hd0 : d ≠ 0) (hdlt : |d| < (p : ℤ)) : eChar p d ≠ 1 := by
  unfold eChar
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (d : ℂ) / (p : ℂ) = (m : ℂ) := by
    have : (2 * Real.pi * Complex.I) * ((d : ℂ) / (p : ℂ)) = (2 * Real.pi * Complex.I) * (m : ℂ) := by
      calc (2 * Real.pi * Complex.I) * ((d : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * (d : ℂ) / (p : ℂ) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
    exact mul_left_cancel₀ h2piI this
  have h2 : (d : ℂ) = (m : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp h1
  have h3 : d = m * (p : ℤ) := by exact_mod_cast h2
  have hm0 : m ≠ 0 := by
    intro hm0; rw [hm0, zero_mul] at h3; exact hd0 h3
  have habs : (p : ℤ) ≤ |d| := by
    rw [h3, abs_mul, abs_of_pos (by exact_mod_cast hp : (0 : ℤ) < p)]
    have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
    nlinarith
  omega

private lemma sum_eChar_orthog {p : ℕ} (hp : 0 < p) {x b : ℕ} (hx : x < p) (hb : b < p) :
    (∑ t ∈ Finset.range p, eChar p ((t : ℤ) * ((x : ℤ) - (b : ℤ)))) =
      if x = b then (p : ℂ) else 0 := by
  split_ifs with hxb
  · subst hxb
    simp [eChar]
  · set d : ℤ := (x : ℤ) - (b : ℤ)
    have hd0 : d ≠ 0 := by omega
    have hdlt : |d| < (p : ℤ) := by
      rw [abs_lt]; omega
    have hne : eChar p d ≠ 1 := eChar_ne_one_of_abs_lt hp hd0 hdlt
    have hpow : (eChar p d) ^ p = 1 := by
      rw [eChar_pow]
      exact eChar_mul_p p (Nat.ne_of_gt hp) d
    have hgeom : (∑ t ∈ Finset.range p, (eChar p d) ^ t) * (eChar p d - 1) = (eChar p d) ^ p - 1 :=
      geom_sum_mul (eChar p d) p
    have hsum_eq : (∑ t ∈ Finset.range p, eChar p ((t : ℤ) * d)) =
        ∑ t ∈ Finset.range p, (eChar p d) ^ t := by
      refine Finset.sum_congr rfl fun t _ => (eChar_pow p d t).symm
    rw [hsum_eq]
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

private lemma weyl_equidistribution {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {u : ℕ → ℕ} (hu : ∀ n, u n < p)
    (hcos : ∀ t : ℕ, 1 ≤ t → 2 * t < p →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * ((t * u n : ℕ) : ℝ) / p)) / N)
        atTop (nhds 0))
    (hsin : ∀ t : ℕ, 1 ≤ t → 2 * t < p →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * ((t * u n : ℕ) : ℝ) / p)) / N)
        atTop (nhds 0)) :
    ∀ b : ℕ, b < p →
      Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => u n = b).card : ℝ) / N)
        atTop (nhds (1 / p)) := by
  have he_half : ∀ t : ℕ, 1 ≤ t → 2 * t < p →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, eChar p ((t * u n : ℕ) : ℤ)) / (N : ℂ))
        atTop (nhds 0) := by
    intro t ht1 ht2
    have hc : Tendsto (fun N : ℕ =>
        (((∑ n ∈ Finset.range N, Real.cos (2 * Real.pi * ((t * u n : ℕ) : ℝ) / p)) / N : ℝ) : ℂ))
        atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp (hcos t ht1 ht2)
      rw [Complex.ofReal_zero] at h
      exact h
    have hs : Tendsto (fun N : ℕ =>
        (((∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * ((t * u n : ℕ) : ℝ) / p)) / N : ℝ) : ℂ) *
          Complex.I)
        atTop (nhds 0) := by
      have h := ((Complex.continuous_ofReal.tendsto 0).comp (hsin t ht1 ht2)).mul_const Complex.I
      rw [Complex.ofReal_zero, zero_mul] at h
      exact h
    have hcomb := hc.add hs
    rw [add_zero] at hcomb
    refine hcomb.congr fun N => ?_
    simp_rw [eChar_eq_cos_sin, Finset.sum_add_distrib, ← Finset.sum_mul, add_div]
    push_cast
    ring
  have he_all : ∀ t : ℕ, 1 ≤ t → t < p →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, eChar p ((t * u n : ℕ) : ℤ)) / (N : ℂ))
        atTop (nhds 0) := by
    intro t ht1 ht2
    by_cases hhalf : 2 * t < p
    · exact he_half t ht1 hhalf
    · set s := p - t
      have hs1 : 1 ≤ s := by omega
      have hs2 : 2 * s < p := by
        have hodd : Odd p := hp.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hodd
        omega
      have hconj := (Complex.continuous_conj.tendsto 0).comp (he_half s hs1 hs2)
      simp only [Function.comp_def, map_zero] at hconj
      refine hconj.congr fun N => ?_
      simp only [map_div₀, map_sum, map_natCast]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← eChar_neg]
      have hdiff : ((t * u n : ℕ) : ℤ) = (p : ℤ) * (u n : ℤ) + (-((s * u n : ℕ) : ℤ)) := by
        push_cast
        have hts : (t : ℤ) + (s : ℤ) = (p : ℤ) := by
          have : t + s = p := by omega
          exact_mod_cast this
        linear_combination (u n : ℤ) * hts
      rw [hdiff, eChar_add, eChar_mul_p p hp.ne_zero, one_mul]
  intro b hb
  have hC : Tendsto (fun N : ℕ =>
      ((((Finset.range N).filter fun n => u n = b).card : ℝ) / (N : ℝ) : ℂ))
      atTop (nhds ((1 / (p : ℝ) : ℝ) : ℂ)) := by
    have hsum_tend : Tendsto (fun N : ℕ =>
        (1 / (p : ℂ)) * (1 + ∑ t ∈ Finset.Ico 1 p,
          eChar p (-((t * b : ℕ) : ℤ)) *
            ((∑ n ∈ Finset.range N, eChar p ((t * u n : ℕ) : ℤ)) / (N : ℂ))))
        atTop (nhds ((1 / (p : ℂ)) * (1 + ∑ _t ∈ Finset.Ico 1 p, (0 : ℂ)))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
      refine tendsto_finsetSum _ fun t ht => ?_
      simp only [Finset.mem_Ico] at ht
      simpa using (tendsto_const_nhds.mul (he_all t ht.1 ht.2))
    simp only [Finset.sum_const_zero, add_zero, mul_one] at hsum_tend
    have htarget : (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [htarget] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hcount :
        (((Finset.range N).filter fun n => u n = b).card : ℂ) * (p : ℂ) =
        ∑ t ∈ Finset.range p, ∑ n ∈ Finset.range N,
          eChar p ((t : ℤ) * ((u n : ℤ) - (b : ℤ))) := by
      rw [Finset.sum_comm]
      have hinner : ∀ n ∈ Finset.range N,
          (∑ t ∈ Finset.range p, eChar p ((t : ℤ) * ((u n : ℤ) - (b : ℤ)))) =
          if u n = b then (p : ℂ) else 0 := fun n _ => sum_eChar_orthog hp.pos (hu n) hb
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    have hsplit : (∑ t ∈ Finset.range p, ∑ n ∈ Finset.range N,
          eChar p ((t : ℤ) * ((u n : ℤ) - (b : ℤ)))) =
        (N : ℂ) + ∑ t ∈ Finset.Ico 1 p, eChar p (-((t * b : ℕ) : ℤ)) *
          ∑ n ∈ Finset.range N, eChar p ((t * u n : ℕ) : ℤ) := by
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext t
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      congr 1
      · simp [eChar]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← eChar_add]
        congr 1
        push_cast
        ring
    have hmain : (((Finset.range N).filter fun n => u n = b).card : ℂ) / (N : ℂ) =
        (1 / (p : ℂ)) * (1 + ∑ t ∈ Finset.Ico 1 p,
          eChar p (-((t * b : ℕ) : ℤ)) *
            ((∑ n ∈ Finset.range N, eChar p ((t * u n : ℕ) : ℤ)) / (N : ℂ))) := by
      have hdiv := congrArg (fun z : ℂ => z / ((p : ℂ) * (N : ℂ))) (hcount.trans hsplit)
      have hlhs : (((Finset.range N).filter fun n => u n = b).card : ℂ) * (p : ℂ) /
          ((p : ℂ) * (N : ℂ)) =
          (((Finset.range N).filter fun n => u n = b).card : ℂ) / (N : ℂ) := by
        field_simp [hp0, hN0]
      rw [hlhs] at hdiv
      rw [hdiv]
      rw [add_div, mul_add, mul_one]
      have h1 : (N : ℂ) / ((p : ℂ) * (N : ℂ)) = 1 / (p : ℂ) := by field_simp [hp0, hN0]
      rw [h1]
      congr 1
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    simpa using hmain.symm
  have hR := (Complex.continuous_re.tendsto ((1 / (p : ℝ) : ℝ) : ℂ)).comp hC
  rw [Complex.ofReal_re] at hR
  refine hR.congr fun N => ?_
  simp only [Function.comp_def]
  rw [← Complex.ofReal_div, Complex.ofReal_re]

/-! ### Reduced hypotheses and main reduction theorem -/

/-- Cosine Weyl sums for the elementary Teichmuller digit sequence `(a^(p^n) % p^(n+1)) / p^n`
on the reduced range `p >= 5`, `2 <= a < p / 2`, `1 <= t < p / 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ a : ℕ, 2 ≤ a → 2 * a < p →
      ∀ t : ℕ, 1 ≤ t → 2 * t < p →
        Tendsto
          (fun N : ℕ =>
            (∑ n ∈ Finset.range N,
              Real.cos (2 * Real.pi * ((t * ((a ^ (p ^ n) % p ^ (n + 1)) / p ^ n) : ℕ) : ℝ) / p)) / N)
          atTop (nhds 0)

/-- Sine Weyl sums for the elementary Teichmuller digit sequence `(a^(p^n) % p^(n+1)) / p^n`
on the reduced range `p >= 5`, `2 <= a < p / 2`, `1 <= t < p / 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ a : ℕ, 2 ≤ a → 2 * a < p →
      ∀ t : ℕ, 1 ≤ t → 2 * t < p →
        Tendsto
          (fun N : ℕ =>
            (∑ n ∈ Finset.range N,
              Real.sin (2 * Real.pi * ((t * ((a ^ (p ^ n) % p ^ (n + 1)) / p ^ n) : ℕ) : ℝ) / p)) / N)
          atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_416945.main := by
  intro hH1 hH2 p hp α ⟨k, hk, hαk⟩ hα1 hαm1 b hb
  by_cases hp2 : p = 2
  · subst hp2
    rcases padicInt_two_root_of_unity hk hαk with rfl | rfl
    · exact absurd rfl hα1
    · exact absurd rfl hαm1
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  have hpow : α ^ (p - 1) = 1 := padicInt_odd_prime_root_of_unity hp3 hk hαk
  by_cases hp3eq : p = 3
  · subst hp3eq
    have hsq : α ^ 2 = 1 := by simpa using hpow
    have hfac : (α - 1) * (α + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h' | h'
    · exact absurd (sub_eq_zero.mp h') hα1
    · exact absurd (eq_neg_of_add_eq_zero_left h') hαm1
  have hp5 : 5 ≤ p := by
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    obtain ⟨m, hm⟩ := hodd
    omega
  obtain ⟨ha1, ha2, hdig⟩ := digit_eq_teichDigit hp5 hpow hα1 hαm1
  set a : ℕ := α.appr 1
  have hEq : (fun N : ℕ => (((Finset.range N).filter fun n => OMA.S_mo_416945.digit p α n = b).card : ℝ) / N) =
      (fun N : ℕ => (((Finset.range N).filter fun n => teichDigit p a n = b).card : ℝ) / N) := by
    funext N
    simp_rw [hdig]
  rw [hEq]
  by_cases hahalf : 2 * a < p
  · exact weyl_equidistribution hp.out hp5 (fun n => teichDigit_lt hp.out.pos a n)
      (hH1 p hp.out hp5 a ha1 hahalf) (hH2 p hp.out hp5 a ha1 hahalf) b hb
  · set a' : ℕ := p - a
    have ha'1 : 2 ≤ a' := by omega
    have ha'2 : 2 * a' < p := by
      have hodd : Odd p := hp.out.odd_of_ne_two hp2
      obtain ⟨m, hm⟩ := hodd
      omega
    have hequi' : ∀ b' : ℕ, b' < p →
        Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => teichDigit p a' n = b').card : ℝ) / N)
          atTop (nhds (1 / p)) :=
      weyl_equidistribution hp.out hp5 (fun n => teichDigit_lt hp.out.pos a' n)
        (hH1 p hp.out hp5 a' ha'1 ha'2) (hH2 p hp.out hp5 a' ha'1 ha'2)
    have hcomp_eq : ∀ n, 1 ≤ n → (p - 1 - teichDigit p a' n) = teichDigit p a n := by
      intro n hn
      have hpa : p - a' = a := by omega
      have hsub := teichDigit_sub hp.out hp5 ha'1 (by omega : a' ≤ p - 2) hn
      rw [hpa] at hsub
      exact hsub.symm
    have hbase : Tendsto (fun N : ℕ =>
        (((Finset.range N).filter fun n => p - 1 - teichDigit p a' n = b).card : ℝ) / N)
        atTop (nhds (1 / p)) := by
      have hiff : ∀ n, (p - 1 - teichDigit p a' n = b) ↔ (teichDigit p a' n = p - 1 - b) := by
        intro n
        have hlt := teichDigit_lt hp.out.pos a' n
        omega
      simpa [hiff] using hequi' (p - 1 - b) (by omega)
    exact tendsto_count_of_eq_of_ge_one hcomp_eq hbase

end OMA.R_mo_416945_R2
