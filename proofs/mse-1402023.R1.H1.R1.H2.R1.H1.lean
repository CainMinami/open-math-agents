import OMAReductions.R_mse_1402023_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private abbrev modP : ℕ := 1000003

private def sigmaFast (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter fun d => (0 < d) && (n % d == 0)).sum

private def tauFast (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter fun d => (0 < d) && (n % d == 0)).length

private def geomSumMod (p : ℕ) : ℕ → ℕ → ℕ
  | 0, M => 1 % M
  | e + 1, M => (1 + p * geomSumMod p e M) % M

private def stripAux : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, m, acc => (acc, m)
  | fuel + 1, q, m, acc =>
    if m % q == 0 then stripAux fuel q (m / q) (acc + 1) else (acc, m)

private def sigmaPowModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, M => 1 % M
  | fuel + 1, m, k, M =>
    if m ≤ 1 then 1 % M
    else
      let q := m.minFac
      let er := stripAux m q m 0
      (geomSumMod q (er.1 * k) M * sigmaPowModAux fuel er.2 k M) % M

private def checkOne (n : ℕ) : Bool :=
  if 1 < (stripAux n 2 n 0).2 then
    let s := sigmaFast n
    let t := tauFast n
    let lhs := sigmaPowModAux s s t modP
    let rhs := ((2 ^ (t + 1) - 1) % modP * sigmaPowModAux n n t modP) % modP
    lhs != rhs
  else true

private lemma all_checkOne : ∀ n ∈ List.range 301, 0 < n → checkOne n = true := by
  decide +kernel

private lemma filter_eq_divisors (n : ℕ) (hn : 0 < n) :
    ((List.range (n + 1)).filter fun d => (0 < d) && (n % d == 0)).toFinset = n.divisors := by
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd_pos, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, Nat.ne_of_gt hn⟩
  · rintro ⟨hdvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    have hd_le : d ≤ n := Nat.le_of_dvd hn hdvd
    exact ⟨by omega, hd_pos, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma sigmaFast_eq (n : ℕ) (hn : 0 < n) : sigmaFast n = σ 1 n := by
  unfold sigmaFast
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  have hnodup : ((List.range (n + 1)).filter fun d => (0 < d) && (n % d == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hsum : ∀ l : List ℕ, l.Nodup → l.sum = ∑ x ∈ l.toFinset, x := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using h.1), ih h.2]
  rw [hsum _ hnodup, filter_eq_divisors n hn]

private lemma tauFast_eq (n : ℕ) (hn : 0 < n) : tauFast n = σ 0 n := by
  unfold tauFast
  rw [ArithmeticFunction.sigma_zero_apply]
  have hnodup : ((List.range (n + 1)).filter fun d => (0 < d) && (n % d == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup, filter_eq_divisors n hn]

private lemma geomSumMod_eq (p e M : ℕ) (hp : p.Prime) :
    σ 1 (p ^ e) % M = geomSumMod p e M := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  induction e with
  | zero => simp [geomSumMod]
  | succ e ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum, geomSumMod]
    rw [Nat.add_comm, Nat.add_mod, Nat.mul_mod, ih]
    simp [Nat.add_mod, Nat.mul_mod]

private lemma stripAux_spec :
    ∀ fuel q m acc, 2 ≤ q → 0 < m → m ≤ fuel →
      let er := stripAux fuel q m acc
      q ^ er.1 * er.2 = q ^ acc * m ∧ ¬ q ∣ er.2 ∧ 0 < er.2 ∧ acc ≤ er.1 := by
  intro fuel
  induction fuel with
  | zero => intro q m acc _ hm hle; omega
  | succ fuel ih =>
    intro q m acc hq hm hle
    simp only [stripAux]
    by_cases hdiv : (m % q == 0) = true
    · rw [if_pos hdiv]
      have hmod : m % q = 0 := beq_iff_eq.mp hdiv
      have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hm_div_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hdvd) (by omega)
      have hm_div_lt : m / q < m := Nat.div_lt_self hm (by omega)
      have hrec := ih q (m / q) (acc + 1) hq hm_div_pos (by omega)
      refine ⟨?_, hrec.2.1, hrec.2.2.1, by omega⟩
      have hqm : q * (m / q) = m := Nat.mul_div_cancel' hdvd
      calc q ^ (stripAux fuel q (m / q) (acc + 1)).1 * (stripAux fuel q (m / q) (acc + 1)).2
          = q ^ (acc + 1) * (m / q) := hrec.1
        _ = q ^ acc * (q * (m / q)) := by rw [pow_succ]; ring
        _ = q ^ acc * m := by rw [hqm]
    · rw [if_neg hdiv]
      have hndvd : ¬ q ∣ m := by
        intro hdvd
        exact hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      exact ⟨rfl, hndvd, hm, le_rfl⟩

private lemma sigmaPowModAux_eq :
    ∀ fuel m k M, 0 < m → m ≤ fuel →
      σ 1 (m ^ k) % M = sigmaPowModAux fuel m k M := by
  intro fuel
  induction fuel with
  | zero => intro m k M hm hle; omega
  | succ fuel ih =>
    intro m k M hm hle
    simp only [sigmaPowModAux]
    by_cases hm1 : m ≤ 1
    · rw [if_pos hm1]
      have hmeq : m = 1 := by omega
      subst hmeq
      simp
    · rw [if_neg hm1]
      set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq2 : 2 ≤ q := hq.two_le
      have hst := stripAux_spec m q m 0 hq2 hm le_rfl
      set er := stripAux m q m 0
      have hmul : q ^ er.1 * er.2 = m := by simpa using hst.1
      have hndvd : ¬ q ∣ er.2 := hst.2.1
      have hr_pos : 0 < er.2 := hst.2.2.1
      have he_pos : 0 < er.1 := by
        by_contra h0
        have he0 : er.1 = 0 := by omega
        rw [he0, pow_zero, one_mul] at hmul
        rw [hmul] at hndvd
        exact hndvd hq_dvd
      have hr_lt : er.2 < m := by
        have hqpow : 2 ≤ q ^ er.1 := by
          calc 2 ≤ q := hq2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ er.1 := Nat.pow_le_pow_right (by omega) he_pos
        nlinarith
      have hcop : Nat.Coprime (q ^ (er.1 * k)) (er.2 ^ k) :=
        (hq.coprime_iff_not_dvd.mpr hndvd).pow _ _
      have hpow : m ^ k = q ^ (er.1 * k) * er.2 ^ k := by
        rw [← hmul, mul_pow, pow_mul]
      rw [hpow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
      rw [Nat.mul_mod, geomSumMod_eq q (er.1 * k) M hq, ih er.2 k M hr_pos (by omega)]

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H2_R1.H1 := by
  intro n p hn_le hn_pos hp hp2 hp_dvd heq
  exfalso
  have hst := stripAux_spec n 2 n 0 (by omega) hn_pos le_rfl
  set er := stripAux n 2 n 0
  have hmul : 2 ^ er.1 * er.2 = n := by simpa using hst.1
  have hcop2 : Nat.Coprime p (2 ^ er.1) :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right er.1
  have hp_dvd_r : p ∣ er.2 := hcop2.dvd_of_dvd_mul_left (by rwa [hmul])
  have hr_gt1 : 1 < er.2 := by
    have hle : p ≤ er.2 := Nat.le_of_dvd hst.2.2.1 hp_dvd_r
    have hp_ge2 : 2 ≤ p := hp.two_le
    omega
  have hmem : n ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hchk := all_checkOne n hmem hn_pos
  unfold checkOne at hchk
  rw [if_pos hr_gt1] at hchk
  simp only [bne_iff_ne, ne_eq] at hchk
  have hs_eq : sigmaFast n = σ 1 n := sigmaFast_eq n hn_pos
  have ht_eq : tauFast n = σ 0 n := tauFast_eq n hn_pos
  have hs_pos : 0 < σ 1 n := by
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn_pos)
    have hle := Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
    exact lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)
  have hlhs : σ 1 ((σ 1 n) ^ σ 0 n) % modP =
      sigmaPowModAux (sigmaFast n) (sigmaFast n) (tauFast n) modP := by
    rw [hs_eq, ht_eq]
    exact sigmaPowModAux_eq (σ 1 n) (σ 1 n) (σ 0 n) modP hs_pos le_rfl
  have hrhs : ((2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n)) % modP =
      ((2 ^ (tauFast n + 1) - 1) % modP * sigmaPowModAux n n (tauFast n) modP) % modP := by
    rw [ht_eq, Nat.mul_mod, sigmaPowModAux_eq n n (σ 0 n) modP hn_pos le_rfl]
  have hmod_eq : σ 1 ((σ 1 n) ^ σ 0 n) % modP =
      ((2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n)) % modP := congrArg (· % modP) heq
  rw [hlhs, hrhs] at hmod_eq
  exact hchk hmod_eq
