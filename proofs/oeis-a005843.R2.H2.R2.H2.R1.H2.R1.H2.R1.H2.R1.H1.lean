import OMAReductions.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Let m = 2n - p and f = minFac m. Since m is semiprime it is not prime, so f is a prime
with f^2 <= m < 2n <= 4800, hence f <= 69 and, being prime, f <= 67. For every
n in (1200, 2400] the literal witness list W gives a prime p' <= n with 2n - p' coprime
to 67!, i.e. with no prime divisor <= 67; so 67 < minFac (2n - p').

The cheap primality test isPp and its correctness proof are the ones written by the
same submitter for oeis-a237595.R1.H3.R1.H2.R1.H2.R1.H1.
-/

namespace Aux

/-- 48! - the product of the integers 2, 3, ..., 48. -/
def primorial : ℕ := 12413915592536072670862289047373375038521486354677760000000000

/-- The primes up to 48. -/
def smallP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- A cheap primality test, correct for all v <= 2400. -/
def isP (v : ℕ) : Bool :=
  Nat.ble 2 v && (Nat.gcd v primorial == 1 || (Nat.ble v 48 && smallP.contains v))

set_option maxRecDepth 20000 in
lemma primorial_eq : primorial = Nat.factorial 48 := by decide

set_option maxRecDepth 20000 in
lemma not_dvd_primorial {p : ℕ} (hp : p.Prime) (h48 : 48 < p) : ¬ p ∣ primorial := by
  rw [primorial_eq]
  intro h
  have hle := (hp.dvd_factorial (n := 48)).mp h
  omega

set_option maxRecDepth 20000 in
lemma gcd_ne_one {v : ℕ} (h2 : 2 ≤ v) (hv : v ≤ 2400) (hnp : ¬ v.Prime)
    (hg : Nat.gcd v primorial = 1) : False := by
  have hne1 : v ≠ 1 := by omega
  have hpos : 0 < v := by omega
  have hd : (Nat.minFac v).Prime := Nat.minFac_prime hne1
  have hd2 : 2 ≤ Nat.minFac v := hd.two_le
  have hdvd : Nat.minFac v ∣ v := Nat.minFac_dvd v
  have hsq : (Nat.minFac v) ^ 2 ≤ v := Nat.minFac_sq_le_self hpos hnp
  have hd48 : Nat.minFac v ≤ 48 := by
    by_contra h
    have h49 : 49 ≤ Nat.minFac v := by omega
    have hm := Nat.mul_le_mul h49 h49
    have hsq' : Nat.minFac v * Nat.minFac v ≤ 2400 := by
      calc Nat.minFac v * Nat.minFac v = (Nat.minFac v) ^ 2 := (sq _).symm
        _ ≤ v := hsq
        _ ≤ 2400 := hv
    omega
  have hdvdL : Nat.minFac v ∣ primorial := by
    rw [primorial_eq]
    exact Nat.dvd_factorial (by omega) hd48
  have hdvdg : Nat.minFac v ∣ Nat.gcd v primorial := Nat.dvd_gcd hdvd hdvdL
  have hposg : 0 < Nat.gcd v primorial := by rw [hg]; norm_num
  have hle := Nat.le_of_dvd hposg hdvdg
  omega

set_option maxRecDepth 20000 in
lemma isP_iff (v : ℕ) (hv : v ≤ 2400) : isP v = true ↔ v.Prime := by
  rcases le_or_gt v 48 with hlow | hhigh
  · interval_cases v <;> decide
  · have hb2 : Nat.ble 2 v = true := by rw [Nat.ble_eq]; omega
    have hb48 : Nat.ble v 48 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]
      omega
    rw [isP, hb2, hb48]
    simp only [Bool.true_and, Bool.false_and, Bool.or_false, beq_iff_eq]
    constructor
    · intro hg
      by_contra hnp
      exact gcd_ne_one (by omega) hv hnp hg
    · intro hp
      have hcop : Nat.Coprime v primorial := by
        apply Nat.coprime_of_dvd
        intro p hpp hpv hpL
        rcases hp.eq_one_or_self_of_dvd p hpv with h1 | h1
        · have := hpp.two_le
          omega
        · rw [h1] at hpL
          exact not_dvd_primorial hp hhigh hpL
      exact Nat.coprime_iff_gcd_eq_one.mp hcop

/-- 67! - the product of the integers 2, 3, ..., 67. -/
def prim67 : ℕ := 36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000

set_option maxRecDepth 20000 in
lemma prim67_eq : prim67 = Nat.factorial 67 := by decide

/-- Witness primes p' = W[n - 1201] for n in (1200, 2400]. -/
def W : List ℕ := [3, 5, 7, 19, 11, 13, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 3, 5, 7, 53, 11, 13, 41, 17, 19, 3, 5, 7, 53, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 61, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 103, 11, 13, 31, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 31, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3, 5, 7, 19, 11, 13, 3, 5, 7, 31, 11, 13, 37, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7, 53, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 37, 17, 19, 31, 3, 5, 7, 29, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 37, 11, 13, 31, 17, 19, 37, 23, 41, 43, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 29, 17, 19, 41, 23, 37, 41, 29, 3, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 37, 17, 19, 43, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 67, 3, 5, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 3, 5, 7, 3, 5, 7, 59, 11, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 37, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 41, 17, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 61, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 79, 17, 19, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 79, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 37, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 3, 5, 7, 31, 11, 13, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 3, 5, 7, 31, 11, 13, 3, 3, 5, 7, 3, 5, 7, 17, 11, 13, 3, 5, 7, 29, 11, 13, 47, 17, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 43, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 43, 3, 5, 7, 53, 11, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 37, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 61, 41, 29, 31, 3, 5, 7, 47, 11, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 3, 5, 7, 3, 5, 7, 43, 11, 13, 3, 5, 7, 61, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 31, 11, 13, 31, 17, 19, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 61, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 3, 5, 7, 29, 11, 13, 59, 17, 3, 5, 7, 31, 3, 5, 7, 3, 5, 7, 3, 5, 7, 29, 11, 13, 71, 17, 19, 3, 5, 7, 47, 11, 13, 53, 17, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 7, 23, 11, 3, 5, 7, 3, 5, 7, 31, 11, 13, 3, 5, 7, 37, 11, 13, 3, 5, 7, 61, 11, 13, 61, 17, 19, 3, 3, 5, 7, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 5, 7, 31, 3, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 61, 3, 5, 3, 3, 5, 3, 5, 7]

/-- Checks the witness list from the index n0 on. -/
def chkAll : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: t =>
      ((isP q && Nat.ble q n) && (Nat.gcd (2 * n - q) prim67 == 1)) && chkAll (n + 1) t

theorem witness_ok : chkAll 1201 W = true := by decide +kernel

theorem W_len : W.length = 1200 := by decide +kernel

theorem chkAll_spec : ∀ (l : List ℕ) (n0 : ℕ), chkAll n0 l = true →
    ∀ j : ℕ, j < l.length →
      isP (l.getD j 0) = true ∧ l.getD j 0 ≤ n0 + j ∧
        Nat.gcd (2 * (n0 + j) - l.getD j 0) prim67 = 1 := by
  intro l
  induction l with
  | nil => intro n0 _ j hj; simp at hj
  | cons q t ih =>
    intro n0 h j hj
    have hh := h
    rw [chkAll, Bool.and_eq_true] at hh
    obtain ⟨hC, hB⟩ := hh
    rw [Bool.and_eq_true] at hC
    obtain ⟨hD, hE⟩ := hC
    rw [Bool.and_eq_true, Nat.ble_eq] at hD
    rw [beq_iff_eq] at hE
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      exact ⟨hD.1, hD.2, hE⟩
    | succ j =>
      have hlen : j < t.length := by
        simp only [List.length_cons] at hj
        omega
      have hh2 := ih (n0 + 1) hB j hlen
      have e : n0 + 1 + j = n0 + (j + 1) := by omega
      rw [e] at hh2
      simpa [List.getD_cons_succ] using hh2

end Aux

set_option maxHeartbeats 800000 in
theorem OMA.solution :
    OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p hn1 hn2 hn51 hp_le hp_prime hsem hcube
  set m := 2 * n - p with hm
  set f := m.minFac with hf
  have hsem' : m.IsSemiprime := by rw [hm]; exact hsem
  have hf_eq : (2 * n - p).minFac = f := by rw [hf, hm]
  -- f is prime and f^2 <= m
  have hm_ge : 51 < m := by omega
  have hm_ne1 : m ≠ 1 := by omega
  have hf_prime : f.Prime := Nat.minFac_prime hm_ne1
  have hm_ne0 : m ≠ 0 := by omega
  have hm_notprime : ¬ m.Prime := by
    intro hp
    have h1 := hp.isAlmostPrime_one
    have h2 : ArithmeticFunction.cardFactors m = 2 := hsem'.2
    have h3 : ArithmeticFunction.cardFactors m = 1 := h1.2
    omega
  have hf2 : f ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_notprime
  have hf67 : f ≤ 67 := by
    have hlt : f < 70 := by
      by_contra hcon
      push_neg at hcon
      have h2 : 70 ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left hcon 2
      norm_num at h2
      omega
    by_contra hcon
    push_neg at hcon
    have hle : f ≤ 69 := by omega
    interval_cases f <;> norm_num at hf_prime
  -- the witness
  have hj : n - 1201 < Aux.W.length := by rw [Aux.W_len]; omega
  have hok := Aux.chkAll_spec Aux.W 1201 Aux.witness_ok (n - 1201) hj
  obtain ⟨hqP, hqn, hqgcd⟩ := hok
  have hn_eq : 1201 + (n - 1201) = n := by omega
  rw [hn_eq] at hqn hqgcd
  set q := Aux.W.getD (n - 1201) 0 with hq
  have hq_prime : q.Prime := (Aux.isP_iff q (by omega)).mp hqP
  have hx_gt : 1 < 2 * n - q := by omega
  have hx_ge : 2 ≤ 2 * n - q := by omega
  have hmf_prime : (2 * n - q).minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : (2 * n - q).minFac ∣ 2 * n - q := Nat.minFac_dvd _
  have hle67 : 67 < (2 * n - q).minFac := by
    by_contra hcon
    push_neg at hcon
    have hmem : (2 * n - q).minFac ∣ Aux.prim67 := by
      rw [Aux.prim67_eq]
      exact Nat.dvd_factorial (by have := hmf_prime.two_le; omega) hcon
    have hg : (2 * n - q).minFac ∣ Nat.gcd (2 * n - q) Aux.prim67 :=
      Nat.dvd_gcd hmf_dvd hmem
    have hposg : 0 < Nat.gcd (2 * n - q) Aux.prim67 := by rw [hqgcd]; norm_num
    have hle1 := Nat.le_of_dvd hposg hg
    have h2 := hmf_prime.two_le
    omega
  exact ⟨q, hqn, hq_prime, by omega⟩
