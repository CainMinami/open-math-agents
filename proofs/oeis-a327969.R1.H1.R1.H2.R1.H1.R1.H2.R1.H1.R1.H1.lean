import OMAReductions.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a327969 Finset

private lemma adPrimeMul (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    ad (p*k) = k + p*ad k := by
  have inc : k.primeFactors ⊆ (p*k).primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hk]
    exact subset_union_right
  have mem : p ∈ (p*k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,mul_ne_zero hp.ne_zero hk⟩
  have extn : ad k = ∑ q ∈ (p*k).primeFactors, k/q*k.factorization q := by
    apply sum_subset inc
    intro q hq hn
    have h : k.factorization q = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rwa [Nat.support_factorization]
    rw [h, mul_zero]
  rw [extn,ad]
  have part : ∀ q : ℕ, p*k/q*(p*k).factorization q =
      (if p=q then k else 0) + p*(k/q*k.factorization q) := by
    intro q
    rw [Nat.factorization_mul hp.ne_zero hk,Finsupp.add_apply,mul_add,hp.factorization,
      Finsupp.single_apply]
    congr 1
    · split
      · subst q
        rw [Nat.mul_div_cancel_left k hp.pos,mul_one]
      · rw [mul_zero]
    · by_cases d : q ∣ k
      · rw [Nat.mul_div_assoc _ d,mul_assoc]
      rw [Nat.factorization_eq_zero_of_not_dvd d,mul_zero,mul_zero,mul_zero]
  simp_rw [part]
  rw [sum_add_distrib, sum_ite_eq, if_pos mem, mul_sum]

private def calcAd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => if n ≤ 1 then 0 else
    n / n.minFac + n.minFac * calcAd t (n/n.minFac)

private lemma adEq (t n : ℕ) (h : n ≤ t) : ad n = calcAd t n := by
  induction t generalizing n with
  | zero => have : n = 0 := by omega
            simp [this,ad,calcAd]
  | succ t ih =>
    rw [calcAd]
    split
    · interval_cases n <;> simp [ad]
    · have f := Nat.minFac_prime (by omega : n ≠ 1)
      have eq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have sm := Nat.div_lt_self (by omega : 0 < n) f.one_lt
      have b := adPrimeMul n.minFac (n/n.minFac) f (by
        intro z
        rw [z,mul_zero] at eq
        omega)
      rw [eq,ih (n/n.minFac) (by omega)] at b
      exact b

private lemma table : ∀ k < 250,
    let d := calcAd 249 k
    let p := (249-k)/d
    (d = 0 → k ≠ 249) ∧ (p.Prime → k+p*d = 249 → p*k = 198) := by
  decide +kernel

private lemma invert (n : ℕ) (h : ad n = 249) : n = 198 := by
  have nn : 1 < n := by
    by_contra! e
    interval_cases n <;> simp [ad] at h
  obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  rw [adPrimeMul p k hp (by intro e; rw [e,mul_zero] at nn; omega)] at h
  have lk : k ≤ 249 := by omega
  have t := table k (by omega)
  dsimp only at t
  rw [← adEq 249 k lk] at t
  have pos : 0 < ad k := by
    by_contra! z
    have e : ad k = 0 := by omega
    rw [e,mul_zero] at h
    exact t.1 e (by omega)
  have e : (249-k)/ad k = p := by
    rw [show 249-k=p*ad k by omega,Nat.mul_div_cancel p pos]
  rw [e] at t
  exact t.2 hp h

theorem OMA.solution : OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := invert

