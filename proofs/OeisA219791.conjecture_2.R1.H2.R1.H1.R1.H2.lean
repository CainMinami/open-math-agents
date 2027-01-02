import OMAReductions.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1

-- Step OeisA219791.conjecture_2.R1.H2.R1.H1.R1.H2
-- Credit: @CosmicCrusader23
-- Mobius sum over divisors of gcd(x, (nthRoot r x)!) detects x < x.minFac^r.

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1.H2 := by
  intro x r hx hr
  have hsum : (∑ d ∈ (Nat.gcd x (Nat.nthRoot r x).factorial).divisors, moebius d) =
      if Nat.gcd x (Nat.nthRoot r x).factorial = 1 then (1 : ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [hsum]
  have hiff : Nat.gcd x (Nat.nthRoot r x).factorial = 1 ↔ x < x.minFac ^ r := by
    have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
    constructor
    · intro hgcd
      rw [← Nat.nthRoot_lt_iff hr]
      by_contra hle
      push_neg at hle
      have hdvd1 : x.minFac ∣ x := Nat.minFac_dvd x
      have hdvd2 : x.minFac ∣ (Nat.nthRoot r x).factorial :=
        Nat.dvd_factorial hmp.pos hle
      have hdvd : x.minFac ∣ Nat.gcd x (Nat.nthRoot r x).factorial :=
        Nat.dvd_gcd hdvd1 hdvd2
      rw [hgcd] at hdvd
      exact hmp.not_dvd_one hdvd
    · intro hlt
      by_contra hne
      set g := Nat.gcd x (Nat.nthRoot r x).factorial
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hp : g.minFac.Prime := Nat.minFac_prime hne
      have hpg : g.minFac ∣ g := Nat.minFac_dvd g
      have hpx : g.minFac ∣ x := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpf : g.minFac ∣ (Nat.nthRoot r x).factorial := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hmle : x.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp.two_le hpx
      have hfle : g.minFac ≤ Nat.nthRoot r x := hp.dvd_factorial.mp hpf
      have hle : x.minFac ≤ Nat.nthRoot r x := le_trans hmle hfle
      have hpow : x.minFac ^ r ≤ x := (Nat.le_nthRoot_iff hr).mp hle
      omega
  by_cases h : x < x.minFac ^ r
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]
