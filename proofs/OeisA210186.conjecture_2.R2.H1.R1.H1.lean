import OMAReductions.R_OeisA210186_conjecture_2_R2_H1_R1

/-!
Credit: @marcellantal

Step H1 of OeisA210186.conjecture_2.R2.H1.R1: distinct primes are pairwise coprime,
so the product of a finset of primes that all divide P divides P.
-/

theorem OMA.solution : OMA.R_OeisA210186_conjecture_2_R2_H1_R1.H1 := by
  intro S P h
  exact Finset.prod_primes_dvd P (fun p hp => (h p hp).1.prime) (fun p hp => (h p hp).2)
