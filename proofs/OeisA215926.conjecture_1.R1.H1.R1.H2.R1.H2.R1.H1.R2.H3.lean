import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
Use the parent theorem clean_of_hit. For each excluded exponent a
divisor of the local sum violates the necessary residue condition.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro n hn hs hit h5 h7
  have clean := OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1.clean_of_hit ((Nat.add_comm _ _).trans hit) hs
  have local_dvd (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
      (p^(n.factorization p + 1) - 1)/(p-1) ∣ σ 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors hn]
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
    have hv := Finset.dvd_prod_of_mem (fun a => ∑ i ∈ range (n.factorization a + 1), a ^ i) hm
    rw [Nat.geomSum_eq hp.two_le] at hv
    exact hv
  constructor
  · have hp : Nat.Prime 5 := by decide
    have hd := local_dvd 5 hp h5
    have ht := hp.factorization_pos_of_dvd hn h5
    by_contra! bad
    generalize n.factorization 5 = e at hd ht bad
    have witness : ∃ q : ℕ, q ∣ (5^(e+1)-1)/4 ∧ ¬(q%8 = 1 ∨ q%8 = 7) := by
      have := bad.2
      interval_cases e
      · exact ⟨2,by decide,by decide⟩
      · exact (bad.1 rfl).elim
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨11,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨19531,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨19,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
    obtain ⟨q,hq,fail⟩ := witness
    exact fail (clean q (hq.trans hd))
  · have hp : Nat.Prime 7 := by decide
    have hd := local_dvd 7 hp h7
    have ht := hp.factorization_pos_of_dvd hn h7
    by_contra! bad
    generalize n.factorization 7 = e at hd ht bad
    have witness : ∃ q : ℕ, q ∣ (7^(e+1)-1)/6 ∧ ¬(q%8 = 1 ∨ q%8 = 7) := by
      have := bad.2
      interval_cases e
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact (bad.1 rfl).elim
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨29,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨1123,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
    obtain ⟨q,hq,fail⟩ := witness
    exact fail (clean q (hq.trans hd))
