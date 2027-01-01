import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1
import Mathlib

/-! A067720. The squarefree case modulo eight. -/

namespace TotientBridgeB

lemma four {k p : ℕ} (hk : 4 ∣ k) (mem : p ∈ (k^2+1).primeFactors) :
    4 ∣ p-1 := by
  have hp := Nat.prime_of_mem_primeFactors mem
  have div := Nat.dvd_of_mem_primeFactors mem
  have ne : p ≠ 2 := by
    intro e
    have hd : 2 ∣ k := dvd_trans (by decide) hk
    rw [e] at div
    exact absurd ((Nat.dvd_add_iff_right (dvd_pow hd (by decide : 2 ≠ 0))).mpr div) (by decide)
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at h
  have h' := ZMod.mod_four_ne_three_of_sq_eq_neg_one
    (show (k : ZMod p)^2 = -1 by linear_combination h)
  have := hp.mod_two_eq_one_iff_ne_two.mpr ne
  omega

theorem sqfree : OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1.H4 := by
  intro k hk sf hc
  let s := (k^2+1).primeFactors
  have bound (u : Finset ℕ) (hu : u ⊆ s) : 4^u.card ∣ ∏ p ∈ u, (p-1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => four hk (hu hp)
  rw [Nat.totient_eq_div_primeFactors_mul]
  apply dvd_mul_of_dvd_right
  change 128 ∣ ∏ p ∈ s, (p-1)
  change 3 ≤ s.card at hc
  by_cases hs : 4 ≤ s.card
  · exact dvd_trans (by decide : 128 ∣ 4^4) ((pow_dvd_pow 4 hs).trans (bound s (by rfl)))
  have ct : s.card = 3 := by omega
  by_cases h : ∃ p ∈ s, 8 ∣ p-1
  · obtain ⟨p,mem,hp⟩ := h
    have hu := bound (s.erase p) (Finset.erase_subset _ _)
    rw [Finset.card_erase_of_mem mem,ct] at hu
    rw [← Finset.mul_prod_erase _ _ mem]
    exact Nat.mul_dvd_mul hp hu
  push Not at h
  have mod5 (p : ℕ) (mem : p ∈ s) : p % 8 = 5 := by
    have h4 := four hk mem
    have h8 := h p mem
    have h0 := Nat.pos_of_mem_primeFactors mem
    omega
  have prod (u : Finset ℕ) (hu : u ⊆ s) : (∏ p ∈ u, p) ≡ 5^u.card [MOD 8] := by
    induction u using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert p u hp ih =>
      rw [Finset.prod_insert hp,Finset.card_insert_of_notMem hp,pow_succ']
      exact (show p ≡ 5 [MOD 8] from mod5 p (hu (by simp))).mul
        (ih (Finset.Subset.trans (Finset.subset_insert p u) hu))
  have ht := prod s (by rfl)
  rw [ct,show (∏ p ∈ s, p) = k^2+1 from Nat.prod_primeFactors_of_squarefree sf] at ht
  have dv : 8 ∣ k^2 := dvd_trans (by decide : 8 ∣ 4^2) (pow_dvd_pow_of_dvd hk _)
  change (k^2+1)%8 = 5^3%8 at ht
  rw [Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp dv] at ht
  norm_num at ht

end TotientBridgeB

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1.H4 := TotientBridgeB.sqfree
