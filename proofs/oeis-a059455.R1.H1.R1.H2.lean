import OMAReductions.R_oeis_a059455_R1_H1_R1
import Mathlib

/-! Transfer the sieve through the progression 30k-1. -/

namespace Shift59455
open Finset

lemma cutoff {z a : ℕ} (hz : 0 < z) (hm : 30 ∣ a)
    (hs : ∀ p ∈ (Ioc 5 (6*z^2+5)).filter Nat.Prime, ¬ p ∣ a-1) (ha' : 2 < a) :
    (30*z^5)^2 < (a-1).minFac^5 := by
  let p := (a-1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ a-1 := Nat.minFac_dvd _
  have hl : 5 < p := by
    by_contra! h
    have ht : p ∣ 30 := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := by intro he; rw [he] at hp; exact (by decide : ¬ Nat.Prime 4) hp
      rcases (show p = 2 ∨ p = 3 ∨ p = 5 by omega) with h|h|h <;> rw [h] <;> decide
    have hu := (Nat.dvd_add_right hd).mp (show p ∣ a-1+1 by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
      exact ht.trans hm)
    exact hp.not_dvd_one hu
  have hu : 6*z^2+5 < p := by
    by_contra! h
    exact hs p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,h⟩,hp⟩) hd
  calc
    _ = 900*z^10 := by ring
    _ < 7776*z^10 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hz _)
    _ = (6*z^2)^5 := by ring
    _ ≤ p^5 := Nat.pow_le_pow_left (by omega) _


lemma transfer (z : ℕ) (hz : 0 < z) :
    let P := (Ioc 5 (6*z^2+5)).filter Nat.Prime
    let T := (Icc 1 (z^5)).filter fun k =>
      ∀ p ∈ P, ¬ p ∣ (30*k-1)*(60*k-1)*(120*k-1)
    ∃ S : Finset ℕ, S ⊆ range (30*z^5) ∧ T.card ≤ S.card ∧
      ∀ N ≤ 30*z^5, (S ∩ Ico N (2*N)).card ≤
        ((Ico N (2*N)).filter fun q => N^2 < q.minFac^5 ∧
          N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5).card := by
  intro P T
  refine ⟨T.image (fun k => 30*k-1),?_,?_,?_⟩
  · intro q hq
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hk).1
    apply mem_range.mpr
    omega
  · apply le_of_eq
    symm
    apply card_image_of_injOn
    intro k hk j hj he
    dsimp at he
    omega
  · intro N hN
    apply card_le_card
    intro q hq
    obtain ⟨hm,hi⟩ := mem_inter.mp hq
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    obtain ⟨hi',hs⟩ := mem_filter.mp hk
    have := (mem_Icc.mp hi').1
    refine mem_filter.mpr ⟨hi,?_⟩
    rw [show 2*(30*k-1)+1 = 60*k-1 by omega,show 4*(30*k-1)+3 = 120*k-1 by omega]
    have hb := Nat.pow_le_pow_left hN 2
    refine ⟨hb.trans_lt (cutoff hz (dvd_mul_right _ _) ?_ (by omega)),
      hb.trans_lt (cutoff hz (dvd_mul_of_dvd_left (by decide : 30 ∣ 60) _) ?_ (by omega)),
      hb.trans_lt (cutoff hz (dvd_mul_of_dvd_left (by decide : 30 ∣ 120) _) ?_ (by omega))⟩
    · exact fun p hp hd => hs p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
    · exact fun p hp hd => hs p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    · exact fun p hp hd => hs p hp (dvd_mul_of_dvd_right hd _)

end Shift59455

theorem OMA.solution : OMA.R_oeis_a059455_R1_H1_R1.H2 := by
  exact Shift59455.transfer