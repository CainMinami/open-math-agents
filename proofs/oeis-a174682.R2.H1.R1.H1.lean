import OMAReductions.R_oeis_a174682_R2_H1_R1
import Mathlib

open Finset OMA.R_oeis_a174682_R2
open scoped ZMod

theorem OMA.solution : OMA.R_oeis_a174682_R2_H1_R1.H1 := by
  intro n hn inst U
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hnd : ¬ p ∣ 2*n := by
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < n) h
      omega
  have hl' : p < 2*n := lt_of_le_of_ne hu (fun he => hnd (he ▸ dvd_refl _))
  have hv := ZMod.val_natCast_of_lt hl'
  refine card_pos.mpr ⟨(p : ZMod (2*n)), ?_⟩
  simp only [U,mem_filter,mem_univ,true_and,hv]
  exact ⟨hp.coprime_iff_not_dvd.mpr hnd,hp⟩
