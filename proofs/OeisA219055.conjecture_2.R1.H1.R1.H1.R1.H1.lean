import OMAReductions.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1
import Mathlib

/-! Counting proper prime powers. -/

open Finset

private theorem badD (m : ℕ) :
    ∃ B : Finset ℕ, B.card ≤ (m.sqrt+1)*(Nat.log 2 m+1) ∧
      ∀ x ≤ m, IsPrimePow x → x ∉ B → Nat.Prime x := by
  let s := (range (m.sqrt+1)) ×ˢ (range (Nat.log 2 m+1))
  refine ⟨s.image (fun z => z.1 ^ z.2), ?_, ?_⟩
  · exact card_image_le.trans (by simp [s])
  intro x hx hpp hn
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  by_cases he : k = 1
  · rw [he, pow_one]; exact hp
  have hp2 := hp.two_le
  have hk2 : 2 ≤ k := by omega
  have hpm : p ≤ m.sqrt := Nat.le_sqrt'.mpr ((pow_le_pow_right₀ hp.one_lt.le hk2).trans hx)
  have hkm := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) ((Nat.pow_le_pow_left hp2 k).trans hx)
  exact False.elim (hn (mem_image.mpr ⟨(p,k), by simp only [s,mem_product,mem_range]; exact ⟨Nat.lt_succ_of_le hpm,Nat.lt_succ_of_le hkm⟩, rfl⟩))

theorem OMA.solution : OMA.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1.H1 := badD
