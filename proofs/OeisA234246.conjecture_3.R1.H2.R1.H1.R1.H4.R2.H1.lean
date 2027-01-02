import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2
import Mathlib

/-! Cover the nonprime support of the von Mangoldt function by a box of bases and exponents. -/

open ArithmeticFunction

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2.H1 := by
  intro e
  let box := Finset.range (Nat.sqrt e + 1) ×ˢ Finset.range (Nat.log 2 e + 1)
  refine ⟨box.image (fun z => z.1 ^ z.2), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [box])
  intro n hne hΛ hn
  obtain ⟨k, hk, hk0, p, _, hpow, hp⟩ :=
    (isPrimePow_nat_iff_bounded_log n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  have hk2 : 2 ≤ k := by
    by_contra! hk'
    have : k = 1 := by omega
    rw [this, pow_one] at hpow
    exact hn (hpow.symm ▸ hp)
  have hpe : p ≤ Nat.sqrt e := by
    apply Nat.le_sqrt'.2
    exact (Nat.pow_le_pow_right hp.pos hk2).trans (hpow ▸ hne)
  refine Finset.mem_image.mpr ⟨(p, k), ?_, hpow.symm⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpe),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans (Nat.log_mono_right hne)))⟩
