import OMAReductions.R_oeis_a244264_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a244264_R1_H1_R1.H1 := by
  intro L
  let C : ℕ := ∏ d ∈ (range (2 ^ L + 1)).filter Odd, d
  have hC_odd : Odd C := by
    refine Finset.prod_induction _ Odd ?_ odd_one ?_
    · intro a b ha hb; exact ha.mul hb
    · intro d hd; exact (mem_filter.mp hd).2
  have hC_dvd : ∀ d : ℕ, d ≤ 2 ^ L → Odd d → d ∣ C := by
    intro d hd hdo
    exact Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hdo⟩)
  refine ⟨C, hC_odd, hC_dvd, ?_⟩
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨0, ?_⟩
    intro i _ hdiv
    have hpow_even : Even (2 ^ (i + 1)) := by
      rw [pow_succ]; exact ⟨2 ^ i, by ring⟩
    have hev : Even (C * (2 * 0 + 1) + 2 ^ (i + 1)) := even_iff_two_dvd.mpr hdiv
    have hodd : Odd (C * (2 * 0 + 1) + 2 ^ (i + 1)) := by
      simpa using hC_odd.add_even hpow_even
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    by_cases hpC : p ∣ C
    · refine ⟨0, ?_⟩
      intro i _ hdiv
      have hpow : p ∣ 2 ^ (i + 1) := by
        have h1 : p ∣ C * (2 * 0 + 1) := dvd_mul_of_dvd_left hpC _
        exact (Nat.dvd_add_right h1).mp hdiv
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      have hge : 2 ≤ p := hp.two_le
      omega
    · have hp_gt : 2 ^ L < p := by
        by_contra hle
        push_neg at hle
        exact hpC (hC_dvd p hle hp_odd)
      letI : Fact p.Prime := ⟨hp⟩
      let f : ℕ → ZMod p := fun i => -(2 ^ (i + 1) : ZMod p)
      let bad : Finset (ZMod p) := (range L).image f
      have hbad_card : bad.card < Fintype.card (ZMod p) := by
        have h1 : bad.card ≤ (range L).card := card_image_le
        rw [card_range] at h1
        rw [ZMod.card p]
        have hL_lt : L < 2 ^ L := Nat.lt_two_pow_self
        omega
      have hex : ∃ y : ZMod p, y ∉ bad := by
        by_contra hall
        push_neg at hall
        have : univ ⊆ bad := fun y _ => hall y
        have hle := card_le_card this
        rw [card_univ] at hle
        omega
      obtain ⟨y, hy⟩ := hex
      have h2C_ne : ((2 * C : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        rcases hp.dvd_mul.mp hz with h2 | hC
        · have := Nat.le_of_dvd (by decide) h2
          have := hp.two_le
          omega
        · exact hpC hC
      let tZ : ZMod p := (y - (C : ZMod p)) * (((2 * C : ℕ) : ZMod p)⁻¹)
      refine ⟨tZ.val, ?_⟩
      intro i hi hdiv
      have hz : ((C * (2 * tZ.val + 1) + 2 ^ (i + 1) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
      have hcast : (C : ZMod p) * (2 * (tZ.val : ZMod p) + 1) + (2 : ZMod p) ^ (i + 1) = 0 := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hz
      rw [ZMod.natCast_zmod_val] at hcast
      have hmul : (C : ZMod p) * (2 * tZ + 1) = y := by
        have h2C_eq : (C : ZMod p) * (2 * tZ) = y - (C : ZMod p) := by
          calc (C : ZMod p) * (2 * tZ)
              = ((2 * C : ℕ) : ZMod p) * tZ := by push_cast; ring
            _ = ((2 * C : ℕ) : ZMod p) * ((y - (C : ZMod p)) * (((2 * C : ℕ) : ZMod p)⁻¹)) := rfl
            _ = (y - (C : ZMod p)) * (((2 * C : ℕ) : ZMod p) * (((2 * C : ℕ) : ZMod p)⁻¹)) := by ring
            _ = (y - (C : ZMod p)) * 1 := by rw [mul_inv_cancel₀ h2C_ne]
            _ = y - (C : ZMod p) := by ring
        calc (C : ZMod p) * (2 * tZ + 1)
            = (C : ZMod p) * (2 * tZ) + (C : ZMod p) := by ring
          _ = (y - (C : ZMod p)) + (C : ZMod p) := by rw [h2C_eq]
          _ = y := by ring
      rw [hmul] at hcast
      have hy_eq : y = f i := by
        dsimp [f]; exact eq_neg_of_add_eq_zero_left hcast
      exact hy (mem_image.mpr ⟨i, mem_range.mpr hi, hy_eq.symm⟩)
