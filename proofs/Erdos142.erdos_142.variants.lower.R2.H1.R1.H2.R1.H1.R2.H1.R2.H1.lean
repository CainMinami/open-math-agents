import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2
import Mathlib



open Finset Erdos142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2.H1 := by
  intro k p M hk hp _ hMp E hE
  have : NeZero p := ⟨hp.ne_zero⟩
  have key : ∀ t : ZMod p, ((Icc 1 M).filter fun j : ℕ => t + (j : ZMod p) ∈ E).card ≤ r k M := by
    intro t
    refine le_csSup ⟨M, ?_⟩ ⟨_, filter_subset _ _, fun T hT ⟨a, d, hc, h⟩ => ?_, rfl⟩
    · rintro _ ⟨U, hU, -, rfl⟩
      simpa using card_le_card hU
    · have mem : ∀ i < k, a + i * d ∈ (Icc 1 M).filter fun j : ℕ => t + (j : ZMod p) ∈ E :=
        fun i hi => hT (h ▸ ⟨i, mod_cast hi, by simp⟩)
      have h0 := mem_Icc.1 (mem_filter.1 (mem 0 (by omega))).1
      have h1 := mem_Icc.1 (mem_filter.1 (mem 1 (by omega))).1
      have hd : d ≠ 0 := by
        rintro rfl
        have : ENat.card T ≤ 1 := (ENat.card_le_one_iff_subsingleton _).2 ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
          rw [h] at hx hy
          obtain ⟨i, _, rfl⟩ := hx
          obtain ⟨j, _, rfl⟩ := hy
          simp)⟩
        rw [hc] at this
        have : k ≤ 1 := mod_cast this
        omega
      refine (hE ⟨t + a, d, fun h => hd (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h) (by omega)),
        fun i hi => ?_⟩).elim
      simpa [add_assoc] using (mem_filter.1 (mem i hi)).2
  have := sum_le_card_nsmul univ _ _ fun t _ => key t
  have e : ∀ j : ℕ, (univ.filter fun t : ZMod p => t + (j : ZMod p) ∈ E).card = E.card :=
    fun j => card_equiv (Equiv.addRight (j : ZMod p)) (by simp)
  simp only [card_filter] at this e
  rw [sum_comm] at this
  simpa [e] using this
