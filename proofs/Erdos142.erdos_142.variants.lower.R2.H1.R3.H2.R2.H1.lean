import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2
import Mathlib



theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2.H1 := by
  intro k p _ hp E hE
  have : NeZero p := ⟨by rintro rfl; simp at hp⟩
  let S := (Finset.Icc 1 p).filter fun n : ℕ => (n : ZMod p) ∈ E
  refine (Finset.card_le_card_of_surjOn (s := S) (Nat.cast : ℕ → ZMod p) fun x hx => ?_).trans
    (le_csSup ⟨p, ?_⟩ ⟨S, Finset.filter_subset _ _, fun T hT ⟨a, d, hc, h⟩ => ?_, rfl⟩)
  · have e : (((x - 1).val + 1 : ℕ) : ZMod p) = x := by simp
    refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, ZMod.val_lt (x - 1)⟩, ?_⟩, e⟩
    rwa [e]
  · rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  · by_contra hk
    have mem : ∀ i < k, a + i * d ∈ S := fun i hi => hT (h ▸ ⟨i, mod_cast hi, by simp⟩)
    have hk1 : 1 < k := by have := not_le.1 hk; exact_mod_cast this
    have h0 := Finset.mem_Icc.1 (Finset.mem_filter.1 (mem 0 (by omega))).1
    have h1 := Finset.mem_Icc.1 (Finset.mem_filter.1 (mem 1 hk1)).1
    have hd : d ≠ 0 := by
      rintro rfl
      refine hk (hc ▸ (ENat.card_le_one_iff_subsingleton _).2 ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩)
      rw [h] at hx hy
      obtain ⟨i, _, rfl⟩ := hx
      obtain ⟨j, _, rfl⟩ := hy
      simp
    refine hE ⟨a, d, fun h => hd (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h) (by omega)),
      fun i hi => ?_⟩
    simpa using (Finset.mem_filter.1 (mem i hi)).2
