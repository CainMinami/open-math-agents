import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R3_H2_R1

/-! Hall witnesses from the first n multiples of a small divisor after m. -/

-- Split by @vcheckk. Original proof written by Claude Code (Claude Opus) agents.
-- Credit: @sashaMSU (shorter proof)
open Finset

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R3_H2_R1.H1 := by
  intro n m t _ _ hall
  let I := Ioc m (m + n*t)
  let N := fun i : Fin n => I.filter (fun x => i.val+1 ∣ x)
  suffices ∀ s : Finset (Fin n), s.card ≤ (s.biUnion N).card by
    obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp this
    refine ⟨f,hf,fun i => ?_⟩
    simpa [N,I, Nat.lt_succ_iff, and_assoc, ← Nat.add_assoc] using h i
  intro s
  by_cases small : ∃ i ∈ s, i.val+1 ≤ t
  · -- Map j directly to the (j+1)-st multiple after m.
    obtain ⟨i,hi,hit⟩ := small
    let d := i.val+1
    have hd : 0 < d := Nat.succ_pos _
    apply card_le_card_of_injOn (fun j : Fin n => (m/d + (j.val+1))*d)
    · intro j _
      refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_Ioc.mpr ?_,dvd_mul_left d _⟩⟩
      dsimp only
      rw [add_mul]
      have hr := Nat.mod_lt m hd
      have h := Nat.div_add_mod m d
      rw [mul_comm d] at h
      have u : (j.val+1)*d ≤ n*t := Nat.mul_le_mul j.isLt hit
      have l : d ≤ (j.val+1)*d := Nat.le_mul_of_pos_left d (Nat.succ_pos j.val)
      constructor <;> omega
    · intro a _ b _ e
      exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hd e; omega)
  push Not at small
  let D := s.image (fun i => i.val+1)
  have hc : D.card = s.card :=
    card_image_of_injective _ (fun _ _ h => Fin.ext (Nat.succ.inj h))
  rw [← hc]
  refine (hall D ?_).trans (card_le_card ?_)
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,i.isLt⟩,small i hi⟩
  · intro x hx
    obtain ⟨hx,d,hd,h⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,h⟩⟩

