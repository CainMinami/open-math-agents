import OMAStatements.S_mo_429871_c2
import Mathlib

namespace W0_429871

open OMA.S_mo_429871_c2

lemma self_mem_nbhd (x : ℤ × ℤ) : x ∈ nbhd x := by
  simp [nbhd]

lemma mem_step_iff (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    x ∈ step C ↔
      ((x ∈ C ∧ (liveNeighbours C x = 2 ∨ liveNeighbours C x = 3)) ∨
        (x ∉ C ∧ liveNeighbours C x = 3)) := by
  rw [step, Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    by_cases hx : x ∈ C
    · rw [if_pos hx] at h; exact Or.inl ⟨hx, h⟩
    · rw [if_neg hx] at h; exact Or.inr ⟨hx, h⟩
  · intro h
    have hbi : x ∈ C.biUnion nbhd := by
      rcases h with ⟨hx, -⟩ | ⟨-, h3⟩
      · exact Finset.mem_biUnion.mpr ⟨x, hx, self_mem_nbhd x⟩
      · have hpos : 0 < (C.filter
            (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1)).card := by
          rw [← liveNeighbours, h3]; norm_num
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hy
        refine Finset.mem_biUnion.mpr ⟨y, hy.1, ?_⟩
        have h1 := hy.2.2.1
        have h2 := hy.2.2.2
        simp only [abs_le] at h1 h2
        simp only [nbhd, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        omega
    refine ⟨hbi, ?_⟩
    rcases h with ⟨hx, h23⟩ | ⟨hx, h3⟩
    · rw [if_pos hx]; exact h23
    · rw [if_neg hx]; exact h3

lemma small_dies (C : Finset (ℤ × ℤ)) (hC : C.card ≤ 2) : step C = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_step_iff] at hx
  rcases hx with ⟨hxC, h23⟩ | ⟨hxC, h3⟩
  · have hsub : C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1) ⊆ C.erase x := by
      intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
    have hcard : liveNeighbours C x ≤ (C.erase x).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hxC] at hcard
    omega
  · have hsub : C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1) ⊆ C :=
      Finset.filter_subset _ _
    have hcard : liveNeighbours C x ≤ C.card := Finset.card_le_card hsub
    omega

lemma step_empty : step (∅ : Finset (ℤ × ℤ)) = ∅ := small_dies ∅ (by simp)

lemma iterate_empty : ∀ i : ℕ, step^[i] (∅ : Finset (ℤ × ℤ)) = ∅ := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, step_empty]

/-- The blinker turned by a quarter: the vertical phase. -/
def vblinker : Finset (ℤ × ℤ) := {(1, -1), (1, 0), (1, 1)}

lemma step_blinker : step blinker = vblinker := by decide

lemma step_vblinker : step vblinker = blinker := by decide

lemma phase : ∀ i : ℕ, step^[i] blinker = blinker ∨ step^[i] blinker = vblinker := by
  intro i
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h, step_blinker]; exact Or.inr rfl
    · rw [h, step_vblinker]; exact Or.inl rfl

end W0_429871

theorem OMA.solution : type_of% @OMA.S_mo_429871_c2.main := by
  have halive : ∀ i : ℕ, ((1, 0) : ℤ × ℤ) ∈ OMA.S_mo_429871_c2.step^[i]
      OMA.S_mo_429871_c2.blinker := by
    intro i
    rcases W0_429871.phase i with h | h <;> rw [h] <;> decide
  refine ⟨W0_429871.mem_step_iff, ?_, ?_, halive, ?_⟩
  · intro C' hcard B
    refine ⟨1, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hC' : C'.card ≤ 2 := by
      simpa using hcard
    have hzero : OMA.S_mo_429871_c2.step^[j + 1] C' = ∅ := by
      rw [Function.iterate_succ_apply]
      have : OMA.S_mo_429871_c2.step C' = ∅ := W0_429871.small_dies C' hC'
      rw [this, W0_429871.iterate_empty]
    rw [hzero, W0_429871.iterate_empty]
  · rw [W0_429871.step_blinker, W0_429871.step_vblinker]
  · intro hrob
    have hcard : (((∅ : Finset (ℤ × ℤ)) \ OMA.S_mo_429871_c2.blinker) ∪
        (OMA.S_mo_429871_c2.blinker \ ∅)).card ≤ 3 := by decide
    obtain ⟨N, hN⟩ := hrob OMA.S_mo_429871_c2.blinker hcard {(1, 0)}
    have h := hN N le_rfl
    rw [W0_429871.iterate_empty] at h
    have hmem : ((1, 0) : ℤ × ℤ) ∈ OMA.S_mo_429871_c2.step^[N] OMA.S_mo_429871_c2.blinker ∩
        {(1, 0)} := Finset.mem_inter.mpr ⟨halive N, by decide⟩
    rw [h] at hmem
    simp at hmem
