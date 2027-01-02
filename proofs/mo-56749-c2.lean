import OMAStatements.S_mo_56749_c2

open scoped Pointwise
open OMA.S_mo_56749_c2

private def shift (A : Finset ℤ) (t : ℤ) := A.image (fun x => x + t)

private theorem size_shift (A : Finset ℤ) (t : ℤ) : (shift A t).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

private theorem sum_shift (A B : Finset ℤ) (t u : ℤ) :
    shift A t + shift B u = shift (A + B) (t + u) := by
  ext x
  simp only [shift, Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a+b, ⟨a, ha, b, hb, rfl⟩, by omega⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by omega⟩


private theorem diff_shift (A : Finset ℤ) (t : ℤ) :
    shift A t - shift A t = A - A := by
  ext x
  simp only [shift, Finset.mem_sub, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, by omega⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_56749_c2.main := by
  constructor
  · intro S A
    constructor
    · rintro ⟨B, hB, rfl⟩
      have h : B ⊆ partners (A + B) A :=
        fun b hb a ha => Set.mem_add.mpr ⟨a, ha, b, hb, rfl⟩
      refine ⟨hB.mono h, ?_⟩
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
      exact Set.mem_add.mpr ⟨a, ha, b, h hb, rfl⟩
    · rintro ⟨hp, hs⟩
      refine ⟨_, hp, Set.Subset.antisymm ?_ hs⟩
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
      exact hb a ha
  intro S e m n hm hn
  simp only [sumTest, tripleTest, diffTest, decide_eq_true_eq, Finset.mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨A, _, B, _, h⟩
      exact ⟨A, B, h⟩
    rintro ⟨A, B, hA, hB, h⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hm.trans_le hA)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (hn.trans_le hB)
    refine ⟨shift A (-a), ?_, shift B a, ?_, by rwa [size_shift], by rwa [size_shift], ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sub.mpr ⟨_, h.1 (Finset.add_mem_add hy hb),
        _, h.1 (Finset.add_mem_add ha hb), by omega⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [add_comm]
      exact h.1 (Finset.add_mem_add ha hy)
    · rw [sum_shift, neg_add_cancel]
      simpa [shift] using h
  · constructor
    · rintro ⟨A, _, h⟩
      exact ⟨A, h⟩
    rintro ⟨A, hA, h⟩
    refine ⟨A, ?_, hA, h⟩
    intro a ha
    exact Finset.mem_image.mpr ⟨_, h.1 (Finset.add_mem_add
      (Finset.add_mem_add ha ha) ha), by omega⟩
  · constructor
    · rintro ⟨A, _, h⟩
      exact ⟨A, h⟩
    rintro ⟨A, hA, h⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hm.trans_le hA)
    refine ⟨shift A (-a), ?_, by rwa [size_shift], ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      apply h.1
      exact Finset.mem_sub.mpr ⟨_, Finset.add_mem_add hy ha,
        _, Finset.add_mem_add ha ha, by omega⟩
    · rwa [sum_shift, diff_shift]
