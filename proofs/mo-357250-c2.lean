import OMAStatements.S_mo_357250_c2

namespace OMA.S_mo_357250_c2

variable {n : ℕ} [NeZero n]

private theorem step_mem (A B : Circle n) : B ∈ neighbors A ↔ Flip A B := by
  simp only [neighbors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨h, g⟩, rfl⟩
    exact ⟨i, h, g, fun _ => rfl⟩
  · rintro ⟨i, h, g, e⟩
    exact ⟨i, ⟨h, g⟩, (funext e).symm⟩

omit [NeZero n] in
private theorem reverse_step {A B : Circle n} (h : Flip A B) : Flip B A := by
  obtain ⟨i, p, q, e⟩ := h
  refine ⟨i, ?_, ?_, fun j => ?_⟩
  · simp [e, p]
  · simp [e, q]
  · rw [e j]
    split <;> simp

omit [NeZero n] in
private theorem reverse_path {A B : Circle n} (h : Relation.ReflTransGen Flip A B) :
    Relation.ReflTransGen Flip B A := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (reverse_step step)

private theorem grow (S : Finset (Circle n)) : S ⊆ expand S :=
  Finset.subset_union_left

private theorem complete_search (k : ℕ) (S : Finset (Circle n))
    (bound : 2 ^ n < S.card + k) :
    S ⊆ search k S ∧ expand (search k S) = search k S := by
  induction k generalizing S with
  | zero =>
    have h := Finset.card_le_univ S
    simp [Circle, ZMod.card] at h
    omega
  | succ k ih =>
    rw [search]
    split
    · rename_i e
      exact ⟨Finset.Subset.refl _, e⟩
    · rename_i e
      have lt := Finset.card_lt_card (show S ⊂ expand S from
        ⟨grow S, fun sub => e (Finset.Subset.antisymm sub (grow S))⟩)
      obtain ⟨sub, fixed⟩ := ih (expand S) (by omega)
      exact ⟨Finset.Subset.trans (grow S) sub, fixed⟩

private theorem sound_search (A : Circle n) (k : ℕ) (S : Finset (Circle n))
    (h : ∀ B ∈ S, Relation.ReflTransGen Flip A B) :
    ∀ B ∈ search k S, Relation.ReflTransGen Flip A B := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    rw [search]
    split
    · exact h
    · apply ih
      intro B hb
      rcases Finset.mem_union.mp hb with old | new
      · exact h B old
      obtain ⟨C, hc, edge⟩ := Finset.mem_biUnion.mp new
      exact (h C hc).tail ((step_mem C B).mp edge)

private theorem classify (A B : Circle n) :
    B ∈ classOf A ↔ Relation.ReflTransGen Flip A B := by
  constructor
  · apply sound_search
    intro C hc
    rw [Finset.mem_singleton.mp hc]
  · obtain ⟨sub, fixed⟩ := complete_search (2 ^ n) {A} (by simp)
    intro path
    induction path with
    | refl => exact sub (Finset.mem_singleton_self _)
    | @tail C D _ edge ih =>
      change D ∈ search (2 ^ n) {A}
      rw [← fixed]
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨C, ih, (step_mem C D).mpr edge⟩))

end OMA.S_mo_357250_c2

open OMA.S_mo_357250_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_357250_c2.main := by
  intro n inst _ A B
  refine ⟨classify A B, ?_, ?_⟩
  · intro e
    apply (classify A B).mp
    rw [e]
    exact (classify B B).mpr .refl
  · intro h
    ext C
    rw [classify, classify]
    exact ⟨fun p => (reverse_path h).trans p, fun p => h.trans p⟩
