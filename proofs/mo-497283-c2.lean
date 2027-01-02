import OMAStatements.S_mo_497283_c2
open OMA.S_mo_497283_c2 Finset Polynomial

private theorem memPl {B S s : Board} :
    s ∈ placements B S ↔ s ⊆ S ∧ legal B s := by
  simp [placements]

theorem OMA.solution : type_of% @OMA.S_mo_497283_c2.main := by
  intro B
  constructor
  · have h : placements B ∅ = {∅} := by
      ext s
      rw [memPl, mem_singleton, subset_empty]
      exact ⟨And.left, fun e => ⟨e, by subst s; simp [legal]⟩⟩
    simp [rook, h]
  intro S _ p hp
  have withoutP : (placements B S).filter (fun s => p ∉ s) =
      placements B (S.erase p) := by
    ext s
    rw [mem_filter, memPl, memPl]
    constructor
    · rintro ⟨⟨hs, hl⟩, hn⟩
      exact ⟨fun q hq => mem_erase.mpr ⟨fun e => hn (e ▸ hq), hs hq⟩, hl⟩
    · rintro ⟨hs, hl⟩
      exact ⟨⟨fun _ h => (mem_erase.mp (hs h)).2, hl⟩,
        fun h => (mem_erase.mp (hs h)).1 rfl⟩
  unfold rook
  rw [← sum_filter_add_sum_filter_not (placements B S) (fun s => p ∈ s),
    withoutP, add_comm, mul_sum]
  congr 1
  refine sum_bij (fun s _ => s.erase p) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs, hps⟩ := mem_filter.mp hs
    obtain ⟨sub, hl⟩ := memPl.mp hs
    refine memPl.mpr ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨hne, h⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, sub h⟩,
        hl p hps q h hne.symm, hl q h p hps hne⟩
    · exact fun x hx y hy => hl x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
  · intro s hs t ht e
    exact (insert_erase (mem_filter.mp hs).2).symm.trans
      ((congrArg (fun u : Board => insert p u) e).trans (insert_erase (mem_filter.mp ht).2))
  · intro t ht
    obtain ⟨sub, hl⟩ := memPl.mp ht
    have hn : p ∉ t := fun h => (mem_erase.mp (mem_filter.mp (sub h)).1).1 rfl
    refine ⟨insert p t, ?_, erase_insert hn⟩
    refine mem_filter.mpr ⟨memPl.mpr ⟨?_, ?_⟩, mem_insert_self _ _⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | h
      · exact hp
      · exact (mem_erase.mp (mem_filter.mp (sub h)).1).2
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl | h <;> rcases mem_insert.mp hy with rfl | k
      · exact (ne rfl).elim
      · exact (mem_filter.mp (sub k)).2.1
      · exact (mem_filter.mp (sub h)).2.2
      · exact hl x h y k ne
  · intro s hs
    have e := card_erase_add_one (mem_filter.mp hs).2
    exact (congrArg (fun n : ℕ => (X : ℕ[X]) ^ n) e.symm).trans (pow_succ' _ _)
