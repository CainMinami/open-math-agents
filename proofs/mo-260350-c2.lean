import OMAStatements.S_mo_260350_c2

namespace OMA.S_mo_260350_c2

variable {p : ℕ}

private def Free (k : ℕ) (S : Finset (ZMod p)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ multiples k x

private theorem free_iff (k : ℕ) (S : Finset (ZMod p)) :
    Free k S ↔ ¬ HasPair k S := by
  constructor
  · rintro h ⟨x,hx,y,hy,ne,j,hj,hk,e⟩
    exact h x hx y hy ne (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj,hk⟩, e.symm⟩)
  · intro h x hx y hy ne hm
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hm
    exact h ⟨x,hx,y,hy,ne,j,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2,e.symm⟩

private theorem optimum (k : ℕ) (l : List (ZMod p)) (A : Finset (ZMod p))
    (cover : ∀ a ∈ A, a ∈ l) :
    (∀ S ⊆ A, Free k S → S.card ≤ count k l A) ∧
    (∃ S ⊆ A, Free k S ∧ S.card = count k l A) := by
  induction l generalizing A with
  | nil =>
    have e : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
      simpa using cover a ha
    subst A
    simp [count, Free]
  | cons x xs ih =>
    rw [count]
    have tail : ∀ a ∈ A.erase x, a ∈ xs := by
      intro a ha
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp ha
      exact (List.mem_cons.mp (cover a h)).resolve_left ne
    split
    next hx =>
      have sub : remaining k x A ⊆ A.erase x := Finset.filter_subset _ _
      obtain ⟨u, B, hb, fb, eb⟩ := ih _ tail
      obtain ⟨v, C, hc, fc, ec⟩ := ih (remaining k x A) (fun a ha => tail a (sub ha))
      constructor
      · intro S hs fs
        by_cases h : x ∈ S
        · apply le_max_of_le_right
          have r : S.erase x ⊆ remaining k x A := by
            intro y hy
            obtain ⟨ne,m⟩ := Finset.mem_erase.mp hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,hs m⟩,
              fs x h y m ne.symm, fs y m x h ne⟩
          have f : Free k (S.erase x) := fun a ha b h' =>
            fs a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase h')
          exact (Finset.card_erase_add_one h).symm.le.trans (Nat.add_le_add_right (v _ r f) 1)
        · apply le_max_of_le_left
          exact u S (fun y hy => Finset.mem_erase.mpr ⟨by rintro rfl; exact h hy, hs hy⟩) fs
      · by_cases d : count k xs (remaining k x A) + 1 ≤ count k xs (A.erase x)
        · rw [max_eq_left d]
          exact ⟨B, fun _ m => Finset.mem_of_mem_erase (hb m), fb, eb⟩
        · rw [max_eq_right (le_of_not_ge d)]
          have n : x ∉ C := fun m => (Finset.mem_erase.mp (sub (hc m))).1 rfl
          refine ⟨insert x C, Finset.insert_subset hx (fun _ m =>
            Finset.mem_of_mem_erase (sub (hc m))), ?_, by rw [Finset.card_insert_of_notMem n, ec]⟩
          intro a ha b h' ne
          rcases Finset.mem_insert.mp ha with rfl | ma
          · rcases Finset.mem_insert.mp h' with e | mb
            · exact (ne e.symm).elim
            · exact (Finset.mem_filter.mp (hc mb)).2.1
          · rcases Finset.mem_insert.mp h' with rfl | mb
            · exact (Finset.mem_filter.mp (hc ma)).2.2
            · exact fc a ma b mb ne
    next hx =>
      exact ih A fun a ha => tail a (Finset.mem_erase.mpr ⟨by rintro rfl; exact hx ha, ha⟩)

end OMA.S_mo_260350_c2

open OMA.S_mo_260350_c2

theorem OMA.solution : type_of% @OMA.S_mo_260350_c2.main := by
  intro p k inst _ _ _
  obtain ⟨bound,S,hs,fs,e⟩ := optimum k
    ((List.range p).map fun (i : ℕ) => (i : ZMod p)) (Finset.univ.erase 0)
    (fun a _ => List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩)
  constructor
  · intro T ht h
    by_contra hn
    have sub : T ⊆ Finset.univ.erase 0 := fun a ha =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact ht ha, Finset.mem_univ _⟩
    exact (Nat.not_succ_le_self _) (h.trans (bound T sub ((free_iff k T).mpr hn)))
  · exact ⟨S, fun m => (Finset.mem_erase.mp (hs m)).1 rfl,
      congrArg (· + 1) e, (free_iff k S).mp fs⟩
