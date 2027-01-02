import OMAReductions.R_arxiv_2507_10266_R1_H2_R2

-- Step arxiv-2507.10266.R1.H2.R2.H1
-- Credit: @ihor-sokoliuk
-- The single missing arc argument extends the small-order proof from
-- https://github.com/lefttosolve2/open-math-agents/pull/162760

/-! A set of size Δ+1 has two disjoint pairs each missing an arc.
Otherwise the missing pairs lie in a star or in a triangle. These give
the forbidden biclique and forbidden join respectively. -/

section

open OMA.S_arxiv_2507_10266

variable {n Δ : ℕ} (D : Digraph n)

/-- Any monochromatic arc must run from a representative to a
nonrepresentative, so two consecutive arcs cannot be monochromatic. -/
lemma colourVia (hk : 2 ≤ Δ) (S T : Finset (Fin n)) (r : Fin n → Fin n)
    (size : T.card ≤ Δ-1) (mem : ∀ x ∈ S, r x ∈ T)
    (orient : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y → r x = r y → x ∈ T ∧ y ∉ T) :
    ∃ f : Fin n → Fin (Δ-1), ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n,
      IsCycle D e → (∀ i, e i ∈ S) → ∃ i j, f (e i) ≠ f (e j) := by
  refine ⟨fun x => if h : r x ∈ T then Fin.castLE size (T.equivFin ⟨_, h⟩) else ⟨0, by omega⟩,
    fun m hm e cyc hs => ?_⟩
  by_contra! mono
  have step (i) := orient _ (hs i) _ (hs (next i))
    (e.injective.ne (OMA.R_arxiv_2507_10266_R1.next_ne_self hm i).symm) (cyc i)
    (by simpa [mem, hs] using mono i (next i))
  exact (step ⟨0, by omega⟩).2 (step _).1

lemma missingArc (free : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (T : Finset (Fin n)) (size : Δ ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ D x y := by
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin Δ) (by simpa)
  by_contra! h
  exact free e fun i j ne => h _ (he ⟨i, rfl⟩) _ (he ⟨j, rfl⟩) (e.injective.ne ne)

theorem OMA.solution : OMA.R_arxiv_2507_10266_R1_H2_R2.H1 := by
  intro n Δ D hk free join S size
  have col := colourVia D hk S
  by_cases small : S.card ≤ Δ-1
  · exact col S id small (fun _ h => h) fun _ _ _ _ ne _ eq => (ne eq).elim
  by_cases h : S.card = Δ
  · obtain ⟨a, ha, b, hb, ab, nab⟩ := missingArc D free S h.ge
    exact col (S.erase a) (fun x => if x = a then b else x)
      (by rw [Finset.card_erase_of_mem ha, h]) (fun _ _ => by grind) fun _ _ _ _ _ _ _ => by grind
  by_cases hit : ∀ a b c d, ¬ D a b → ¬ D c d → a ∈ S → b ∈ S → c ∈ S → d ∈ S → a ≠ b → c ≠ d →
      a = c ∨ a = d ∨ b = c ∨ b = d
  · obtain ⟨a, ha, b, hb, ab, nab⟩ := missingArc D free S (by omega)
    obtain ⟨p, hp, q, hq, pq, npq⟩ := missingArc D free (S.erase a) (by simp [ha]; omega)
    obtain ⟨r, hr, s, hs, rs, nrs⟩ := missingArc D free (S.erase b) (by simp [hb]; omega)
    rw [Finset.mem_erase] at hp hq hr hs
    have sub : {a,p,q} ⊆ S := by simp [Finset.insert_subset_iff, ha, hp, hq]
    have three : Finset.card {a,p,q} = 3 := by simp [hp.1.symm, hq.1.symm, pq]
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (Δ-2)) (s := S \ {a,p,q})
      (by rw [Finset.card_sdiff_of_subset sub]; simp; omega)
    obtain ⟨t, ht⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 3) (s := {a,p,q})
      (by simp [three])
    have all : ∀ y ∈ S \ {a,p,q}, ∀ x ∈ S, y ≠ x → D y x ∧ D x y := fun y hy x hx ne => by simp at hy; grind
    refine (join e t (fun i j ne => (all _ (he ⟨i, rfl⟩) _ (Finset.sdiff_subset (he ⟨j, rfl⟩))
      (e.injective.ne ne)).1) fun i j => ?_).elim
    have : e i ≠ t j := fun h => (Finset.mem_sdiff.1 (he ⟨i, rfl⟩)).2 (h ▸ ht ⟨j, rfl⟩)
    exact ⟨this, all _ (he ⟨i, rfl⟩) _ (sub (ht ⟨j, rfl⟩)) this⟩
  · push Not at hit
    obtain ⟨a, b, c, d, nab, ncd, ha, hb, hc, hd, ab, cd, ac, ad, bc, bd⟩ := hit
    exact col ((S.erase a).erase c) (fun x => if x = a then b else if x = c then d else x)
      (by grind) (fun _ _ => by grind) fun _ _ _ _ _ _ _ => by grind

end
