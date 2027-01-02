import OMAStatements.S_arxiv_2607_14837_c2
import Mathlib

namespace Lane5Kf0DColor

open OMA.S_arxiv_2607_14837_c2

theorem greedy {α : Type} [DecidableEq α] (E : Finset α) (R : α → α → Prop)
    (hsymm : ∀ x y, R x y → R y x) (D k : ℕ) (hk : D < k)
    (hdeg : ∀ e ∈ E, ∃ T : Finset α, T.card ≤ D ∧ ∀ f ∈ E, f ≠ e → R e f → f ∈ T) :
    ∃ c : α → Fin k, ∀ e ∈ E, ∀ f ∈ E, e ≠ f → R e f → c e ≠ c f := by
  classical
  suffices H : ∀ s : Finset α, s ⊆ E →
      ∃ c : α → Fin k, ∀ e ∈ s, ∀ f ∈ s, e ≠ f → R e f → c e ≠ c f from H E le_rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | insert a s ha ih =>
    intro hsub
    obtain ⟨c, hc⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have haE : a ∈ E := hsub (Finset.mem_insert_self a s)
    obtain ⟨T, hT, hTmem⟩ := hdeg a haE
    let F : Finset (Fin k) := (s.filter (fun f => R a f)).image c
    have hsubT : s.filter (fun f => R a f) ⊆ T := by
      intro f hf
      rw [Finset.mem_filter] at hf
      exact hTmem f (hsub (Finset.mem_insert_of_mem hf.1)) (fun h => ha (h ▸ hf.1)) hf.2
    have hF : F.card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc F.card ≤ (s.filter (fun f => R a f)).card := Finset.card_image_le
        _ ≤ T.card := Finset.card_le_card hsubT
        _ < k := by omega
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hF
    have hxF : ∀ f ∈ s, R a f → x ≠ c f := by
      intro f hf hR h
      apply hx
      rw [h]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hf, hR⟩)
    refine ⟨Function.update c a x, ?_⟩
    intro e he f hf hef hR
    rw [Finset.mem_insert] at he hf
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · exact absurd rfl hef
    · have hfa : f ≠ e := fun h => ha (h ▸ hf)
      rw [Function.update_self, Function.update_of_ne hfa]
      exact hxF f hf hR
    · have hea : e ≠ f := fun h => ha (h ▸ he)
      rw [Function.update_self, Function.update_of_ne hea]
      exact fun h => hxF e he (hsymm _ _ hR) h.symm
    · have hea : e ≠ a := fun h => ha (h ▸ he)
      have hfa : f ≠ a := fun h => ha (h ▸ hf)
      rw [Function.update_of_ne hea, Function.update_of_ne hfa]
      exact hc e he f hf hef hR

theorem part1 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hkf : KiteFree G) :
    ∃ c : Sym2 (Fin n) → Fin (2 * Δ - 1), IsDColoring G c := by
  obtain ⟨c, hc⟩ := greedy G.edgeFinset (fun e f => ∃ x, x ∈ e ∧ x ∈ f)
    (fun e f ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩) (2 * Δ - 2) (2 * Δ - 1) (by omega) (by
      intro e he
      induction e using Sym2.ind with
      | h u v =>
        have he' : s(u, v) ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
        have hu : s(u, v) ∈ G.incidenceFinset u := by
          rw [SimpleGraph.mem_incidenceFinset]; exact ⟨he', by simp⟩
        have hv : s(u, v) ∈ G.incidenceFinset v := by
          rw [SimpleGraph.mem_incidenceFinset]; exact ⟨he', by simp⟩
        refine ⟨(G.incidenceFinset u).erase s(u, v) ∪ (G.incidenceFinset v).erase s(u, v), ?_, ?_⟩
        · calc _ ≤ ((G.incidenceFinset u).erase s(u, v)).card
                + ((G.incidenceFinset v).erase s(u, v)).card := Finset.card_union_le _ _
            _ = (G.degree u - 1) + (G.degree v - 1) := by
                rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hv,
                  SimpleGraph.card_incidenceFinset_eq_degree,
                  SimpleGraph.card_incidenceFinset_eq_degree]
            _ ≤ 2 * Δ - 2 := by have := hdeg u; have := hdeg v; omega
        · intro f hf hfe hR
          obtain ⟨x, hx1, hx2⟩ := hR
          have hf' : f ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hf
          rw [Sym2.mem_iff] at hx1
          rw [Finset.mem_union]
          rcases hx1 with rfl | rfl
          · left
            rw [Finset.mem_erase, SimpleGraph.mem_incidenceFinset]
            exact ⟨hfe, hf', hx2⟩
          · right
            rw [Finset.mem_erase, SimpleGraph.mem_incidenceFinset]
            exact ⟨hfe, hf', hx2⟩)
  refine ⟨c, ?_⟩
  intro e he f hf hef h
  rcases h with h | h
  · exact hc e (SimpleGraph.mem_edgeFinset.mpr he) f (SimpleGraph.mem_edgeFinset.mpr hf) hef h
  · obtain ⟨a, b, c', d, hcd, h1, h2, h3, h4, h5, -, -⟩ := h
    exact (hkf a b c' d hcd h1 h2 h3 h4 h5).elim

/-- The edges of the book graph, indexed by `Option (Fin k ⊕ Fin k)`. -/
def emap (k : ℕ) : Option (Fin k ⊕ Fin k) → Sym2 (Fin (k + 2))
  | none => s(0, 1)
  | some (Sum.inl a) => s(0, a.succ.succ)
  | some (Sum.inr a) => s(1, a.succ.succ)

theorem val_ss {k : ℕ} (a : Fin k) : (a.succ.succ : Fin (k + 2)).val = a.val + 2 := by
  simp [Fin.val_succ]

theorem adj_iff {k : ℕ} (x y : Fin (k + 2)) :
    (book k).Adj x y ↔ x.val ≠ y.val ∧ (x.val < 2 ∨ y.val < 2) := by
  change (x ≠ y ∧ (x.val < 2 ∨ y.val < 2)) ↔ _
  rw [Ne, Fin.ext_iff]

theorem emap_mem (k : ℕ) (i : Option (Fin k ⊕ Fin k)) : emap k i ∈ (book k).edgeSet := by
  rcases i with _ | a | a <;> simp only [emap, SimpleGraph.mem_edgeSet, adj_iff, val_ss,
    Fin.val_zero, Fin.val_one] <;> omega

theorem emap_conflict (k : ℕ) (i j : Option (Fin k ⊕ Fin k)) (hij : i ≠ j) :
    emap k i ≠ emap k j ∧
      ((∃ x, x ∈ emap k i ∧ x ∈ emap k j) ∨ InKite (book k) (emap k i) (emap k j)) := by
  have h01 : ((0 : Fin (k + 2)).val) = 0 := Fin.val_zero _
  have h11 : ((1 : Fin (k + 2)).val) = 1 := Fin.val_one _
  rcases i with _ | a | a <;> rcases j with _ | b | b
  · exact absurd rfl hij
  · refine ⟨?_, Or.inl ⟨0, by simp [emap], by simp [emap]⟩⟩
    simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega
  · refine ⟨?_, Or.inl ⟨1, by simp [emap], by simp [emap]⟩⟩
    simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega
  · refine ⟨?_, Or.inl ⟨0, by simp [emap], by simp [emap]⟩⟩
    simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega
  · have hab : a ≠ b := fun h => hij (h ▸ rfl)
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    refine ⟨?_, Or.inl ⟨0, by simp [emap], by simp [emap]⟩⟩
    simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega
  · refine ⟨?_, ?_⟩
    · simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega
    · by_cases hab : a = b
      · subst hab
        exact Or.inl ⟨a.succ.succ, by simp [emap], by simp [emap]⟩
      · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        refine Or.inr ⟨0, 1, a.succ.succ, b.succ.succ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Ne, Fin.ext_iff, val_ss, val_ss]; omega
        all_goals first
          | (rw [adj_iff, val_ss, h01]; omega)
          | (rw [adj_iff, val_ss, h11]; omega)
          | (rw [adj_iff, h01, h11]; omega)
          | (simp [kiteEdges, emap])
  · refine ⟨?_, Or.inl ⟨1, by simp [emap], by simp [emap]⟩⟩
    simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega
  · refine ⟨?_, ?_⟩
    · simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega
    · by_cases hab : a = b
      · subst hab
        exact Or.inl ⟨a.succ.succ, by simp [emap], by simp [emap]⟩
      · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
        refine Or.inr ⟨0, 1, b.succ.succ, a.succ.succ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Ne, Fin.ext_iff, val_ss, val_ss]; omega
        all_goals first
          | (rw [adj_iff, val_ss, h01]; omega)
          | (rw [adj_iff, val_ss, h11]; omega)
          | (rw [adj_iff, h01, h11]; omega)
          | (simp [kiteEdges, emap])
  · have hab : a ≠ b := fun h => hij (h ▸ rfl)
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    refine ⟨?_, Or.inl ⟨1, by simp [emap], by simp [emap]⟩⟩
    simp only [emap, Ne, Sym2.eq_iff, Fin.ext_iff, val_ss, h01, h11]; omega

theorem part2 (k : ℕ) :
    (∀ v, ((book k).neighborSet v).ncard ≤ k + 1) ∧ ((book k).neighborSet 0).ncard = k + 1 ∧
      ∀ c : Sym2 (Fin (k + 2)) → Fin (2 * k), ¬ IsDColoring (book k) c := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hsub : (book k).neighborSet v ⊆ ((Finset.univ.erase v : Finset (Fin (k + 2))) : Set _) := by
      intro w hw
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      exact fun h => ((adj_iff v w).mp hw).1 (congrArg Fin.val h.symm)
    calc _ ≤ ((Finset.univ.erase v : Finset (Fin (k + 2))) : Set _).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = k + 1 := by
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]; rfl
  · have heq : (book k).neighborSet 0 = ((Finset.univ.erase 0 : Finset (Fin (k + 2))) : Set _) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff,
        Set.mem_univ, Set.mem_singleton_iff, true_and, adj_iff, Fin.val_zero]
      rw [Ne, Fin.ext_iff, Fin.val_zero]
      omega
    rw [heq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; rfl
  · intro c hc
    have hinj : Function.Injective (fun i => c (emap k i)) := by
      intro i j hij
      by_contra hne
      obtain ⟨h1, h2⟩ := emap_conflict k i j hne
      exact hc _ (emap_mem k i) _ (emap_mem k j) h1 h2 hij
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at this
    omega

end Lane5Kf0DColor

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837_c2.main :=
  ⟨fun n G _ Δ hΔ hdeg hkf => Lane5Kf0DColor.part1 n G Δ hΔ hdeg hkf, Lane5Kf0DColor.part2⟩
