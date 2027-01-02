import OMAStatements.S_arxiv_2408_09059_c2

namespace OMA.P_arxiv_2408_09059_c2

open OMA.S_arxiv_2408_09059_c2

private lemma exists_bColouring_edgeCard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    ∃ col : Sym2 V → Fin G.edgeFinset.card, IsBColouring G col := by
  classical
  have hpos : 0 < G.edgeFinset.card := hne.card_pos
  let equiv : G.edgeFinset ≃ Fin G.edgeFinset.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let col : Sym2 V → Fin G.edgeFinset.card := fun e =>
    if h : e ∈ G.edgeFinset then equiv ⟨e, h⟩ else ⟨0, hpos⟩
  have hinj : ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, col e₁ = col e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hcol
    have h1 : e₁ ∈ G.edgeFinset := G.mem_edgeFinset.mpr he₁
    have h2 : e₂ ∈ G.edgeFinset := G.mem_edgeFinset.mpr he₂
    simp only [col, dif_pos h1, dif_pos h2] at hcol
    exact congrArg Subtype.val (equiv.injective hcol)
  refine ⟨col, ?_, ?_⟩
  · intro e he f hf hne' _ hcol
    exact hne' (hinj e he f hf hcol)
  · intro a b c d hab hbc hcd hda hac hbd
    have hne1 : s(a, b) ≠ s(b, c) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hab h1
      · exact hac h1
    have hne2 : s(a, b) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac h1
      · exact G.loopless.irrefl a (h1 ▸ hda)
    have hne3 : s(a, b) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact G.loopless.irrefl a (h1 ▸ hda)
      · exact hbd h2
    have hne4 : s(b, c) ≠ s(c, d) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hbc h1
      · exact hbd h1
    have hne5 : s(b, c) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbd h1
      · exact G.loopless.irrefl b (h1 ▸ hab)
    have hne6 : s(c, d) ≠ s(d, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj hcd h1
      · exact hac h1.symm
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨fun h => hne1 (hinj _ hab _ hbc h), fun h => hne2 (hinj _ hab _ hcd h),
      fun h => hne3 (hinj _ hab _ hda h)⟩,
      ⟨fun h => hne4 (hinj _ hbc _ hcd h), fun h => hne5 (hinj _ hbc _ hda h)⟩,
      fun h => hne6 (hinj _ hcd _ hda h), not_false⟩

private lemma qB_le_edgeCard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    qB G ≤ G.edgeFinset.card :=
  Nat.sInf_le (exists_bColouring_edgeCard G hne)

private lemma qB_eq_edgeCard_of_inj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty)
    (hinj : ∀ (k : ℕ) (col : Sym2 V → Fin k), IsBColouring G col →
      Set.InjOn col G.edgeSet) :
    qB G = G.edgeFinset.card := by
  apply le_antisymm (qB_le_edgeCard G hne)
  refine le_csInf ⟨G.edgeFinset.card, exists_bColouring_edgeCard G hne⟩ ?_
  rintro k ⟨col, hcol⟩
  have h1 : Set.InjOn col (G.edgeFinset : Set (Sym2 V)) := by
    rw [G.coe_edgeFinset]
    exact hinj k col hcol
  have hcard := Finset.card_le_card_of_injOn col (fun _ _ => Finset.mem_univ _) h1
  simpa using hcard

private lemma qB_completeBipartite (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    qB (completeBipartiteGraph (Fin m) (Fin n)) = m * n := by
  classical
  let G := completeBipartiteGraph (Fin m) (Fin n)
  have hedge : G.edgeFinset.card = m * n := by
    have hbij : (Finset.univ : Finset (Fin m × Fin n)).card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p _
        rw [G.mem_edgeFinset]; simp [G, SimpleGraph.mem_edgeSet]
      · intro p₁ _ p₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact False.elim (Sum.inl_ne_inr h1)
      · intro e he
        have hmem : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
        induction e using Sym2.ind with
        | _ u v =>
          cases u with
          | inl i =>
            cases v with
            | inl i' => exact False.elim (by simp [G, SimpleGraph.mem_edgeSet] at hmem)
            | inr j => exact ⟨(i, j), Finset.mem_univ _, rfl⟩
          | inr j =>
            cases v with
            | inl i => exact ⟨(i, j), Finset.mem_univ _, Sym2.eq_swap⟩
            | inr j' => exact False.elim (by simp [G, SimpleGraph.mem_edgeSet] at hmem)
    rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by rw [hedge]; nlinarith)
  rw [← hedge]
  refine qB_eq_edgeCard_of_inj G hne fun k col hcol e₁ he₁ e₂ he₂ hce => ?_
  by_contra hne'
  have h1 : ∃ i₁ j₁, e₁ = s(Sum.inl i₁, Sum.inr j₁) := by
    induction e₁ using Sym2.ind with
    | _ u v =>
      cases u with
      | inl i =>
        cases v with
        | inl i' => exact False.elim (by simp [G, SimpleGraph.mem_edgeSet] at he₁)
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases v with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr j' => exact False.elim (by simp [G, SimpleGraph.mem_edgeSet] at he₁)
  have h2 : ∃ i₂ j₂, e₂ = s(Sum.inl i₂, Sum.inr j₂) := by
    induction e₂ using Sym2.ind with
    | _ u v =>
      cases u with
      | inl i =>
        cases v with
        | inl i' => exact False.elim (by simp [G, SimpleGraph.mem_edgeSet] at he₂)
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases v with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr j' => exact False.elim (by simp [G, SimpleGraph.mem_edgeSet] at he₂)
  rcases h1 with ⟨i₁, j₁, rfl⟩
  rcases h2 with ⟨i₂, j₂, rfl⟩
  by_cases hi : i₁ = i₂
  · subst hi
    exact hcol.1 _ he₁ _ he₂ hne' ⟨Sum.inl i₁, by simp, by simp⟩ hce
  · by_cases hj : j₁ = j₂
    · subst hj
      exact hcol.1 _ he₁ _ he₂ hne' ⟨Sum.inr j₁, by simp, by simp⟩ hce
    · have hnodup := hcol.2 (Sum.inl i₁) (Sum.inr j₁) (Sum.inl i₂) (Sum.inr j₂)
        (by simp [G]) (by simp [G]) (by simp [G]) (by simp [G])
        (by simp [hi]) (by simp [hj])
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hnodup
      exact hnodup.1.2.1 hce

private lemma qB_complete (n : ℕ) (hn : 4 ≤ n) :
    qB (⊤ : SimpleGraph (Fin n)) = n.choose 2 := by
  classical
  have hedge : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hne : (⊤ : SimpleGraph (Fin n)).edgeFinset.Nonempty := by
    rw [Finset.card_pos.symm, hedge]
    have : 6 = (4 : ℕ).choose 2 := by decide
    have hle : (4 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
    omega
  rw [← hedge]
  refine qB_eq_edgeCard_of_inj (⊤ : SimpleGraph (Fin n)) hne fun k col hcol e₁ he₁ e₂ he₂ hce => ?_
  by_contra hne'
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := by simpa [SimpleGraph.mem_edgeSet] using he₁
      have hcd : c ≠ d := by simpa [SimpleGraph.mem_edgeSet] using he₂
      by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
      · rcases hshare with rfl | rfl | rfl | rfl
        · exact hcol.1 _ he₁ _ he₂ hne' ⟨a, by simp, by simp⟩ hce
        · exact hcol.1 _ he₁ _ he₂ hne' ⟨a, by simp, by simp⟩ hce
        · exact hcol.1 _ he₁ _ he₂ hne' ⟨b, by simp, by simp⟩ hce
        · exact hcol.1 _ he₁ _ he₂ hne' ⟨b, by simp, by simp⟩ hce
      · push Not at hshare
        rcases hshare with ⟨hac, had, hbc, hbd⟩
        have hnodup := hcol.2 a b c d hab hbc hcd had.symm hac hbd
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnodup
        exact hnodup.1.2.1 hce

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → qB G ≤ G.edgeFinset.card) ∧
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      qB (completeBipartiteGraph (Fin m) (Fin n)) = m * n) ∧
    (∀ n : ℕ, 4 ≤ n →
      qB (⊤ : SimpleGraph (Fin n)) = n.choose 2) :=
  ⟨fun _ _ _ G _ hne => qB_le_edgeCard G hne, qB_completeBipartite, qB_complete⟩

end OMA.P_arxiv_2408_09059_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09059_c2.main :=
  OMA.P_arxiv_2408_09059_c2.main
