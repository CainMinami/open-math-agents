import OMAStatements.S_mo_20098_c2

section
open OMA.S_mo_20098_c2 Finset
variable {n : ℕ}

lemma nested (w : Edge n → ℕ) {i j : ℕ} (h : i ≤ j) : level w j ⊆ level w i :=
  monotone_filter_right _ fun _ _ => h.trans

def weights (C : Finset (Hypergraph n)) (e : Edge n) : ℕ := #{G ∈ C | e ∈ G}

lemma recover {C : Finset (Hypergraph n)} (hc : (Flag C : Prop)) (G : Hypergraph n) :
    G ∈ C ↔ G.Nonempty ∧ ∃ k : ℕ, 0 < k ∧ level (weights C) k = G := by
  have key : ∀ M ∈ C, level (weights C) #{H ∈ C | M ⊆ H} = M := fun M hM => by
    ext e
    refine (mem_filter_univ e).trans ⟨fun h => by_contra fun he => h.not_gt (card_lt_card
      ⟨monotone_filter_right _ fun H hH h' => (hc.2.2 M hM H hH).resolve_right fun hs => he (hs h'),
        fun h' => he (mem_filter.1 (h' (mem_filter.2 ⟨hM, Subset.rfl⟩))).2⟩),
      fun he => card_le_card (monotone_filter_right _ fun _ _ hs => hs he)⟩
  refine ⟨fun hg => ⟨hc.2.1 G hg, _, card_pos.2 ⟨G, mem_filter.2 ⟨hg, Subset.rfl⟩⟩, key G hg⟩, ?_⟩
  rintro ⟨⟨e₀, he₀⟩, k, hk, rfl⟩
  obtain ⟨e, he, hm⟩ := exists_min_image _ (weights C) ⟨e₀, he₀⟩
  replace he := (mem_filter.1 he).2
  obtain ⟨M, hM⟩ := {H ∈ C | e ∈ H}.exists_minimal (card_pos.1 (hk.trans_le he))
  have ⟨hM1, hM2⟩ := mem_filter.1 hM.1
  have eq : weights C e = #{H ∈ C | M ⊆ H} := congrArg card (filter_congr fun H hh =>
    ⟨fun h => (hc.2.2 H hh M hM1).elim (hM.2 (mem_filter.2 ⟨hh, h⟩)) id, fun h => h hM2⟩)
  convert hM1
  rw [← key M hM1, ← eq]
  exact Subset.antisymm (fun f hf => mem_filter.2 ⟨mem_univ _, hm f hf⟩) (nested _ he)

lemma facetClutter (D : Hypergraph n) : Clutter (facets D) := fun _ he _ hf h =>
  h.antisymm ((mem_filter.1 he).2 _ (mem_filter.1 hf).1 h)

lemma genMem {G : Hypergraph n} {e : Edge n} : e ∈ generated G ↔ ∃ f ∈ G, e ⊆ f :=
  mem_filter_univ _

lemma genDown (G : Hypergraph n) : Downward (generated G) := fun _ he _ h =>
  let ⟨g, hg, he'⟩ := genMem.1 he
  genMem.2 ⟨g, hg, h.trans he'⟩

lemma clutterEq (G : Hypergraph n) : Clutter G ↔ facets (generated G) = G := by
  refine ⟨fun hc => ?_, fun h => h ▸ facetClutter _⟩
  ext e
  simp only [facets, mem_filter, genMem]
  exact ⟨fun ⟨⟨f, hf, hs⟩, hm⟩ => hs.antisymm (hm f ⟨f, hf, Subset.rfl⟩ hs) ▸ hf,
    fun he => ⟨⟨e, he, Subset.rfl⟩, fun f ⟨g, hg, hfg⟩ hs => hc e he g hg (hs.trans hfg) ▸ hfg⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_20098_c2.main := by
  intro n
  refine ⟨fun F => ⟨{C | Flag C ∧ ∀ G ∈ C, G ∈ F}, fun _ h => ⟨h.1.1, fun _ hs ht =>
      ⟨⟨ht, fun G hg => h.1.2.1 G (hs hg), fun G hg H hh => h.1.2.2 G (hs hg) H (hs hh)⟩,
        fun G hg => h.2 G (hs hg)⟩⟩⟩,
    fun F hd => ⟨fun _ => Iff.rfl, fun C => ⟨?_, ?_⟩,
      fun G hg C hs => ⟨And.left, fun hc => ⟨hc, fun H hh => hd G hg H (hs H hh)⟩⟩,
      fun C => ⟨?_, ?_⟩⟩,
    clutterEq, fun D => ⟨fun hd => ?_, fun h => h ▸ genDown _⟩,
    fun G h => ⟨fun e he f hf hs => ?_, fun hm v => ?_, fun hp => ⟨h, fun H hh hs e he => ?_⟩⟩⟩
  · rintro ⟨hc, hf⟩
    obtain ⟨G, hg⟩ := hc.1
    obtain ⟨hne, k, hk, rfl⟩ := (recover hc G).1 hg
    have hn := hne.mono (nested (weights C) hk)
    exact ⟨weights C, hn, hf _ ((recover hc _).2 ⟨hn, 1, one_pos, rfl⟩), recover hc⟩
  · rintro ⟨w, hn, hf, heq⟩
    refine ⟨⟨⟨_, (heq _).2 ⟨hn, 1, one_pos, rfl⟩⟩, fun G hg => ((heq G).1 hg).1,
      fun G hg H hh => ?_⟩, fun G hg => ?_⟩
    · obtain ⟨_, i, _, rfl⟩ := (heq G).1 hg
      obtain ⟨_, j, _, rfl⟩ := (heq H).1 hh
      exact (le_total j i).imp (nested w) (nested w)
    · obtain ⟨_, i, hi, rfl⟩ := (heq G).1 hg
      exact hd _ hf _ (nested w hi)
  · rintro ⟨hc, hf⟩
    have inv : ∀ G ∈ C, facets (generated G) = G := fun G hg => (clutterEq G).1 (hf G hg).2
    refine ⟨C.image generated, hc.1.image _, (image_image.trans ((image_congr (g := id) inv).trans image_id)).symm,
      forall_mem_image.2 fun G hg => (inv G hg).symm ▸ ⟨genDown G, hc.2.1 G hg, (hf G hg).1⟩,
      forall_mem_image.2 fun G hg => forall_mem_image.2 fun H hh => ?_⟩
    rw [inv G hg, inv H hh]
    exact hc.2.2 G hg H hh
  · rintro ⟨B, hb, rfl, hv, hchain⟩
    exact ⟨⟨hb.image _, forall_mem_image.2 fun D hD => (hv D hD).2.1,
        forall_mem_image.2 fun D hD => forall_mem_image.2 (hchain D hD)⟩,
      forall_mem_image.2 fun D hD => ⟨(hv D hD).2.2, facetClutter D⟩⟩
  · ext e
    rw [genMem]
    refine ⟨fun ⟨f, hf, hs⟩ => hd f (mem_filter.1 hf).1 e hs, fun he => ?_⟩
    obtain ⟨f, hs, hf, hm⟩ := D.exists_le_maximal he
    exact ⟨f, mem_filter.2 ⟨hf, @hm⟩, hs⟩
  · obtain ⟨v, hv⟩ := h.1 e he
    exact by_contra fun hn => disjoint_left.1 (h.2 e he f hf hn) hv (hs hv)
  · obtain ⟨e, he, hv⟩ : ∃ e ∈ G, v ∈ e := by
      by_contra hn
      have hi : Matching (insert {v} G) := by simp_all [Matching]
      exact hn ⟨{v}, hm.2 hi (subset_insert _ _) (mem_insert_self ..), mem_singleton_self _⟩
    exact ⟨e, ⟨he, hv⟩, fun f ⟨hf, hvf⟩ => by_contra fun hne => disjoint_left.1 (h.2 f hf e he hne) hvf hv⟩
  · obtain ⟨v, hv⟩ := hh.1 e he
    obtain ⟨f, ⟨hf, hvf⟩, _⟩ := hp v
    by_contra hn
    exact disjoint_left.1 (hh.2 e he f (hs hf) fun q => hn (q ▸ hf)) hv hvf

end
