import FormalConjectures.ErdosProblems.«1111»

/-! Shorter proof of El-Zahar–Erdős (`Erdos1111.erdos_1111.variants.el_zahar_erdos`). -/

-- Adapt the sibling three_three proof using the shortest odd loop directly.
open SimpleGraph Sum

private lemma three_three (V : Type*) [Finite V] (G : SimpleGraph V)
    (hG : 8 ≤ G.chromaticNumber) (hT : G.CliqueFree 3) :
    ∃ A B : Set V, Erdos1111.Anticomplete G A B ∧
      3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  classical
  have hG := (le_chromaticNumber_iff_colorable (n := 8)).1 hG
  have hex : ∃ k u, ∃ w : G.Walk u u, w.length = k ∧ Odd w.length := by
    simpa [two_colorable_iff_forall_loop_even] using hG 2
  obtain ⟨_, p, hp, hodd⟩ := Nat.find_spec hex
  let k := p.length
  have hmem {n} (hn : n ≤ k) : ∃ i < k, p.getVert i = p.getVert n :=
    hn.eq_or_lt.elim (fun h => ⟨0, hodd.pos, by simp [h, k]⟩) (⟨n, ·, rfl⟩)
  set N : Set V := {v | ∃ i < k, G.Adj v (p.getVert i)}
  exact ⟨p.getVert '' Set.Iio k, Nᶜ,
    ⟨Set.disjoint_left.2 fun _ ⟨i, hi, h⟩ hb =>
      let ⟨j, hj, e⟩ := hmem hi; hb ⟨j, hj, h ▸ e ▸ p.adj_getVert_succ hi⟩,
     fun _ ⟨i, hi, h⟩ _ hb hab => hb ⟨i, hi, h ▸ hab.symm⟩⟩,
    (p.induce _ fun _ hv =>
      let ⟨_, e, hn⟩ := p.mem_support_iff_exists_getVert.1 hv; e ▸ hmem hn).three_le_chromaticNumber_of_odd_loop
      (by rwa [← Walk.length_map (Embedding.induce _).toHom, p.map_induce]),
    le_chromaticNumber_iff_coloring.2 fun m C2 => by
      let f i : Fin 5 := ⟨if i < 3 then i + 2 else i % 2, by split_ifs <;> omega⟩
      have := hG _ (Coloring.mk
        (fun v => if h : v ∈ N then inl (f h.choose) else inr (C2 ⟨v, h⟩)) fun {v w} hvw => by
          split_ifs with hv hw <;> simp [f]
          · intro hcol
            wlog hle : hv.choose ≤ hw.choose generalizing v w
            · exact this hvw.symm hw hv hcol.symm (by omega)
            have ⟨_, hvi⟩ := hv.choose_spec
            have ⟨_, hwj⟩ := hw.choose_spec
            rcases hle.eq_or_lt with h | h
            · exact hT _ (is3Clique_triple_iff.2 ⟨hvw, hvi, h ▸ hwj⟩)
            · split_ifs at hcol <;> try omega
              refine Nat.find_min hex ?_ ⟨_, .cons hwj.symm (.cons hvw.symm (.cons
                (by simpa [h.le] using hvi) ((p.take hw.choose).drop hv.choose))),
                rfl, by simp [Nat.odd_iff]; omega⟩
              simp [← hp]; omega
          · exact C2.valid hvw).colorable
      simp at this ⊢
      omega⟩

theorem OMA.solution : type_of% @Erdos1111.erdos_1111.variants.el_zahar_erdos := by
  classical
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨8, by decide, fun V _ G hG hT => three_three V G (by exact_mod_cast hG) (hT.mono (by decide))⟩
  | succ t ht ih =>
    obtain ⟨d', hd', ih⟩ := ih
    refine ⟨3 * d' + 8, by omega, fun V _ G hG hT => ?_⟩
    by_cases h3 : G.CliqueFree 3
    · exact three_three V G (le_trans (by exact_mod_cast (show 8 ≤ 3 * d' + 8 by omega)) hG) h3
    by_cases hbig : ∃ x, (d' : ℕ∞) ≤ (G.induce (G.neighborSet x)).chromaticNumber
    · obtain ⟨x, hx⟩ := hbig
      have hnf : (G.induce (G.neighborSet x)).CliqueFree t :=
        (G.cliqueFree_induce_iff _ _).2 fun _ ht h => hT _ (h.insert (a := x) fun w hw => ht hw)
      obtain ⟨A', B', ⟨hdis, hanti⟩, hA', hB'⟩ := ih _ _ hx hnf
      have tr (S : Set (G.neighborSet x)) : ((G.induce (G.neighborSet x)).induce S).chromaticNumber ≤
          (G.induce (Subtype.val '' S)).chromaticNumber :=
        chromaticNumber_mono_of_hom ⟨fun v => ⟨v.1.1, v.1, v.2, rfl⟩, fun h => h⟩
      refine ⟨Subtype.val '' A', Subtype.val '' B',
        ⟨(Set.disjoint_image_iff Subtype.val_injective).2 hdis, ?_⟩,
        hA'.trans (tr A'), hB'.trans (tr B')⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hanti a ha b hb hab
    · push Not at hbig
      have hcol (x : V) : (G.induce (G.neighborSet x)).Colorable d' :=
        chromaticNumber_le_iff_colorable.1 (le_of_lt (hbig x))
      unfold CliqueFree at h3; push Not at h3
      obtain ⟨s, hs⟩ := h3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hs
      let N := G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c
      refine ⟨{a, b, c}, Nᶜ, ⟨Set.disjoint_left.2 fun v hv hv' => hv' (by
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (Or.inr hab.symm)
          · exact Or.inl (Or.inl hab)
          · exact Or.inl (Or.inl hac)),
        fun v hv w hw hvw => hw (by
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (Or.inl hvw)
          · exact Or.inl (Or.inr hvw)
          · exact Or.inr hvw)⟩, ?_, ?_⟩
      · by_contra hcon
        obtain ⟨C⟩ : (G.induce ({a, b, c} : Set V)).Colorable 2 :=
          chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one (not_le.1 hcon))
        have h1 := C.valid (show (G.induce ({a, b, c} : Set V)).Adj ⟨a, by simp⟩ ⟨b, by simp⟩ from hab)
        have h2 := C.valid (show (G.induce ({a, b, c} : Set V)).Adj ⟨a, by simp⟩ ⟨c, by simp⟩ from hac)
        have h3 := C.valid (show (G.induce ({a, b, c} : Set V)).Adj ⟨b, by simp⟩ ⟨c, by simp⟩ from hbc)
        omega
      · by_contra hcon
        obtain ⟨CB⟩ : (G.induce Nᶜ).Colorable 2 :=
          chromaticNumber_le_iff_colorable.1 (Order.le_of_lt_add_one (not_le.1 hcon))
        obtain ⟨Ca⟩ := hcol a; obtain ⟨Cb⟩ := hcol b; obtain ⟨Cc⟩ := hcol c
        let col : V → (Fin 3 × Fin d') ⊕ Fin 2 := fun v =>
          if h1 : v ∈ G.neighborSet a then Sum.inl (0, Ca ⟨v, h1⟩)
          else if h2 : v ∈ G.neighborSet b then Sum.inl (1, Cb ⟨v, h2⟩)
          else if h3 : v ∈ G.neighborSet c then Sum.inl (2, Cc ⟨v, h3⟩)
          else Sum.inr (CB ⟨v, fun h => h.elim (fun h => h.elim h1 h2) h3⟩)
        have hGc : G.Colorable (Fintype.card ((Fin 3 × Fin d') ⊕ Fin 2)) :=
          (Coloring.mk col fun {v w} hvw => by
            simp only [col]
            split_ifs <;> simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq,
              reduceCtorEq, not_false_eq_true, Fin.reduceEq, false_and, true_and, Fin.isValue] <;>
            first | exact Ca.valid hvw | exact Cb.valid hvw | exact Cc.valid hvw | exact CB.valid hvw).colorable
        have h5 : 3 * d' + 8 ≤ Fintype.card ((Fin 3 × Fin d') ⊕ Fin 2) := by
          exact_mod_cast hG.trans hGc.chromaticNumber_le
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h5; omega
