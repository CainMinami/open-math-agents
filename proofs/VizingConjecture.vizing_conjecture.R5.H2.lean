import OMAReductions.R_VizingConjecture_vizing_conjecture_R5

/-
Proof of `VizingConjecture.vizing_conjecture.R5.H2`
(Jacobson-Kinch 1986 / Fink-Jacobson-Kinch-Roberts 1985):
every finite tree `G` satisfies Vizing's inequality `γ(G) * γ(H) ≤ γ(G □ H)`.

Proof outline:
1. Strengthened Meir-Moon (1975) duality on trees by strong induction on `|V(T)|`:
   for any finite tree `T` and already-dominated set `M`, there exist `D, P` with
   `D.card ≤ P.card`, `D` dominating `Mᶜ`, `P ⊆ Mᶜ`, and `P` a 2-packing in `T`.
   Inductive step deletes a single leaf `ℓ` (with unique neighbor `u`): if `ℓ ∈ M`
   keep `(D', P')`; if `ℓ ∉ M` mark `N_T[u]` in `M'` and set `D = insert u D'`,
   `P = insert ℓ P'`.
2. With `M = ∅`, this yields a 2-packing `P` of size `γ(T)`. Partitioning `V(T)`
   into `γ(T)` parts placing each closed neighborhood `N_T[p]` in part `p` (and
   remaining vertices in part `0`) and adding edges within each part produces a
   spanning supergraph `G' ≥ T` with `γ(G') = γ(T)` partitionable into `γ(T)` cliques.
3. Apply `barcalkin_german_supergraph` from `R5` to conclude.
-/

open SimpleGraph Finset
open OMA.R_VizingConjecture_vizing_conjecture_R5

private lemma meir_moon_tree_aux :
    ∀ n : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α]
      (T : SimpleGraph α), Fintype.card α = n → T.IsTree → ∀ M : Finset α,
      ∃ D P : Finset α, D.card ≤ P.card ∧
        (∀ v : α, v ∉ M → v ∈ D ∨ ∃ w ∈ D, T.Adj v w) ∧
        (∀ v ∈ P, v ∉ M) ∧
        (∀ u ∈ P, ∀ v ∈ P, u ≠ v → ¬ T.Adj u v ∧ ∀ w : α, ¬ (T.Adj u w ∧ T.Adj v w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ T hcard hT M
    classical
    by_cases hn : n ≤ 1
    · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn)
      obtain ⟨v₀⟩ := hT.connected.nonempty
      by_cases hv₀ : v₀ ∈ M
      · refine ⟨∅, ∅, le_rfl, ?_, ?_, ?_⟩
        · intro v hv
          rw [Subsingleton.elim v v₀] at hv
          exact (hv hv₀).elim
        · intro v hv
          exact (Finset.notMem_empty v hv).elim
        · intro u hu
          exact (Finset.notMem_empty u hu).elim
      · refine ⟨{v₀}, {v₀}, le_rfl, ?_, ?_, ?_⟩
        · intro v _
          rw [Subsingleton.elim v v₀]
          exact Or.inl (Finset.mem_singleton_self v₀)
        · intro v hv
          rw [Finset.mem_singleton.mp hv]
          exact hv₀
        · intro u hu v hv huv
          exact (huv (Subsingleton.elim u v)).elim
    · have h1lt : 1 < Fintype.card α := by omega
      have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp h1lt
      obtain ⟨ℓ, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hℓu, hℓuniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg)
      let S : Set α := {ℓ}ᶜ
      let T' : SimpleGraph S := T.induce S
      have hT'_tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce S⟩
      have hcard' : Fintype.card S < n := by
        have hlt : Fintype.card S < Fintype.card α :=
          Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
            (fun hsurj => by
              obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurj ℓ
              exact hx hxeq)
        omega
      by_cases hℓM : ℓ ∈ M
      · let M' : Finset S := Finset.univ.filter fun x => x.1 ∈ M
        obtain ⟨D', P', hDP', hdom', hPM', hpack'⟩ :=
          ih (Fintype.card S) hcard' T' rfl hT'_tree M'
        let D : Finset α := D'.image Subtype.val
        let P : Finset α := P'.image Subtype.val
        refine ⟨D, P, ?_, ?_, ?_, ?_⟩
        · calc D.card ≤ D'.card := Finset.card_image_le
            _ ≤ P'.card := hDP'
            _ = P.card := (Finset.card_image_of_injective P' Subtype.val_injective).symm
        · intro v hvM
          have hvℓ : v ≠ ℓ := fun h => hvM (h ▸ hℓM)
          have hvM' : (⟨v, hvℓ⟩ : S) ∉ M' := by
            intro hmem
            exact hvM (Finset.mem_filter.mp hmem).2
          rcases hdom' ⟨v, hvℓ⟩ hvM' with hvD' | ⟨w, hwD', hadj⟩
          · exact Or.inl (Finset.mem_image.mpr ⟨⟨v, hvℓ⟩, hvD', rfl⟩)
          · exact Or.inr ⟨w.1, Finset.mem_image.mpr ⟨w, hwD', rfl⟩, hadj⟩
        · intro v hvP
          obtain ⟨x, hxP', rfl⟩ := Finset.mem_image.mp hvP
          intro hxM
          exact hPM' x hxP' (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxM⟩)
        · intro a ha b hb hab
          obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hb
          have hxab : xa ≠ xb := fun h => hab (congrArg Subtype.val h)
          obtain ⟨hnadj, hcn⟩ := hpack' xa hxa xb hxb hxab
          refine ⟨hnadj, ?_⟩
          intro w ⟨haw, hbw⟩
          by_cases hwℓ : w = ℓ
          · subst hwℓ
            have ha_eq : xa.1 = u := hℓuniq xa.1 haw.symm
            have hb_eq : xb.1 = u := hℓuniq xb.1 hbw.symm
            exact hab (ha_eq.trans hb_eq.symm)
          · exact hcn ⟨w, hwℓ⟩ ⟨haw, hbw⟩
      · let M' : Finset S :=
          Finset.univ.filter fun x => x.1 ∈ M ∨ x.1 = u ∨ T.Adj x.1 u
        obtain ⟨D', P', hDP', hdom', hPM', hpack'⟩ :=
          ih (Fintype.card S) hcard' T' rfl hT'_tree M'
        let D : Finset α := insert u (D'.image Subtype.val)
        let P : Finset α := insert ℓ (P'.image Subtype.val)
        have hℓ_not_img : ℓ ∉ P'.image Subtype.val := by
          intro hmem
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
          exact x.2 hx
        refine ⟨D, P, ?_, ?_, ?_, ?_⟩
        · calc D.card ≤ (D'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
            _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ ≤ P'.card + 1 := Nat.add_le_add_right hDP' 1
            _ = (P'.image Subtype.val).card + 1 := by
                rw [Finset.card_image_of_injective P' Subtype.val_injective]
            _ = P.card := (Finset.card_insert_of_notMem hℓ_not_img).symm
        · intro v hvM
          by_cases hvℓ : v = ℓ
          · subst hvℓ
            exact Or.inr ⟨u, Finset.mem_insert_self u _, hℓu⟩
          · by_cases hvu : v = u
            · subst hvu
              exact Or.inl (Finset.mem_insert_self v _)
            · by_cases hvadj : T.Adj v u
              · exact Or.inr ⟨u, Finset.mem_insert_self u _, hvadj⟩
              · have hvM' : (⟨v, hvℓ⟩ : S) ∉ M' := by
                  intro hmem
                  rcases (Finset.mem_filter.mp hmem).2 with h1 | h2 | h3
                  · exact hvM h1
                  · exact hvu h2
                  · exact hvadj h3
                rcases hdom' ⟨v, hvℓ⟩ hvM' with hvD' | ⟨w, hwD', hadj⟩
                · exact Or.inl (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨⟨v, hvℓ⟩, hvD', rfl⟩))
                · exact Or.inr ⟨w.1, Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨w, hwD', rfl⟩), hadj⟩
        · intro v hvP
          rcases Finset.mem_insert.mp hvP with rfl | hvimg
          · exact hℓM
          · obtain ⟨x, hxP', rfl⟩ := Finset.mem_image.mp hvimg
            intro hxM
            exact hPM' x hxP' (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inl hxM⟩)
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haimg <;>
          rcases Finset.mem_insert.mp hb with rfl | hbimg
          · exact (hab rfl).elim
          · obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hbimg
            have hnotM' : xb ∉ M' := hPM' xb hxb
            have hne_u : xb.1 ≠ u := fun h =>
              hnotM' (Finset.mem_filter.mpr ⟨Finset.mem_univ xb, Or.inr (Or.inl h)⟩)
            have hnadj_u : ¬ T.Adj xb.1 u := fun h =>
              hnotM' (Finset.mem_filter.mpr ⟨Finset.mem_univ xb, Or.inr (Or.inr h)⟩)
            refine ⟨fun h => hne_u (hℓuniq xb.1 h), ?_⟩
            intro w ⟨hℓw, hbw⟩
            have hwu : w = u := hℓuniq w hℓw
            subst hwu
            exact hnadj_u hbw
          · obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp haimg
            have hnotM' : xa ∉ M' := hPM' xa hxa
            have hne_u : xa.1 ≠ u := fun h =>
              hnotM' (Finset.mem_filter.mpr ⟨Finset.mem_univ xa, Or.inr (Or.inl h)⟩)
            have hnadj_u : ¬ T.Adj xa.1 u := fun h =>
              hnotM' (Finset.mem_filter.mpr ⟨Finset.mem_univ xa, Or.inr (Or.inr h)⟩)
            refine ⟨fun h => hne_u (hℓuniq xa.1 h.symm), ?_⟩
            intro w ⟨haw, hℓw⟩
            have hwu : w = u := hℓuniq w hℓw
            subst hwu
            exact hnadj_u haw
          · obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp haimg
            obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hbimg
            have hxab : xa ≠ xb := fun h => hab (congrArg Subtype.val h)
            obtain ⟨hnadj, hcn⟩ := hpack' xa hxa xb hxb hxab
            refine ⟨hnadj, ?_⟩
            intro w ⟨haw, hbw⟩
            by_cases hwℓ : w = ℓ
            · subst hwℓ
              have ha_eq : xa.1 = u := hℓuniq xa.1 haw.symm
              have hb_eq : xb.1 = u := hℓuniq xb.1 hbw.symm
              exact hab (ha_eq.trans hb_eq.symm)
            · exact hcn ⟨w, hwℓ⟩ ⟨haw, hbw⟩

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R5.H2 := by
  classical
  intro m n G H hGT _ hG3 _
  obtain ⟨D, P, hDP, hdom, _, hpack⟩ := meir_moon_tree_aux m G (Fintype.card_fin m) hGT ∅
  have hD_dom : G.IsDominating (D : Set (Fin m)) := by
    intro v
    rcases hdom v (Finset.notMem_empty v) with hv | ⟨w, hw, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr hv)
    · exact Or.inr ⟨w, Finset.mem_coe.mpr hw, hadj⟩
  have hγ_le_P : G.dominationNumber ≤ P.card :=
    (G.dominationNumber_le_of_isDominating D hD_dom).trans hDP
  have hP_le_γ : P.card ≤ G.dominationNumber := by
    obtain ⟨S, hS, hScard⟩ := G.exists_isNDominatingSet_dominationNumber
    have hex : ∀ p : Fin m, p ∈ P → ∃ s ∈ S, s = p ∨ G.Adj p s := by
      intro p _
      rcases hS p with hp | ⟨s, hs, hadj⟩
      · exact ⟨p, Finset.mem_coe.mp hp, Or.inl rfl⟩
      · exact ⟨s, Finset.mem_coe.mp hs, Or.inr hadj⟩
    let f : P → Fin m := fun p => Classical.choose (hex p.1 p.2)
    have hf_mem : ∀ p : P, f p ∈ S := fun p => (Classical.choose_spec (hex p.1 p.2)).1
    have hf_adj : ∀ p : P, f p = p.1 ∨ G.Adj p.1 (f p) :=
      fun p => (Classical.choose_spec (hex p.1 p.2)).2
    have hf_inj : Function.Injective f := by
      intro p q hpq
      by_contra hne
      have hne' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
      obtain ⟨hnadj, hcn⟩ := hpack p.1 p.2 q.1 q.2 hne'
      rcases hf_adj p with hp | hp <;> rcases hf_adj q with hq | hq
      · exact hne' (hp.symm.trans (hpq.trans hq))
      · rw [← hpq, hp] at hq
        exact hnadj hq.symm
      · rw [hpq, hq] at hp
        exact hnadj hp
      · rw [hpq] at hp
        exact hcn (f q) ⟨hp, hq⟩
    calc P.card = Fintype.card P := (Fintype.card_coe P).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective Finset.univ hf_inj).symm
      _ ≤ S.card := Finset.card_le_card fun s hs => by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
          exact hf_mem p
      _ = G.dominationNumber := hScard
  have hPcard : P.card = G.dominationNumber := le_antisymm hP_le_γ hγ_le_P
  have hpos : 0 < G.dominationNumber := by omega
  let eP : P ≃ Fin G.dominationNumber :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPcard])
  let c : Fin m → Fin G.dominationNumber := fun x =>
    if h : ∃ p : P, x = p.1 ∨ G.Adj x p.1 then eP (Classical.choose h) else ⟨0, hpos⟩
  have hc_of_nbr : ∀ (p : P) (x : Fin m), x = p.1 ∨ G.Adj x p.1 → c x = eP p := by
    intro p x hx
    have hex : ∃ q : P, x = q.1 ∨ G.Adj x q.1 := ⟨p, hx⟩
    rw [show c x = eP (Classical.choose hex) from dif_pos hex]
    congr 1
    set q := Classical.choose hex
    have hq : x = q.1 ∨ G.Adj x q.1 := Classical.choose_spec hex
    by_contra hqp
    have hqp' : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
    obtain ⟨hnadj, hcn⟩ := hpack q.1 q.2 p.1 p.2 hqp'
    rcases hq with hq_eq | hxq <;> rcases hx with hx_eq | hxp
    · exact hqp' (hq_eq.symm.trans hx_eq)
    · rw [← hq_eq] at hnadj
      exact hnadj hxp
    · rw [← hx_eq] at hnadj
      exact hnadj hxq.symm
    · exact hcn x ⟨hxq.symm, hxp.symm⟩
  let G' : SimpleGraph (Fin m) :=
    { Adj := fun x y => x ≠ y ∧ (G.Adj x y ∨ c x = c y)
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl h1.symm)
        (fun h2 => Or.inr h2.symm)⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hle : G ≤ G' := fun x y hxy => ⟨hxy.ne, Or.inl hxy⟩
  have hγ_le : G'.dominationNumber ≤ G.dominationNumber := dominationNumber_anti hle
  have hγ_ge : G.dominationNumber ≤ G'.dominationNumber := by
    obtain ⟨S, hS, hScard⟩ := G'.exists_isNDominatingSet_dominationNumber
    have hsurj : (Finset.univ : Finset (Fin G.dominationNumber)) ⊆ S.image c := by
      intro i _
      let p : P := eP.symm i
      have hpi : eP p = i := eP.apply_symm_apply i
      rcases hS p.1 with hpS | ⟨s, hsS, hadj⟩
      · refine Finset.mem_image.mpr ⟨p.1, Finset.mem_coe.mp hpS, ?_⟩
        rw [hc_of_nbr p p.1 (Or.inl rfl), hpi]
      · refine Finset.mem_image.mpr ⟨s, Finset.mem_coe.mp hsS, ?_⟩
        rcases hadj.2 with hGadj | hceq
        · rw [hc_of_nbr p s (Or.inr hGadj.symm), hpi]
        · rw [← hceq, hc_of_nbr p p.1 (Or.inl rfl), hpi]
    calc G.dominationNumber
        = (Finset.univ : Finset (Fin G.dominationNumber)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ (S.image c).card := Finset.card_le_card hsurj
      _ ≤ S.card := Finset.card_image_le
      _ = G'.dominationNumber := hScard
  have hγ' : G'.dominationNumber = G.dominationNumber := le_antisymm hγ_le hγ_ge
  let c' : Fin m → Fin G'.dominationNumber := fun x => ⟨(c x).1, by omega⟩
  have hclique : ∀ x y : Fin m, x ≠ y → c' x = c' y → G'.Adj x y := by
    intro x y hxy hceq
    refine ⟨hxy, Or.inr ?_⟩
    exact Fin.ext (congrArg (fun t : Fin G'.dominationNumber => t.1) hceq)
  exact barcalkin_german_supergraph G G' H hle hγ' c' hclique
