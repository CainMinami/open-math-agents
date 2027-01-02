import OMAReductions.R_VizingConjecture_vizing_conjecture_R5

/-
Proof of `VizingConjecture.vizing_conjecture.R5.H1` (Barcalkin-German 1979):
every connected finite simple graph `G` with `γ(G) = 2` satisfies Vizing's inequality
`2 * γ(H) ≤ γ(G □ H)`.

Proof outline:
1. Choose an edge-maximal spanning supergraph `G' ≥ G` on `Fin m` with `γ(G') = 2`.
2. Adding any missing edge `{u, v}` to `G'` lowers the domination number to `1`, so
   the new dominating vertex must be `u` or `v`, meaning every edge of `(G')ᶜ` has at
   least one endpoint of degree `1` in `(G')ᶜ`.
3. Define `A : Fin m → Prop` selecting every vertex of degree `1` in `(G')ᶜ` whose
   unique non-neighbor either has degree `≥ 2` in `(G')ᶜ` or is strictly smaller in
   `Fin m`. For every non-edge `{u, v}` of `G'`, `A u ↔ ¬ A v`, so both `A` and `Aᶜ`
   are cliques in `G'`.
4. Apply `barcalkin_german_supergraph` from `R5` to conclude.
-/

open SimpleGraph Finset
open OMA.R_VizingConjecture_vizing_conjecture_R5

private lemma exists_edge_maximal_dom_two {m : ℕ} (G : SimpleGraph (Fin m))
    (hG2 : G.dominationNumber = 2) :
    ∃ G' : SimpleGraph (Fin m), G ≤ G' ∧ G'.dominationNumber = 2 ∧
      ∀ u v : Fin m, u ≠ v → ¬ G'.Adj u v →
        (∀ z : Fin m, z ≠ u → ¬ G'.Adj u z → z = v) ∨
        (∀ z : Fin m, z ≠ v → ¬ G'.Adj v z → z = u) := by
  classical
  let S : Finset (Finset (Sym2 (Fin m))) :=
    Finset.univ.filter fun E =>
      G ≤ SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin m))) ∧
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin m)))).dominationNumber = 2
  have hG_mem : G.edgeFinset ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [coe_edgeFinset, fromEdgeSet_edgeSet, le_refl]
    · simp only [coe_edgeFinset, fromEdgeSet_edgeSet, hG2]
  obtain ⟨E₀, hE₀_mem, hE₀_max⟩ := Finset.exists_max_image S Finset.card ⟨G.edgeFinset, hG_mem⟩
  have hE₀ := (Finset.mem_filter.mp hE₀_mem).2
  set G' : SimpleGraph (Fin m) := SimpleGraph.fromEdgeSet (E₀ : Set (Sym2 (Fin m)))
  refine ⟨G', hE₀.1, hE₀.2, ?_⟩
  intro u v huv hnotadj
  have hnotmem : s(u, v) ∉ E₀ := by
    intro hmem
    apply hnotadj
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨hmem, huv⟩
  let E₁ : Finset (Sym2 (Fin m)) := insert s(u, v) E₀
  set G'' : SimpleGraph (Fin m) := SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin m)))
  have hle' : G' ≤ G'' := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
    exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hab.1)), hab.2⟩
  have hG''_le2 : G''.dominationNumber ≤ 2 :=
    (dominationNumber_anti hle').trans hE₀.2.le
  have hG''_ne2 : G''.dominationNumber ≠ 2 := by
    intro h2
    have hE₁_mem : E₁ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE₀.1.trans hle', h2⟩
    have hcard_le := hE₀_max E₁ hE₁_mem
    rw [Finset.card_insert_of_notMem hnotmem] at hcard_le
    omega
  have hG''_ne0 : G''.dominationNumber ≠ 0 := by
    intro h0
    obtain ⟨D, hD, hDcard⟩ := G''.exists_isNDominatingSet_dominationNumber
    rw [h0, Finset.card_eq_zero] at hDcard
    subst hDcard
    rcases hD u with hu | ⟨w, hw, _⟩
    · exact (Finset.notMem_empty u (Finset.mem_coe.mp hu)).elim
    · exact (Finset.notMem_empty w (Finset.mem_coe.mp hw)).elim
  have hG''_eq1 : G''.dominationNumber = 1 := by omega
  obtain ⟨D, hD, hDcard⟩ := G''.exists_isNDominatingSet_dominationNumber
  rw [hG''_eq1, Finset.card_eq_one] at hDcard
  obtain ⟨w, rfl⟩ := hDcard
  have hw_univ : ∀ z : Fin m, z = w ∨ G''.Adj z w := by
    intro z
    rcases hD z with hz | ⟨t, ht, hadj⟩
    · exact Or.inl (Finset.mem_singleton.mp (Finset.mem_coe.mp hz))
    · have htw : t = w := Finset.mem_singleton.mp (Finset.mem_coe.mp ht)
      subst htw
      exact Or.inr hadj
  have hnot_dom_G' : ∃ z₀ : Fin m, z₀ ≠ w ∧ ¬ G'.Adj z₀ w := by
    by_contra hall
    push Not at hall
    have hdom1 : G'.IsDominating (({w} : Finset (Fin m)) : Set (Fin m)) := by
      intro z
      by_cases hzw : z = w
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_singleton.mpr hzw))
      · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_singleton_self w), hall z hzw⟩
    have hle1 := G'.dominationNumber_le_of_isDominating {w} hdom1
    rw [Finset.card_singleton, hE₀.2] at hle1
    omega
  obtain ⟨z₀, hz₀w, hz₀_notadj⟩ := hnot_dom_G'
  have hz₀_adj'' : G''.Adj z₀ w := (hw_univ z₀).resolve_left hz₀w
  have hz₀_pair : s(z₀, w) = s(u, v) := by
    rw [SimpleGraph.fromEdgeSet_adj] at hz₀_adj''
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz₀_adj''.1) with heq | hmem0
    · exact heq
    · exfalso
      apply hz₀_notadj
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hmem0, hz₀w⟩
  have hw_uv : w = u ∨ w = v := by
    have hw_mem : w ∈ s(u, v) := by
      rw [← hz₀_pair]
      exact Sym2.mem_mk_right z₀ w
    exact Sym2.mem_iff.mp hw_mem
  rcases hw_uv with rfl | rfl
  · left
    intro z hzw hnot
    have hadj'' : G''.Adj z w := (hw_univ z).resolve_left hzw
    rw [SimpleGraph.fromEdgeSet_adj] at hadj''
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hadj''.1) with heq | hmem0
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hzw h1).elim
      · exact h1
    · exfalso
      apply hnot
      have hzw' : G'.Adj z w := by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨hmem0, hzw⟩
      exact hzw'.symm
  · right
    intro z hzw hnot
    have hadj'' : G''.Adj z w := (hw_univ z).resolve_left hzw
    rw [SimpleGraph.fromEdgeSet_adj] at hadj''
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hadj''.1) with heq | hmem0
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact (hzw h1).elim
    · exfalso
      apply hnot
      have hzw' : G'.Adj z w := by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨hmem0, hzw⟩
      exact hzw'.symm

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R5.H1 := by
  classical
  intro m n G H _ _ hG2 _
  obtain ⟨G', hle, hγ', hstar⟩ := exists_edge_maximal_dom_two G hG2
  let A : Fin m → Prop := fun x =>
    ∀ y : Fin m, x ≠ y → ¬ G'.Adj x y →
      (∀ z : Fin m, z ≠ x → ¬ G'.Adj x z → z = y) ∧
      ((∃ w : Fin m, w ≠ y ∧ w ≠ x ∧ ¬ G'.Adj y w) ∨ y < x)
  have hA_xor : ∀ u v : Fin m, u ≠ v → ¬ G'.Adj u v → (A u ↔ ¬ A v) := by
    intro u v huv hnot
    constructor
    · intro hAu hAv
      have h1 := hAu v huv hnot
      have h2 := hAv u huv.symm (fun h => hnot h.symm)
      have hvu : v < u := by
        rcases h1.2 with ⟨w, hwv, hwu, hvw⟩ | hlt
        · exact (hwu (h2.1 w hwv hvw)).elim
        · exact hlt
      have huv_lt : u < v := by
        rcases h2.2 with ⟨w, hwu, hwv, huw⟩ | hlt
        · exact (hwv (h1.1 w hwu huw)).elim
        · exact hlt
      exact lt_asymm hvu huv_lt
    · intro hnAv
      rcases hstar u v huv hnot with hu1 | hv1
      · intro y huy hnoty
        have hy_eq : y = v := hu1 y huy.symm hnoty
        subst y
        refine ⟨hu1, ?_⟩
        by_cases hv2 : ∃ w : Fin m, w ≠ v ∧ w ≠ u ∧ ¬ G'.Adj v w
        · exact Or.inl hv2
        · push Not at hv2
          have hv1' : ∀ z : Fin m, z ≠ v → ¬ G'.Adj v z → z = u := by
            intro z hzv hnotz
            by_contra hzu
            exact hnotz (hv2 z hzv hzu)
          right
          by_contra hle_uv
          have huv_lt : u < v := lt_of_le_of_ne (not_lt.mp hle_uv) huv
          apply hnAv
          intro y' hvy' hnoty'
          have hy'_eq : y' = u := hv1' y' hvy'.symm hnoty'
          subst y'
          exact ⟨hv1', Or.inr huv_lt⟩
      · by_cases hu1 : ∀ z : Fin m, z ≠ u → ¬ G'.Adj u z → z = v
        · intro y huy hnoty
          have hy_eq : y = v := hu1 y huy.symm hnoty
          subst y
          refine ⟨hu1, ?_⟩
          right
          by_contra hle_uv
          have huv_lt : u < v := lt_of_le_of_ne (not_lt.mp hle_uv) huv
          apply hnAv
          intro y' hvy' hnoty'
          have hy'_eq : y' = u := hv1 y' hvy'.symm hnoty'
          subst y'
          exact ⟨hv1, Or.inr huv_lt⟩
        · push Not at hu1
          obtain ⟨w, hwu, hnotuw, hwv⟩ := hu1
          exfalso
          apply hnAv
          intro y' hvy' hnoty'
          have hy'_eq : y' = u := hv1 y' hvy'.symm hnoty'
          subst y'
          exact ⟨hv1, Or.inl ⟨w, hwu, hwv, hnotuw⟩⟩
  let c : Fin m → Fin G'.dominationNumber :=
    fun x => ⟨if A x then 0 else 1, by split_ifs <;> omega⟩
  have hclique : ∀ x y : Fin m, x ≠ y → c x = c y → G'.Adj x y := by
    intro x y hxy hceq
    by_contra hnot
    have hval : (c x).1 = (c y).1 := congrArg Fin.val hceq
    simp only [c] at hval
    have hxor := hA_xor x y hxy hnot
    by_cases hAx : A x
    · have hnAy : ¬ A y := hxor.mp hAx
      rw [if_pos hAx, if_neg hnAy] at hval
      omega
    · have hAy : A y := by
        by_contra hnAy
        exact hAx (hxor.mpr hnAy)
      rw [if_neg hAx, if_pos hAy] at hval
      omega
  exact barcalkin_german_supergraph G G' H hle (hγ'.trans hG2.symm) c hclique
