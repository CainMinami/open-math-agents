import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Credit: @Qwert-ly

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro V _ _ G hTF a c w
  let F := fun v => (G.neighborSet v).toFinset
  let L := F a ∪ F c
  let X := L \ F a
  let Y := L \ F c
  let P := X ×ˢ Y
  let B := (X ∩ F w) ×ˢ (Y ∩ F w)
  let U : Set V := ↑L
  let D := (G.induce U).edgeSet.toFinset
  have hBP : B ⊆ P :=
    Finset.product_subset_product Finset.inter_subset_left Finset.inter_subset_left
  have independent {x y : V} (hxy : G.Adj x y) (z : V) :
      ¬ (x ∈ F z ∧ y ∈ F z) := by
    rintro ⟨hx, hy⟩
    exact hTF {z, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborSet z x).mp (Set.mem_toFinset.mp hx),
       (G.mem_neighborSet z y).mp (Set.mem_toFinset.mp hy), hxy⟩)
  -- Once the first endpoint lies outside F a, the other must lie outside F c.
  have place {i j : U} (hij : G.Adj i.val j.val) (hi : i.val ∉ F a) :
      (i.val, j.val) ∈ P \ B := by
    have hiL : i.val ∈ L := i.property
    have hjL : j.val ∈ L := j.property
    have hic : i.val ∈ F c := (Finset.mem_union.mp hiL).resolve_left hi
    have hjc : j.val ∉ F c := fun hj => independent hij c ⟨hic, hj⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mk_mem_product
      (Finset.mem_sdiff.mpr ⟨hiL, hi⟩) (Finset.mem_sdiff.mpr ⟨hjL, hjc⟩), ?_⟩
    intro hb
    obtain ⟨hiw, hjw⟩ := Finset.mem_product.mp hb
    exact independent hij w ⟨(Finset.mem_inter.mp hiw).2, (Finset.mem_inter.mp hjw).2⟩
  have orient (e : Sym2 U) : e ∈ D →
      ∃ p : U × U, e = s(p.1, p.2) ∧ (p.1.val, p.2.val) ∈ P \ B := by
    induction e using Sym2.inductionOn with
    | hf i j =>
      intro he
      have hij : G.Adj i.val j.val :=
        SimpleGraph.induce_adj.mp ((G.induce U).mem_edgeSet.mp (Set.mem_toFinset.mp he))
      by_cases hi : i.val ∈ F a
      · have hj : j.val ∉ F a := fun h => independent hij a ⟨hi, h⟩
        exact ⟨(j, i), Sym2.eq_swap, place hij.symm hj⟩
      · exact ⟨(i, j), rfl, place hij hi⟩
  let ends (e : ↥D) : U × U := Classical.choose (orient e.val e.property)
  have spec (e : ↥D) : e.val = s((ends e).1, (ends e).2) ∧
      ((ends e).1.val, (ends e).2.val) ∈ P \ B :=
    Classical.choose_spec (orient e.val e.property)
  let f (e : ↥D) : ↥(P \ B) := ⟨((ends e).1.val, (ends e).2.val), (spec e).2⟩
  have hf : Function.Injective f := by
    intro e d h
    have hval : ((ends e).1.val, (ends e).2.val) = ((ends d).1.val, (ends d).2.val) :=
      congrArg Subtype.val h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hval
    have hp : ends e = ends d := Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    apply Subtype.ext
    rw [(spec e).1, (spec d).1, hp]
  have hcount := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hBP] at hcount
  have hsize : #B ≤ #P := Finset.card_le_card hBP
  have hbound : #D + #B ≤ #P := by omega
  have ha : F a ⊆ L := Finset.subset_union_left
  have hc : F c ⊆ L := Finset.subset_union_right
  have hX : #X = #L - #(F a) := Finset.card_sdiff_of_subset ha
  have hY : #Y = #L - #(F c) := Finset.card_sdiff_of_subset hc
  change #D + #((X ∩ F w) ×ˢ (Y ∩ F w)) ≤ #(X ×ˢ Y) at hbound
  rw [Finset.card_product, Finset.card_product, hX, hY] at hbound
  have hD : (G.induce U).edgeSet.ncard = #D := Set.ncard_eq_toFinset_card' _
  have hF (v : V) : (G.neighborSet v).ncard = #(F v) := Set.ncard_eq_toFinset_card' _
  rw [← hD, ← hF a, ← hF c] at hbound
  exact hbound
