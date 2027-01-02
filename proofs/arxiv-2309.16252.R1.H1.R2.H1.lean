import OMAReductions.R_arxiv_2309_16252_R1_H1_R2
import Mathlib

/-!
# A common finite perfect cover with a prescribed number of generators

Credit: @csjune

Proposition 7.6 of Pagano and Shusterman, https://arxiv.org/html/2609.30200v1#S7.
Counting generating lifts over the subgroup lattice supplies Gaschütz's lemma (their Lemma 7.3).
Their chief-factor induction is replaced by a minimality argument. Among all pairs of generating
tuples take one whose pairs generate a smallest subgroup of the product. That subgroup is perfect:
its derived subgroup still maps onto both factors, so Goursat's lemma and Gaschütz's lemma give
another pair of generating tuples inside it.
-/

open Function Subgroup Set

private theorem gaschutz {I G Q : Type*} [Finite I] [Group G] [Finite G] [Group Q] (f : G →* Q)
    (hf : Surjective f) (w : I → G) (hw : Subgroup.closure (range w) = ⊤) (v : I → Q)
    (hv : Subgroup.closure (range v) = ⊤) : ∃ x : I → G, f ∘ x = v ∧ Subgroup.closure (range x) = ⊤ := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Subgroup G)
  let n (y : I → Q) (S : Subgroup G) :=
    ((Finset.univ.filter fun x : I → G => f ∘ x = y).filter fun x => Subgroup.closure (range x) = S).card
  have hu : Subgroup.closure (range (f ∘ w)) = ⊤ := by
    rw [range_comp, ← f.map_closure, hw, map_top_of_surjective f hf]
  have key (S : Subgroup G) : n (f ∘ w) S = n v S := by
    induction S using WellFoundedLT.induction with | _ S ih => ?_
    have total (y : I → Q) : ∑ T ∈ Finset.univ.filter (· ≤ S), n y T =
        (Finset.univ.filter fun x : I → G => f ∘ x = y ∧ ∀ i, x i ∈ S).card := by
      exact (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans
        (by simp [Finset.filter_filter, closure_le, range_subset_iff])
    have count : (Finset.univ.filter fun x : I → G => f ∘ x = f ∘ w ∧ ∀ i, x i ∈ S).card =
        (Finset.univ.filter fun x : I → G => f ∘ x = v ∧ ∀ i, x i ∈ S).card := by
      by_cases h : S.map f = ⊤
      · choose z hz e using fun i => mem_map.1 (h ▸ mem_top ((f (w i))⁻¹ * v i))
        refine Finset.card_equiv (Equiv.mulRight z) fun x => ?_
        simp [funext_iff, e, ← mul_assoc, mul_inv_eq_one, mul_mem_cancel_right (hz _)]
      · have (y : I → Q) (hy : Subgroup.closure (range y) = ⊤) :
            (Finset.univ.filter fun x : I → G => f ∘ x = y ∧ ∀ i, x i ∈ S) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun x _ ⟨e, m⟩ => h <| top_unique <| hy ▸
            (closure_le _).2 (range_subset_iff.2 fun i => ⟨x i, m i, congrFun e i⟩)
        rw [this _ hu, this v hv]
    rw [← total, ← total] at count
    have m : S ∈ Finset.univ.filter (· ≤ S) := by simp
    rw [← Finset.sum_erase_add _ _ m, ← Finset.sum_erase_add _ _ m, Finset.sum_congr rfl
      fun T hT => ih T (by simp at hT; exact lt_of_le_of_ne hT.2 hT.1)] at count
    exact Nat.add_left_cancel count
  have : 0 < n (f ∘ w) ⊤ := Finset.card_pos.2 ⟨w, by simp [hw]⟩
  rw [key] at this
  obtain ⟨x, hx⟩ := Finset.card_pos.1 this
  simp at hx
  exact ⟨x, hx⟩

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1_H1_R2.H1 := by
  classical
  intro d _ C A B
  have tup (X : C) : ∃ a : Fin d → X.1, Subgroup.closure (range a) = ⊤ := by
    obtain ⟨s, hs, h⟩ := X.2.2
    refine ⟨fun i => s.toList.getD i 1, top_unique (h ▸ closure_mono fun x hx => ?_)⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
    exact ⟨⟨k, (s.length_toList ▸ hk).trans_le hs⟩, s.toList.getD_eq_getElem _ hk⟩
  let E (p : (Fin d → A.1) × (Fin d → B.1)) := Subgroup.closure (range fun i => (p.1 i, p.2 i))
  obtain ⟨a, ha⟩ := tup A
  obtain ⟨b, hb⟩ := tup B
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, min⟩ := exists_min_image
    {p : (Fin d → A.1) × (Fin d → B.1) | Subgroup.closure (range p.1) = ⊤ ∧ Subgroup.closure (range p.2) = ⊤}
    (fun p => Nat.card (E p)) (toFinite _) ⟨(a, b), ha, hb⟩
  have surj {H : Type} [Group H] (K : Subgroup (A.1 × B.1)) (f : A.1 × B.1 →* H)
      (h : K.map f = ⊤) : Surjective (f.comp K.subtype) :=
    MonoidHom.range_eq_top.1 (by rw [MonoidHom.range_comp, range_subtype, h])
  have hA : (E (a, b)).map (.fst _ _) = ⊤ := by
    rw [MonoidHom.map_closure, ← range_comp]; exact ha
  have hB : (E (a, b)).map (.snd _ _) = ⊤ := by
    rw [MonoidHom.map_closure, ← range_comp]; exact hb
  have perfect : ⁅E (a, b), E (a, b)⁆ = E (a, b) := by
    let M := ⁅E (a, b), E (a, b)⁆
    have s1 := surj M (.fst _ _) (by rw [map_commutator, hA]; exact A.2.1)
    have s2 := surj M (.snd _ _) (by rw [map_commutator, hB]; exact B.2.1)
    have := normal_goursatFst s1
    have := normal_goursatSnd s2
    obtain ⟨e, he⟩ := goursat_surjective s1 s2
    have eq : M = e.toMonoidHom.graph.comap
        ((QuotientGroup.mk' _).prodMap (QuotientGroup.mk' _)) := by
      rw [← he, MonoidHom.range_comp, range_subtype, comap_map_eq_self]
      simp [MonoidHom.ker_prodMap, goursatFst_prod_goursatSnd_le]
    let g := e.toMonoidHom.comp (QuotientGroup.mk' M.goursatFst)
    obtain ⟨b', hb', gen⟩ := gaschutz _ (QuotientGroup.mk'_surjective M.goursatSnd) b hb (g ∘ a)
      (by rw [range_comp, ← g.map_closure, ha,
        map_top_of_surjective g (e.surjective.comp (QuotientGroup.mk'_surjective _))])
    have le : E (a, b') ≤ M := (closure_le _).2 <| range_subset_iff.2 fun i => by
      rw [eq]
      exact (congrFun hb' i).symm
    exact eq_of_le_of_card_ge (commutator_le_self _)
      ((min (a, b') ⟨ha, gen⟩).trans (card_le_of_le le))
  let v (i : Fin d) : E (a, b) := ⟨(a i, b i), subset_closure ⟨i, rfl⟩⟩
  have top : Subgroup.closure (range v) = ⊤ := by
    apply map_injective (E (a, b)).subtype_injective
    rw [MonoidHom.map_closure, ← range_comp, ← MonoidHom.range_eq_map, range_subtype]
    rfl
  exact ⟨⟨⟨GrpCat.of (E (a, b))⟩, (isPerfect_iff.2 perfect).1, Finset.univ.image v,
    Finset.card_image_le.trans_eq (Finset.card_fin d), by simpa using top⟩,
    ⟨_, surj _ (.fst _ _) hA⟩, _, surj _ (.snd _ _) hB⟩
