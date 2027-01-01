import OMAReductions.R_Erdos917_erdos_917_variants_three_dvd_R1
-- Step Erdos917.erdos_917.variants.three_dvd.R1.H2: hypothesis H2 of reduction Erdos917.erdos_917.variants.three_dvd.R1
-- Credit: @Raimo33
-- Proof adapted from the merged proof of Erdos917.erdos_917.variants.lower_construction.R1.H2 (same statement word for word).

/-! Dirac's join construction, using the join and transport lemmas from
@mattdorman's existing proof of Erdős 917 part (i). -/

namespace OMA.DiracJoin
open SimpleGraph Sum

variable {V W : Type*} {k : ℕ}

def joinSum (A : SimpleGraph V) (B : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (A ⊕g B) ⊔ completeBipartiteGraph V W

lemma joinSum_colorable {A : SimpleGraph V} {B : SimpleGraph W} {m n : ℕ} (hA : A.Colorable m)
    (hB : B.Colorable n) : (joinSum A B).Colorable (m + n) := by
  obtain ⟨C⟩ := hA
  obtain ⟨D⟩ := hB
  refine (Coloring.mk (Sum.map C D) ?_).colorable.mono (by simp)
  rintro (a|a) (b|b) h <;> simp [joinSum] at h ⊢
  exacts [C.valid h, D.valid h]

lemma colorable_deleteEdge {G : SimpleGraph V} (h : Erdos917.IsKCritical G (k+1)) {u w : V}
    (huw : G.Adj u w) :
    (G.deleteEdges {s(u, w)}).Colorable k := by
  have := h.2 s(u, w) huw
  unfold IsCriticalEdge IsCriticalEdges at this
  rwa [h.1.1, Nat.cast_add_one, ENat.lt_natCast_add_one_iff,
    chromaticNumber_le_iff_colorable] at this

lemma exists_coloring_none [DecidableEq V] {G : SimpleGraph V} (h : Erdos917.IsKCritical G (k+1))
    (v : V) :
    ∃ C : G.Coloring (Option (Fin k)), ∀ a, C a = none ↔ a = v := by
  have := (h.1.2 v).trans_le ((chromaticNumber_congr Subgraph.topIso).trans h.1.1).le
  rw [Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at this
  obtain ⟨C⟩ := this
  refine ⟨Coloring.mk (fun a => if ha : a = v then none else some (C ⟨a, Set.mem_univ _, ha⟩))
    fun {a b} hab => ?_, fun a => by simp [Coloring.mk]⟩
  split_ifs with ha hb hb
  · exact absurd (ha.trans hb.symm) hab.ne
  iterate 2 simp
  exact (Option.some_injective _).ne (C.valid ⟨⟨Set.mem_univ _, ha⟩, ⟨Set.mem_univ _, hb⟩, hab⟩)

lemma lt_ncard_range [Finite W] {G : SimpleGraph V} (hn : ¬G.Colorable k) (C : G.Coloring W) :
    k < (Set.range C).ncard := by
  by_contra h
  have := Fintype.ofFinite (Set.range C)
  exact hn ((Coloring.mk (G := G) (Set.rangeFactorization C) fun h e =>
    C.valid h (congrArg Subtype.val e)).colorable.mono
      (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega))

lemma isKCritical_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (i : H ≃g G)
    (hcol : G.Colorable (k+1)) (hnot : ¬ G.Colorable k) (hdeg : ∀ v, ∃ w, G.Adj v w)
    (hedge : ∀ u w, G.Adj u w → (G.deleteEdges {s(u, w)}).Colorable k) :
    Erdos917.IsKCritical H (k+1) := by
  have h : H.chromaticNumber = (k+1 : ℕ) := by
    rw [chromaticNumber_congr i]
    exact chromaticNumber_eq_iff_colorable_not_colorable.2 ⟨hcol, hnot⟩
  have lt {X : Type _} {K : SimpleGraph X} (hK : K.Colorable k) :
      K.chromaticNumber < H.chromaticNumber :=
    h ▸ hK.chromaticNumber_le.trans_lt (by exact_mod_cast k.lt_succ_self)
  have del u w (huw : H.Adj u w) : (H.deleteEdges {s(u, w)}).Colorable k :=
    (hedge _ _ (i.map_adj_iff.2 huw)).of_hom
      ⟨i, by simp [i.injective.eq_iff, i.map_adj_iff]⟩
  refine ⟨⟨h, fun v => ?_⟩, fun e => e.ind fun u w huw => lt (del u w huw)⟩
  obtain ⟨w, hw⟩ := hdeg (i v)
  have hw' : H.Adj v (i.symm w) := i.map_adj_iff.1 (by simpa)
  show _ < _
  rw [chromaticNumber_congr Subgraph.topIso]
  exact lt ((del _ _ hw').of_hom
    ⟨Subtype.val, fun {a b} h => deleteEdges_adj.2 ⟨h.2.2, fun e => by
      rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨-, e⟩
      exacts [a.2.2 e, b.2.2 e]⟩⟩)

end OMA.DiracJoin

open OMA.DiracJoin SimpleGraph Sum in
theorem OMA.solution : OMA.R_Erdos917_erdos_917_variants_three_dvd_R1.H2 := by
  rintro k₁ k₂ n₁ n₂ e₁ e₂ hk₁ hk₂ ⟨G,hG,rfl⟩ ⟨H,hH,rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a, k₁ = a+1 := ⟨k₁-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, k₂ = b+1 := ⟨k₂-1, by omega⟩
  have cG : G.Colorable (a+1) := chromaticNumber_le_iff_colorable.1 hG.1.1.le
  have cH : H.Colorable (b+1) := chromaticNumber_le_iff_colorable.1 hH.1.1.le
  have nG := (chromaticNumber_eq_iff_colorable_not_colorable.1 hG.1.1).2
  have nH := (chromaticNumber_eq_iff_colorable_not_colorable.1 hH.1.1).2
  refine ⟨(joinSum G H).map finSumFinEquiv.toEmbedding, ?_, ?_⟩
  · rw [Nat.add_add_add_comm]
    refine isKCritical_of_iso (k := a+b+1) (Iso.map _ _).symm
      ((joinSum_colorable cG cH).mono (by omega)) ?_ ?_ ?_
    · rintro ⟨C⟩
      have l := lt_ncard_range nG (C.comp ⟨inl, by simp [joinSum]⟩)
      have r := lt_ncard_range nH (C.comp ⟨inr, by simp [joinSum]⟩)
      have d : Disjoint (Set.range (C ∘ inl)) (Set.range (C ∘ inr)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨c, rfl⟩ ⟨d, hd⟩
        exact C.valid (show (joinSum G H).Adj (inl c) (inr d) by simp [joinSum]) hd.symm
      have := (Set.ncard_union_eq d).symm.trans_le (Set.ncard_le_card _)
      rw [Nat.card_fin] at this
      exact absurd (add_le_add (Nat.succ_le_of_lt l) (Nat.succ_le_of_lt r) |>.trans this) (by omega)
    · have : Nonempty (Fin n₁) := not_isEmpty_iff.1 fun _ => nG (.of_isEmpty a)
      have : Nonempty (Fin n₂) := not_isEmpty_iff.1 fun _ => nH (.of_isEmpty b)
      rintro (x|x)
      · exact ⟨inr (Classical.arbitrary _), by simp [joinSum]⟩
      · exact ⟨inl (Classical.arbitrary _), by simp [joinSum]⟩
    · have cross x y : ((joinSum G H).deleteEdges {s(inl x, inr y)}).Colorable (a+b+1) := by
        obtain ⟨C, hC⟩ := exists_coloring_none hG x
        obtain ⟨D, hD⟩ := exists_coloring_none hH y
        refine (Coloring.mk (Sum.elim (fun c => (C c).map (inl (β := Fin b)))
          (fun d => (D d).map inr)) ?_).colorable.mono (by simp)
        rintro (c|c) (d|d) h <;> simp [joinSum] at h ⊢
        · exact (Option.map_injective inl_injective).ne (C.valid h)
        · cases e : C c <;> cases f : D d <;> simp_all
        · cases e : C d <;> cases f : D c <;> simp_all
        · exact (Option.map_injective inr_injective).ne (D.valid h)
      rintro (x|x) (y|y) huw <;> simp [joinSum] at huw
      · exact ((joinSum_colorable (colorable_deleteEdge hG huw) cH).mono_left
          (by rintro (c|c) (d|d) <;> simp [joinSum])).mono (by omega)
      · exact cross x y
      · rw [Sym2.eq_swap]
        exact cross y x
      · exact ((joinSum_colorable cG (colorable_deleteEdge hH huw)).mono_left
          (by rintro (c|c) (d|d) <;> simp [joinSum])).mono (by omega)
  · rw [edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _), joinSum,
      edgeSet_sup, Set.ncard_union_eq (disjoint_edgeSet.2 (disjoint_iff_inf_le.2
        (by rintro (c|c) (d|d) <;> simp))), ← Nat.card_coe_set_eq (G ⊕g H).edgeSet,
      Nat.card_congr edgeSetSumEquiv, Nat.card_sum,
      Set.ncard_def (completeBipartiteGraph _ _).edgeSet, encard_edgeSet_completeBipartiteGraph]
    simp
