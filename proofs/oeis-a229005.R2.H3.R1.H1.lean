import OMAReductions.R_oeis_a229005_R2_H3_R1
import Mathlib

/-!
Apply Hall's theorem to the first neighborhood, adding one dummy choice
per allowable unmatched vertex. Each common neighbor may only choose
itself or a dummy. All other real choices lie outside the first
neighborhood. This prevents clashes between different routes even
when a route uses a common neighbor.
-/

open Finset

private lemma padJ {V : Type} [DecidableEq V] (E : V → V → Prop)
    (A C : Finset V) (k : ℕ)
    (cut : ∀ S ⊆ A \ C, ∀ T ⊆ C \ A, (∀ u ∈ S, ∀ v ∈ T, ¬ E u v) →
      S.card + T.card + k ≤ (A ∪ C).card) :
    ∃ r : A → V ⊕ Fin (A.card-k), Function.Injective r ∧
      ∀ a v, r a = Sum.inl v → v ∈ C ∧
        (a.val = v ∨ (a.val ∉ C ∧ v ∉ A ∧ E a.val v)) := by
  classical
  let D := Fin (A.card-k)
  let J : A → Finset (V ⊕ D) := fun a =>
    (C.filter fun v => a.val = v ∨ (a.val ∉ C ∧ v ∉ A ∧ E a.val v)).disjSum univ
  have hall : ∀ P : Finset A, P.card ≤ (P.biUnion J).card := by
    intro P
    rcases P.eq_empty_or_nonempty with h|⟨a₀,h₀⟩
    · simp [h]
    let L := P.image (fun a : A => a.val)
    let S := L \ C
    let M := L ∩ C
    let W := C \ A
    let Z := W.filter (fun v => ∃ u ∈ S, E u v)
    have sub : S ⊆ A \ C := by
      intro u hu
      obtain ⟨hl,hc⟩ := mem_sdiff.mp hu
      obtain ⟨a,_,rfl⟩ := mem_image.mp hl
      exact mem_sdiff.mpr ⟨a.property,hc⟩
    have no : ∀ u ∈ S, ∀ v ∈ W \ Z, ¬ E u v := by
      intro u hu v hv e
      obtain ⟨hw,hz⟩ := mem_sdiff.mp hv
      exact hz (mem_filter.mpr ⟨hw,u,hu,e⟩)
    have bd := cut S sub (W \ Z) sdiff_subset no
    have dj : Disjoint M Z := by
      apply disjoint_left.mpr
      intro u hu hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
      exact (mem_sdiff.mp (mem_filter.mp hz).1).2 a.property
    have subJ : (M ∪ Z).disjSum (univ : Finset D) ⊆ P.biUnion J := by
      rintro (v|d) h
      · rcases mem_union.mp (inl_mem_disjSum.mp h) with hm|hz
        · obtain ⟨hl,hc⟩ := mem_inter.mp hm
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
          exact mem_biUnion.mpr ⟨a,ha,inl_mem_disjSum.mpr (mem_filter.mpr ⟨hc,Or.inl rfl⟩)⟩
        · obtain ⟨hw,u,hu,e⟩ := mem_filter.mp hz
          obtain ⟨hc,hna⟩ := mem_sdiff.mp hw
          obtain ⟨hl,hnc⟩ := mem_sdiff.mp hu
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
          exact mem_biUnion.mpr ⟨a,ha,inl_mem_disjSum.mpr
            (mem_filter.mpr ⟨hc,Or.inr ⟨hnc,hna,e⟩⟩)⟩
      · exact mem_biUnion.mpr ⟨a₀,h₀,inr_mem_disjSum.mpr (mem_univ d)⟩
    have cap := card_le_card subJ
    rw [card_disjSum,card_union_of_disjoint dj,card_univ] at cap
    have size : Fintype.card D = A.card-k := Fintype.card_fin _
    have lcard : S.card + M.card = P.card := by
      rw [show S.card + M.card = L.card from card_sdiff_add_card_inter L C]
      exact card_image_of_injective _ Subtype.val_injective
    have zcard : (W \ Z).card + Z.card = W.card := by
      have subZ : Z ⊆ W := filter_subset _ _
      rw [card_sdiff_of_subset subZ,Nat.sub_add_cancel (card_le_card subZ)]
    have wcard : (A ∪ C).card = A.card + W.card := by
      have h := card_sdiff_add_card_inter C A
      rw [inter_comm] at h
      unfold W
      have := card_union_add_card_inter A C
      omega
    omega
  obtain ⟨r,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective J).mp hall
  refine ⟨r,inj,?_⟩
  intro a v e
  have h := mem a
  rw [e] at h
  exact mem_filter.mp (inl_mem_disjSum.mp h)

theorem OMA.solution : OMA.R_oeis_a229005_R2_H3_R1.H1 := by
  classical
  intro V _ E A C k hk cut
  obtain ⟨r,inj,mem⟩ := padJ E A C k cut
  let good : A → Prop := fun a => ∃ v, r a = Sum.inl v
  let L := univ.filter good
  let T := univ.filter fun a => ¬ good a
  have right : ∀ a : T, ∃ d, r a.val = Sum.inr d := by
    intro a
    have hn : ¬ good a.val := (mem_filter.mp a.property).2
    cases e : r a.val with
    | inr d => exact ⟨d,rfl⟩
    | inl v => exact False.elim (hn ⟨v,e⟩)
  choose d hd using right
  have di : Function.Injective d := by
    intro a b e
    apply Subtype.ext
    apply inj
    rw [hd,hd,e]
  have small := Fintype.card_le_of_injective d di
  rw [Fintype.card_coe,Fintype.card_fin] at small
  have add : L.card + T.card = A.card := by
    unfold L T
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card L by
      rw [Fintype.card_fin,Fintype.card_coe]
      omega)
  let a : Fin k → A := fun i => (e i).val
  have ai : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have left : ∀ i, ∃ v, r (a i) = Sum.inl v := fun i => (mem_filter.mp (e i).property).2
  choose g hg using left
  let f : Fin k → V := fun i => (a i).val
  have fi : Function.Injective f := fun _ _ h => ai (Subtype.ext h)
  have gi : Function.Injective g := by
    intro i j h
    apply ai
    apply inj
    rw [hg,hg,h]
  have cond (i : Fin k) : g i ∈ C ∧ (f i = g i ∨ (f i ∉ C ∧ g i ∉ A ∧ E (f i) (g i))) :=
    mem _ _ (hg i)
  have cross (i j : Fin k) (eq : f i = g j) : i = j := by
    rcases (cond j).2 with h|h
    · exact fi (eq.trans h.symm)
    · exact False.elim (h.2.1 (eq ▸ (show f i ∈ A from (a i).property)))
  refine ⟨f,g,?_,?_⟩
  · intro i
    exact ⟨(a i).property,(cond i).2.imp_right fun h => h.2.2,(cond i).1⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro v hv hv'
    simp only [mem_insert,mem_singleton] at hv hv'
    rcases hv with rfl|rfl <;> rcases hv' with h|h
    · exact ne (fi h)
    · exact ne (cross _ _ h)
    · exact ne (cross _ _ h.symm).symm
    · exact ne (gi h)
