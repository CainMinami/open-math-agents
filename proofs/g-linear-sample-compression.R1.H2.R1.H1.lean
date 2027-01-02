import OMAReductions.R_g_linear_sample_compression_R1_H2_R1
import Mathlib.Topology.Compactness.Compact

-- Step g-linear-sample-compression.R1.H2.R1.H1: hypothesis H1 of reduction g-linear-sample-compression.R1.H2.R1
-- Credit: @fullstackzach

namespace OMA.GLinearSampleCompressionH1

open OMA.S_g_linear_sample_compression

private lemma finite_list_bool_le (k : ℕ) : Finite {l : List Bool // l.length ≤ k} := by
  let f : {l : List Bool // l.length ≤ k} → (Fin (k + 1) → Option Bool) :=
    fun l i => l.1[i.val]?
  refine Finite.of_injective f ?_
  intro a b hab
  apply Subtype.ext
  have hget : ∀ i (hi : i ≤ k), a.1[i]? = b.1[i]? :=
    fun i hi => congrFun hab ⟨i, Nat.lt_succ_of_le hi⟩
  have hlen : a.1.length = b.1.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hget a.1.length a.2
      rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_getElem hlt] at h1
      cases h1
    · have h1 := hget b.1.length b.2
      rw [List.getElem?_eq_getElem hgt, List.getElem?_eq_none le_rfl] at h1
      cases h1
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h1 := hget i (by have := a.2; omega)
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h1
  exact Option.some.inj h1

end OMA.GLinearSampleCompressionH1

theorem OMA.solution : OMA.R_g_linear_sample_compression_R1_H2_R1.H1 := by
  classical
  open OMA.S_g_linear_sample_compression in
  intro X H k hfin
  let Realizable : Sample X → Prop := fun S => ∃ h ∈ H, agrees h S
  let Large := {S : Sample X // k < S.card ∧ Realizable S}
  let Code : Large → Type := fun S =>
    {m : Sample X × List Bool // m.1 ⊆ S.val ∧ m.1.card + m.2.length ≤ k}
  have hFinCode : ∀ S : Large, Finite (Code S) := by
    intro S
    let g : Code S → {A : Sample X // A ∈ S.val.powerset} × {l : List Bool // l.length ≤ k} :=
      fun m => (⟨m.1.1, Finset.mem_powerset.mpr m.2.1⟩, ⟨m.1.2, by omega⟩)
    have : Finite {A : Sample X // A ∈ S.val.powerset} := S.val.powerset.finite_toSet.to_subtype
    have : Finite {l : List Bool // l.length ≤ k} := OMA.GLinearSampleCompressionH1.finite_list_bool_le k
    refine Finite.of_injective g ?_
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun x => x.1.val) hab
    · exact congrArg (fun x => x.2.val) hab
  let _ : ∀ S : Large, TopologicalSpace (Code S) := fun _ => ⊥
  have : ∀ S : Large, DiscreteTopology (Code S) := fun _ => ⟨rfl⟩
  have : ∀ S : Large, CompactSpace (Code S) := fun S => by
    have := hFinCode S
    infer_instance
  let Ω := ∀ S : Large, Code S
  let Pairs := {p : Large × Large // ∃ x a b, (x, a) ∈ p.1.val ∧ (x, b) ∈ p.2.val ∧ a ≠ b}
  let A : Pairs → Set Ω := fun p => {f : Ω | (f p.1.1).val ≠ (f p.1.2).val}
  have hClosed : ∀ p : Pairs, IsClosed (A p) := by
    intro p
    let proj : Ω → Code p.1.1 × Code p.1.2 := fun f => (f p.1.1, f p.1.2)
    have hcont : Continuous proj := (continuous_apply p.1.1).prodMk (continuous_apply p.1.2)
    have hEq : A p = proj ⁻¹' {q : Code p.1.1 × Code p.1.2 | q.1.val ≠ q.2.val} := rfl
    rw [hEq]
    exact (isClosed_discrete _).preimage hcont
  have hFIP : ∀ s : Finset Pairs, (⋂ p ∈ s, A p).Nonempty := by
    intro s
    let F₀ : Finset Large := s.image (fun p => p.1.1) ∪ s.image (fun p => p.1.2)
    let U : Finset X := F₀.biUnion (fun S => S.val.image Prod.fst)
    let emb : ↥U × Bool ↪ X × Bool :=
      ⟨fun z => (z.1.val, z.2), by
        intro a b h
        exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
    let push : Sample ↥U → Sample X := fun C => C.map emb
    let lift : Sample X → Sample ↥U := fun S =>
      (Finset.univ : Finset (↥U × Bool)).filter (fun z => emb z ∈ S)
    have hmemU : ∀ S ∈ F₀, ∀ z ∈ S.val, z.1 ∈ U := by
      intro S hS z hz
      exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
    have hpush_lift : ∀ S ∈ F₀, push (lift S.val) = S.val := by
      intro S hS
      ext ⟨x, b⟩
      simp only [push, lift, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨⟨⟨u, hu⟩, c⟩, hmem, heq⟩
        exact heq ▸ hmem
      · intro hmem
        exact ⟨(⟨x, hmemU S hS (x, b) hmem⟩, b), hmem, rfl⟩
    have hcard_lift : ∀ S ∈ F₀, (lift S.val).card = S.val.card := by
      intro S hS
      calc (lift S.val).card = (push (lift S.val)).card := (Finset.card_map emb).symm
        _ = S.val.card := congrArg Finset.card (hpush_lift S hS)
    let F : Finset (Sample ↥U) := F₀.image (fun S => lift S.val)
    have hFcond : ∀ S' ∈ F, k < S'.card ∧ ∃ h ∈ H, agrees (fun u : U => h u) S' := by
      intro S' hS'
      obtain ⟨S, hSF₀, rfl⟩ := Finset.mem_image.mp hS'
      refine ⟨by rw [hcard_lift S hSF₀]; exact S.2.1, ?_⟩
      obtain ⟨h, hhH, hhAg⟩ := S.2.2
      refine ⟨h, hhH, ?_⟩
      intro z hz
      simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, emb] at hz
      exact hhAg (z.1.val, z.2) hz
    obtain ⟨c, hcSub, hcSep⟩ := hfin U F hFcond
    let f : Ω := fun S =>
      if hS : S ∈ F₀ then
        let m := c (lift S.val)
        have hmemF : lift S.val ∈ F := Finset.mem_image.mpr ⟨S, hS, rfl⟩
        have hm := hcSub (lift S.val) hmemF
        ⟨(push m.1, m.2),
          ⟨by rw [← hpush_lift S hS]; exact Finset.map_subset_map.mpr hm.1,
           by simpa only [push, Finset.card_map] using hm.2⟩⟩
      else
        ⟨(∅, []), ⟨Finset.empty_subset _, by simp⟩⟩
    refine ⟨f, ?_⟩
    simp only [Set.mem_iInter]
    intro p hp
    have h1 : p.1.1 ∈ F₀ := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have h2 : p.1.2 ∈ F₀ := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    obtain ⟨x, a, b, hxa, hxb, hab⟩ := p.2
    have hxU : x ∈ U := hmemU p.1.1 h1 (x, a) hxa
    have hne : c (lift p.1.1.val) ≠ c (lift p.1.2.val) := by
      apply hcSep (lift p.1.1.val) (Finset.mem_image.mpr ⟨p.1.1, h1, rfl⟩)
        (lift p.1.2.val) (Finset.mem_image.mpr ⟨p.1.2, h2, rfl⟩)
      refine ⟨⟨x, hxU⟩, a, b, ?_, ?_, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
    show (f p.1.1).val ≠ (f p.1.2).val
    simp only [f, dif_pos h1, dif_pos h2]
    intro heq
    apply hne
    exact Prod.ext (Finset.map_injective emb (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  have hNonempty : (⋂ p : Pairs, A p).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : (Set.univ : Set Ω) ⊆ ⋃ p : Pairs, (A p)ᶜ := by
      intro f _
      by_contra hnot
      have hmem : f ∈ ⋂ p : Pairs, A p := by
        simp only [Set.mem_iInter]
        intro p
        by_contra hna
        exact hnot (Set.mem_iUnion.mpr ⟨p, hna⟩)
      rw [hempty] at hmem
      exact hmem
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p => (A p)ᶜ)
      (fun p => (hClosed p).isOpen_compl) hcov
    obtain ⟨f, hf⟩ := hFIP s
    have hfU : f ∈ ⋃ p ∈ s, (A p)ᶜ := hs (Set.mem_univ f)
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at hfU
    obtain ⟨p, hp, hna⟩ := hfU
    simp only [Set.mem_iInter] at hf
    exact hna (hf p hp)
  obtain ⟨f₀, hf₀⟩ := hNonempty
  simp only [Set.mem_iInter] at hf₀
  let encode : Sample X → Sample X × List Bool := fun S =>
    if h : k < S.card ∧ Realizable S then (f₀ ⟨S, h⟩).val else (S, [])
  have hEncSub : ∀ S, Realizable S → (encode S).1 ⊆ S := by
    intro S hR
    dsimp only [encode]
    split_ifs with h
    · exact (f₀ ⟨S, h⟩).2.1
    · exact Finset.Subset.rfl
  have hEncCard : ∀ S, Realizable S → (encode S).1.card + (encode S).2.length ≤ k := by
    intro S hR
    dsimp only [encode]
    split_ifs with h
    · exact (f₀ ⟨S, h⟩).2.2
    · have hle : S.card ≤ k := by
        by_contra hgt
        exact h ⟨by omega, hR⟩
      simpa using hle
  have hCompat : ∀ S T, Realizable S → Realizable T → encode S = encode T →
      ∀ x a b, (x, a) ∈ S → (x, b) ∈ T → a = b := by
    intro S T hRS hRT hEq x a b hxa hxb
    by_cases hS : k < S.card
    · by_cases hT : k < T.card
      · by_contra hab
        let p : Pairs := ⟨(⟨S, hS, hRS⟩, ⟨T, hT, hRT⟩), ⟨x, a, b, hxa, hxb, hab⟩⟩
        have hne : (f₀ ⟨S, hS, hRS⟩).val ≠ (f₀ ⟨T, hT, hRT⟩).val := hf₀ p
        dsimp only [encode] at hEq
        rw [dif_pos ⟨hS, hRS⟩, dif_pos ⟨hT, hRT⟩] at hEq
        exact hne hEq
      · have hTenc : encode T = (T, []) := dif_neg (fun h => hT h.1)
        have hTsubS : T ⊆ S := by
          have := hEncSub S hRS
          rw [hEq, hTenc] at this
          exact this
        obtain ⟨h, _, hhAg⟩ := hRS
        exact (hhAg (x, a) hxa).symm.trans (hhAg (x, b) (hTsubS hxb))
    · have hSenc : encode S = (S, []) := dif_neg (fun h => hS h.1)
      have hSsubT : S ⊆ T := by
        have := hEncSub T hRT
        rw [← hEq, hSenc] at this
        exact this
      obtain ⟨h, _, hhAg⟩ := hRT
      exact (hhAg (x, a) (hSsubT hxa)).symm.trans (hhAg (x, b) hxb)
  let decode : Sample X → List Bool → X → Bool := fun C bs x =>
    decide (∃ T : Sample X, Realizable T ∧ encode T = (C, bs) ∧ (x, true) ∈ T)
  refine ⟨encode, decode, ?_⟩
  intro S hRS
  refine ⟨hEncSub S hRS, hEncCard S hRS, ?_⟩
  rintro ⟨x, b⟩ hxb
  dsimp only [decode]
  cases b with
  | true =>
    exact decide_eq_true ⟨S, hRS, rfl, hxb⟩
  | false =>
    apply decide_eq_false
    rintro ⟨T, hRT, hEq, hxT⟩
    exact Bool.false_ne_true (hCompat S T hRS hRT hEq.symm x false true hxb hxT)
