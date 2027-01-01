import OMAStatements.S_arxiv_2207_13455_c2
import Mathlib

namespace StackelAux

open Set Topology

/-- A compact set has a lexicographically least point for a well-ordered separating family. -/
lemma exists_lex_min {X I : Type} [TopologicalSpace X] [T2Space X] [LinearOrder I] [WellFoundedLT I]
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) (hs : ∀ x y, x ≠ y → ∃ i, f i x ≠ f i y)
    (F : Set X) (hF : IsCompact F) (hne : F.Nonempty) :
    ∃ m ∈ F, ∀ c ∈ F, c ≠ m → ∃ i, (∀ j < i, f j m = f j c) ∧ f i m < f i c := by
  classical
  let M : I → Set X := (wellFounded_lt (α := I)).fix (fun i M =>
    {x | x ∈ F ∧ (∀ j, ∀ h : j < i, x ∈ M j h) ∧
      ∀ y ∈ F, (∀ j, ∀ h : j < i, y ∈ M j h) → f i x ≤ f i y})
  have hM : ∀ i, M i = {x | x ∈ F ∧ (∀ j, j < i → x ∈ M j) ∧
      ∀ y ∈ F, (∀ j, j < i → y ∈ M j) → f i x ≤ f i y} := by
    intro i
    exact (wellFounded_lt (α := I)).fix_eq _ i
  have hanti : ∀ i j, j ≤ i → M i ⊆ M j := by
    intro i j hji x hx
    rcases hji.eq_or_lt with rfl | h
    · exact hx
    · rw [hM] at hx; exact hx.2.1 j h
  have hsub : ∀ i, M i ⊆ F := by
    intro i x hx; rw [hM] at hx; exact hx.1
  have inter : ∀ S : Set I, (∀ j ∈ S, IsClosed (M j) ∧ (M j).Nonempty) →
      (F ∩ ⋂ j ∈ S, M j).Nonempty := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
    · simpa using hne
    have : Nonempty S := ⟨⟨j0, hj0⟩⟩
    have h := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun j : S => M j) (fun a b => by
        rcases le_total a.1 b.1 with h | h
        · exact ⟨b, hanti _ _ h, subset_rfl⟩
        · exact ⟨a, subset_rfl, hanti _ _ h⟩) (fun j => (hS j j.2).2)
        (fun j => hF.of_isClosed_subset (hS j j.2).1 (hsub _)) (fun j => (hS j j.2).1)
    obtain ⟨x, hx⟩ := h
    simp only [mem_iInter] at hx
    refine ⟨x, hsub _ (hx ⟨j0, hj0⟩), ?_⟩
    simp only [mem_iInter]
    exact fun j hj => hx ⟨j, hj⟩
  have key : ∀ i, IsClosed (M i) ∧ (M i).Nonempty := by
    intro i
    induction i using (wellFounded_lt (α := I)).induction with
    | _ i ih =>
      have hD := inter {j | j < i} (fun j hj => ih j hj)
      have hcl : IsClosed (F ∩ ⋂ j ∈ {j | j < i}, M j) :=
        hF.isClosed.inter (isClosed_biInter fun j hj => (ih j hj).1)
      have hDc : IsCompact (F ∩ ⋂ j ∈ {j | j < i}, M j) := hF.of_isClosed_subset hcl inter_subset_left
      obtain ⟨m, hm, hmin⟩ := hDc.exists_isMinOn hD (hf i).continuousOn
      have hmem : ∀ y, y ∈ (F ∩ ⋂ j ∈ {j | j < i}, M j) ↔ y ∈ F ∧ ∀ j, j < i → y ∈ M j := by
        intro y; simp
      have hmin' : ∀ y, y ∈ (F ∩ ⋂ j ∈ {j | j < i}, M j) → f i m ≤ f i y := fun y hy => hmin hy
      have heq : M i = (F ∩ ⋂ j ∈ {j | j < i}, M j) ∩ {x | f i x ≤ f i m} := by
        rw [hM]
        ext x
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨(hmem x).2 ⟨h1, h2⟩, h3 m ((hmem m).1 hm).1 ((hmem m).1 hm).2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨((hmem x).1 h1).1, ((hmem x).1 h1).2,
            fun y hy hy' => le_trans h2 (hmin' y ((hmem y).2 ⟨hy, hy'⟩))⟩
      rw [heq]
      exact ⟨hcl.inter (isClosed_le (hf i) continuous_const), ⟨m, hm, le_refl (f i m)⟩⟩
  obtain ⟨m, hmF, hm⟩ := inter univ (fun j _ => key j)
  simp only [mem_iInter, mem_univ, true_imp_iff] at hm
  refine ⟨m, hmF, fun c hc hcm => ?_⟩
  have hex := hs c m hcm
  let i := (wellFounded_lt (α := I)).min {i | f i c ≠ f i m} hex
  have hi : f i c ≠ f i m := (wellFounded_lt (α := I)).min_mem {i | f i c ≠ f i m} hex
  have hlt : ∀ j < i, f j m = f j c := by
    intro j hj
    by_contra h
    exact (wellFounded_lt (α := I)).not_lt_min {i | f i c ≠ f i m} (x := j) (fun h' => h h'.symm) hj
  have hcM : ∀ j, j < i → c ∈ M j := by
    intro j
    induction j using (wellFounded_lt (α := I)).induction with
    | _ j ih =>
      intro hj
      have hmj := hm j
      rw [hM] at hmj ⊢
      refine ⟨hc, fun k hk => ih k hk (hk.trans hj), fun y hy hy' => ?_⟩
      rw [← hlt j hj]; exact hmj.2.2 y hy hy'
  have hmi := hm i
  rw [hM] at hmi
  exact ⟨i, hlt, lt_of_le_of_ne (hmi.2.2 c hc hcM) (Ne.symm hi)⟩

lemma compact_stackel (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    OMA.S_arxiv_2207_13455_c2.IsStackelCompact X := by
  classical
  obtain ⟨I, f, hf, hs⟩ : ∃ (I : Type) (f : I → X → ℝ), (∀ i, Continuous (f i)) ∧
      ∀ x y, x ≠ y → ∃ i, f i x ≠ f i y := by
    refine ⟨C(X, ℝ), fun i x => i x, fun i => i.continuous, fun x y hxy => ?_⟩
    obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (by simpa using hxy)
    refine ⟨g, ?_⟩
    have h0 : g x = 0 := hg0 rfl
    have h1 : g y = 1 := hg1 rfl
    simp [h0, h1]
  obtain ⟨_, _⟩ := exists_wellFoundedLT I
  let φ : X → Lex (I → ℝ) := fun x => toLex (fun i => f i x)
  have hinj : Function.Injective φ := by
    intro x y h
    by_contra hxy
    obtain ⟨i, hi⟩ := hs x y hxy
    exact hi (congrFun (toLex.injective h) i)
  refine ⟨fun x y => φ x ≤ φ y, ?_, fun F hF hne => ⟨?_, ?_⟩⟩
  · exact { refl := fun x => le_refl _, trans := fun x y z => le_trans,
            antisymm := fun x y h1 h2 => hinj (le_antisymm h1 h2), total := fun x y => le_total _ _ }
  · obtain ⟨m, hm, h⟩ := exists_lex_min f hf hs F hF.isCompact hne
    refine ⟨m, hm, fun c hc => ?_⟩
    by_cases hcm : c = m
    · rw [hcm]
    · obtain ⟨i, h1, h2⟩ := h c hc hcm
      exact le_of_lt (show φ m < φ c from ⟨i, h1, h2⟩)
  · obtain ⟨m, hm, h⟩ := exists_lex_min (fun i x => - f i x) (fun i => (hf i).neg)
      (fun x y hxy => (hs x y hxy).imp fun i hi h => hi (neg_injective h)) F hF.isCompact hne
    refine ⟨m, hm, fun c hc => ?_⟩
    by_cases hcm : c = m
    · rw [hcm]
    · obtain ⟨i, h1, h2⟩ := h c hc hcm
      exact le_of_lt (show φ c < φ m from
        ⟨i, fun j hj => (neg_injective (h1 j hj)).symm, neg_lt_neg_iff.1 h2⟩)

lemma stackel_cc (X : Type) [TopologicalSpace X] [T2Space X]
    (h : OMA.S_arxiv_2207_13455_c2.IsStackelCompact X) : CountablyCompactSpace X := by
  classical
  obtain ⟨le, hle, H⟩ := h
  let : LinearOrder X :=
    { le := le, le_refl := hle.refl, le_trans := hle.trans, le_antisymm := hle.antisymm,
      le_total := hle.total, toDecidableLE := Classical.decRel _ }
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_infinite_subset_has_accPt]
  intro B _ hB
  by_contra hno
  push Not at hno
  have hcl : ∀ C ⊆ B, IsClosed C := by
    intro C hC
    rw [isClosed_iff_accPt]
    intro a ha
    exact absurd (ha.mono (Filter.principal_mono.2 hC)) (hno a (mem_univ a))
  have h1 : WellFoundedLT B := ⟨WellFounded.wellFounded_iff_has_min.2 fun S hS => by
    obtain ⟨⟨a, ha, h⟩, -⟩ := H (Subtype.val '' S) (hcl _ (by rintro _ ⟨x, -, rfl⟩; exact x.2))
      (hS.image _)
    obtain ⟨a, ha, rfl⟩ := ha
    exact ⟨a, ha, fun x hx => not_lt_of_ge (show a.1 ≤ x.1 from h _ ⟨x, hx, rfl⟩)⟩⟩
  have h2 : WellFoundedGT B := ⟨WellFounded.wellFounded_iff_has_min.2 fun S hS => by
    obtain ⟨-, ⟨a, ha, h⟩⟩ := H (Subtype.val '' S) (hcl _ (by rintro _ ⟨x, -, rfl⟩; exact x.2))
      (hS.image _)
    obtain ⟨a, ha, rfl⟩ := ha
    exact ⟨a, ha, fun x hx => not_lt_of_ge (show x.1 ≤ a.1 from h _ ⟨x, hx, rfl⟩)⟩⟩
  exact hB (Set.finite_coe_iff.1 (Finite.of_wellFoundedLT_wellFoundedGT B))

end StackelAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_13455_c2.main := by
  intro X _ _ hX
  have key : CountablyCompactSpace X → CompactSpace X := by
    intro h
    rcases hX with hL | hM
    · exact LindelofSpace.compactSpace
    · let := TopologicalSpace.metrizableSpaceMetric X
      have h1 : IsSeqCompact (Set.univ : Set X) :=
        IsCountablyCompact.isSeqCompact (isCountablyCompact_univ_iff.2 h)
      exact ⟨h1.isCompact⟩
  have a : OMA.S_arxiv_2207_13455_c2.IsStackelCompact X → CountablyCompactSpace X :=
    StackelAux.stackel_cc X
  have b : CompactSpace X → OMA.S_arxiv_2207_13455_c2.IsStackelCompact X := by
    intro h; exact StackelAux.compact_stackel X
  exact ⟨⟨a, fun h => b (key h)⟩, ⟨fun h => key (a h), b⟩⟩
