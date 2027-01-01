import OMAStatements.S_mo_265354_c2

open Set OMA.S_mo_265354_c2

namespace FiberCriterion

variable {Y I : Type} [TopologicalSpace Y] {k : ℕ}

private lemma shrink (h : ¬ EssentialFamily Y k)
    (U : Fin (k+1) → Set Y) (hu : OpenCover U) :
    ∃ V : Fin (k+1) → Set Y, OpenCover V ∧ (∀ i, V i ⊆ U i) ∧
      ∀ y, ∃ i, y ∉ V i := by
  classical
  by_contra hn
  apply h
  refine ⟨fun i => (U i)ᶜ, fun i => (hu.1 i).isClosed_compl, ?_, ?_⟩
  · intro y
    obtain ⟨i, hi⟩ := hu.2 y
    exact ⟨i, fun hc => hc hi⟩
  · intro G hg hsub he
    by_contra hall
    push Not at hall
    exact hn ⟨fun i => (G i)ᶜ, ⟨fun i => (hg i).isOpen_compl, he⟩,
      fun i _ hx => by_contra fun hn' => hx (hsub i hn'), fun y => by
        obtain ⟨i, hi⟩ := hall y
        exact ⟨i, fun hc => hc hi⟩⟩

-- Adjoin all unselected opens to each selected open before shrinking.
private lemma eliminate (h : ¬ EssentialFamily Y k)
    (U : I → Set Y) (hu : OpenCover U) (e : Fin (k+1) ↪ I) :
    ∃ V : I → Set Y, OpenCover V ∧ (∀ i, V i ⊆ U i) ∧
      ∀ y, ∃ j, y ∉ V (e j) := by
  classical
  let D := ⋃ i ∈ (range e)ᶜ, U i
  have hd : IsOpen D := isOpen_biUnion fun i _ => hu.1 i
  have hc : OpenCover (fun j => U (e j) ∪ D) := by
    refine ⟨fun j => (hu.1 _).union hd, fun y => ?_⟩
    obtain ⟨i, hi⟩ := hu.2 y
    by_cases hi' : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi'
      exact ⟨j, Or.inl hi⟩
    · exact ⟨0, Or.inr (mem_iUnion₂.mpr ⟨i, hi', hi⟩)⟩
  obtain ⟨W, hw, hs, hm⟩ := shrink h _ hc
  let V := fun i => if hi : i ∈ range e then U i ∩ W hi.choose else U i
  have ve (j) : V (e j) = U (e j) ∩ W j := by
    have hj : e j ∈ range e := ⟨j, rfl⟩
    simp only [V, dif_pos hj, e.injective hj.choose_spec]
  refine ⟨V, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    dsimp [V]
    split
    · exact (hu.1 i).inter (hw.1 _)
    · exact hu.1 i
  · intro y
    by_cases hy : y ∈ D
    · obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hy
      exact ⟨i, by simpa only [V, dif_neg (show i ∉ range e from hi)] using hi'⟩
    · obtain ⟨j, hj⟩ := hw.2 y
      exact ⟨e j, by rw [ve]; exact ⟨(hs j hj).resolve_right hy, hj⟩⟩
  · intro i
    dsimp [V]
    split
    · exact inter_subset_left
    · exact Subset.rfl
  · intro y
    obtain ⟨j, hj⟩ := hm y
    exact ⟨j, by rw [ve]; exact fun hy => hj hy.2⟩

private lemma refineAll (h : ¬ EssentialFamily Y k)
    (U : I → Set Y) (hu : OpenCover U) (t : Finset (Fin (k+1) ↪ I)) :
    ∃ V : I → Set Y, OpenCover V ∧ (∀ i, V i ⊆ U i) ∧
      ∀ e ∈ t, ∀ y, ∃ j, y ∉ V (e j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨U, hu, fun _ => Subset.rfl, by simp⟩
  | @insert e t _ ih =>
    obtain ⟨W, hw, hs, hm⟩ := ih
    obtain ⟨V, hv, hvw, he⟩ := eliminate h W hw e
    refine ⟨V, hv, fun i => (hvw i).trans (hs i), ?_⟩
    intro f hf y
    rcases Finset.mem_insert.mp hf with rfl | ht
    · exact he y
    · obtain ⟨j, hj⟩ := hm f ht y
      exact ⟨j, fun hy => hj (hvw _ hy)⟩

private lemma upper (n : ℕ) (h : ¬ EssentialFamily Y (n+1)) :
    HasCoveringDimensionLE Y n := by
  classical
  intro I inst U hu
  obtain ⟨V, hv, hs, hm⟩ := refineAll h U hu Finset.univ
  exact ⟨I, inst, V, hv, fun i => ⟨i, hs i⟩, fun e => hm e (Finset.mem_univ _)⟩

private lemma lower (h : EssentialFamily Y k) : (k : ℕ∞) ≤ coveringDimension Y := by
  classical
  obtain ⟨F, hf, he, hall⟩ := h
  refine le_iInf fun n => le_iInf fun hn => ENat.natCast_le_natCast.mpr ?_
  by_contra! hlt
  obtain ⟨J, _, V, hv, hsub, hm⟩ := hn _ (fun i => (F i)ᶜ)
    ⟨fun i => (hf i).isOpen_compl, he⟩
  choose f hfin using hsub
  let W := fun i => ⋃ j ∈ {j | f j = i}, V j
  have hw (i) : IsOpen (W i) := isOpen_biUnion fun j _ => hv.1 j
  have hs (i) : F i ⊆ (W i)ᶜ := by
    intro y hy hy'
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp hy'
    change f j = i at hj
    subst i
    exact hfin j hj' hy
  have hc (y) : ∃ i, y ∉ (W i)ᶜ := by
    obtain ⟨j, hj⟩ := hv.2 y
    exact ⟨f j, fun hn' => hn' (mem_iUnion₂.mpr ⟨j, rfl, hj⟩)⟩
  obtain ⟨y, hy⟩ := hall _ (fun i => (hw i).isClosed_compl) hs hc
  have hp (i) : ∃ j, f j = i ∧ y ∈ V j := by
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (show y ∈ W i from not_not.mp (hy i))
    exact ⟨j, hj, hj'⟩
  choose g hg hg' using hp
  let emb : Fin (k+1) ↪ J := ⟨g, Function.LeftInverse.injective (g := f) hg⟩
  let e := (Fin.castLEEmb (show n+2 ≤ k+1 by omega)).trans emb
  obtain ⟨i, hi⟩ := hm e y
  exact hi (hg' _)

private lemma criterion [Nonempty Y] (k : ℕ) :
    EssentialFamily Y k ↔ (k : ℕ∞) ≤ coveringDimension Y := by
  refine ⟨lower, fun h => ?_⟩
  cases k with
  | zero =>
    refine ⟨fun _ => ∅, fun _ => isClosed_empty, fun _ => ⟨0, by simp⟩, ?_⟩
    intro G _ _ he
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨i, hi⟩ := he y
    exact ⟨y, fun j => (show i = j by omega) ▸ hi⟩
  | succ n =>
    by_contra hn
    have hb : coveringDimension Y ≤ (n : ℕ∞) :=
      iInf₂_le n (upper n hn)
    exact Nat.not_succ_le_self n (ENat.natCast_le_natCast.mp (h.trans hb))

private lemma splitBound (x y : ℕ∞) (k : ℕ) :
    (k : ℕ∞) ≤ x + y ↔ ∃ r s : ℕ, r + s = k ∧ (r : ℕ∞) ≤ x ∧ (s : ℕ∞) ≤ y := by
  constructor
  · intro h
    induction x using ENat.recTopCoe with
    | top => exact ⟨k, 0, by simp⟩
    | coe a =>
      induction y using ENat.recTopCoe with
      | top => exact ⟨0, k, by simp⟩
      | coe b =>
        rw [← ENat.natCast_add, ENat.natCast_le_natCast] at h
        exact ⟨min a k, k - min a k, by omega, ENat.natCast_le_natCast.mpr (by omega),
          ENat.natCast_le_natCast.mpr (by omega)⟩
  · rintro ⟨r, s, rfl, hr, hs⟩
    rw [ENat.natCast_add]
    exact add_le_add hr hs

private lemma characterize (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [Nonempty A] [Nonempty B] (F : B → Type) [∀ b, TopologicalSpace (F b)]
    [∀ b, Nonempty (F b)] :
    (coveringDimension A = coveringDimension B + ⨅ b, coveringDimension (F b)) ↔
      ∀ k : ℕ, EssentialFamily A k ↔
        ∃ r s : ℕ, r + s = k ∧ EssentialFamily B r ∧ ∀ b, EssentialFamily (F b) s := by
  simp only [criterion, ← le_iInf_iff, ← splitBound]
  constructor
  · intro h k
    rw [h]
  · intro h
    exact le_antisymm (ENat.forall_natCast_le_iff_le.mp fun k => (h k).mp)
      (ENat.forall_natCast_le_iff_le.mp fun k => (h k).mpr)

end FiberCriterion

theorem OMA.solution : type_of% @OMA.S_mo_265354_c2.main := by
  intro X _ _ _ n m ι S hs p B F
  have : Nonempty S := hs.to_subtype
  have : Nonempty B := (hs.image p).to_subtype
  have : ∀ b : B, Nonempty (F b) := by
    intro b
    obtain ⟨x, hx, he⟩ := b.property
    exact ⟨⟨x, hx, he⟩⟩
  exact FiberCriterion.characterize S B (fun b => ↥(F b))
