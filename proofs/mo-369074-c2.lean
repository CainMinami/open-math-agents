import OMAStatements.S_mo_369074_c2

open Set
open scoped unitInterval

namespace OMA.S_mo_369074_c2

variable {X : Type} [TopologicalSpace X] {F : Set X}

/-- A single excursion can visit all prescribed values. -/
private theorem tour (h : IsPathConnected F) {ι : Type} (p : ι → X)
    (hp : ∀ i, p i ∈ F) (s : Finset ι) :
    ∃ a b : X, ∃ γ : Path a b, range γ ⊆ F ∧ ∀ i ∈ s, p i ∈ range γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := h.nonempty
    exact ⟨a, a, Path.refl a, range_subset_iff.mpr (fun _ => ha), by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a, b, γ, hγ, hs⟩ := ih
    have hb : b ∈ F := hγ ⟨1, γ.target⟩
    obtain ⟨δ, hδ⟩ := h.joinedIn b hb (p i) (hp i)
    refine ⟨a, p i, γ.trans δ, ?_⟩
    rw [Path.trans_range]
    refine ⟨union_subset hγ (range_subset_iff.mpr hδ), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inr ⟨1, δ.target⟩
    · exact Or.inl (hs j hj)

/-- Interpolate real parameters using one Urysohn function per closed set. -/
private theorem interpolate {Y : Type} [TopologicalSpace Y] [NormalSpace Y]
    {ι : Type} [Fintype ι] (A : ι → Set Y) (hc : ∀ i, IsClosed (A i))
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (t : ι → ℝ) :
    ∃ f : C(Y, ℝ), ∀ i, ∀ y ∈ A i, f y = t i := by
  classical
  have sep (i : ι) : ∃ u : C(Y, ℝ), (∀ y ∈ A i, u y = 1) ∧
      ∀ j, j ≠ i → ∀ y ∈ A j, u y = 0 := by
    let B := ⋃ j : {j // j ≠ i}, A j.val
    have hB : IsClosed B := isClosed_iUnion_of_finite (fun j => hc j.val)
    have hdis : Disjoint B (A i) := by
      apply Set.disjoint_left.mpr
      intro y hy hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hd j.property) hj hi
    obtain ⟨u, hu, hv, _⟩ := exists_continuous_zero_one_of_isClosed hB (hc i) hdis
    exact ⟨u, fun _ hy => hv hy, fun j hji _ hy => hu (mem_iUnion.mpr ⟨⟨j, hji⟩, hy⟩)⟩
  choose u hu hv using sep
  refine ⟨⟨fun y => ∑ i, t i * u i y, by fun_prop⟩, ?_⟩
  intro i y hy
  change ∑ j, t j * u j y = t i
  rw [Finset.sum_eq_single i]
  · rw [hu i y hy, mul_one]
  · intro j _ hji
    rw [hv j i (Ne.symm hji) y hy, mul_zero]
  · simp

private theorem specialize [CompactSpace X] [T0Space X] (hc : IsClosed F)
    (x : X) (hx : x ∈ F) : ∃ a ∈ F, IsClosed ({a} : Set X) ∧ JoinedIn F x a := by
  obtain ⟨a, ha, hca⟩ := (isClosed_closure (s := ({x} : Set X))).exists_closed_singleton
    ⟨x, subset_closure (mem_singleton x)⟩
  have haf := closure_minimal (singleton_subset_iff.mpr hx) hc ha
  exact ⟨a, haf, hca, (specializes_iff_mem_closure.mpr ha).joinedIn hx haf⟩

end OMA.S_mo_369074_c2

open OMA.S_mo_369074_c2

theorem OMA.solution : type_of% @OMA.S_mo_369074_c2.main := by
  intro X _ _ _
  constructor
  · intro h F hc hconn Y _ _ ι _ A p hA hd hp
    obtain ⟨a, b, γ, hγ, visit⟩ :=
      tour (h F hc hconn) p (fun i => (hp i).1) Finset.univ
    have hits (i : ι) : ∃ t : I, γ t = p i := visit i (Finset.mem_univ i)
    choose t ht using hits
    obtain ⟨f, hf⟩ := interpolate A hA hd (fun i => (t i : ℝ))
    refine ⟨γ.extend.comp f, ?_, ?_⟩
    · intro y
      apply hγ
      rw [← γ.extend_range]
      exact ⟨f y, rfl⟩
    · intro i y hy
      change γ.extend (f y) = p i
      rw [hf i y hy, γ.extend_extends', ht]
  · intro h F hc hconn
    refine isPathConnected_iff.mpr ⟨hconn.1, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, hca, hxa⟩ := specialize hc x hx
    obtain ⟨b, hb, hcb, hyb⟩ := specialize hc y hy
    let A : Bool → Set I := fun i => if i then {1} else {0}
    let p : Bool → X := fun i => if i then b else a
    have hA : ∀ i, IsClosed (A i) := by
      intro i
      cases i <;> exact isClosed_singleton
    have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
      intro i j hij
      cases i <;> cases j <;> simp [A] at hij ⊢
    have hp : ∀ i, p i ∈ F ∧ IsClosed ({p i} : Set X) := by
      rintro (_ | _)
      · exact ⟨ha, hca⟩
      · exact ⟨hb, hcb⟩
    obtain ⟨g, hg, he⟩ := h F hc hconn I Bool A p hA hd hp
    have hab : JoinedIn F a b :=
      ⟨⟨g, he false 0 rfl, he true 1 rfl⟩, hg⟩
    exact (hxa.trans hab).trans hyb.symm
