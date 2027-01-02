import OMAStatements.S_mo_117103_c2
import Mathlib

namespace P117103
open Set TopologicalSpace OMA.S_mo_117103_c2

lemma disc_iff {X : Type} [TopologicalSpace X] (D : Set X) :
    DiscreteTopology D ↔ ∀ x ∈ D, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ D → y = x := by
  rw [discreteTopology_subtype_iff']
  constructor
  · intro h x hx
    obtain ⟨U, hU, he⟩ := h x hx
    have hxU : x ∈ U ∩ D := he ▸ rfl
    exact ⟨U, hU, hxU.1, fun y hy hyD => by
      have : y ∈ U ∩ D := ⟨hy, hyD⟩
      rw [he] at this; exact this⟩
  · intro h x hx
    obtain ⟨U, hU, hxU, he⟩ := h x hx
    exact ⟨U, hU, Set.ext fun y => ⟨fun hy => he y hy.1 hy.2, by rintro rfl; exact ⟨hxU, hx⟩⟩⟩

/-- Lindelöf times compact is Lindelöf (tube lemma) -/
lemma lindelof_prod {X K : Type} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
    {s : Set X} (hs : IsLindelof s) : IsLindelof (s ×ˢ (univ : Set K)) := by
  refine isLindelof_of_countable_subcover ?_
  intro ι U hU hcov
  have key : ∀ x ∈ s, ∃ W : Set X, ∃ F : Finset ι, IsOpen W ∧ x ∈ W ∧
      W ×ˢ (univ : Set K) ⊆ ⋃ i ∈ F, U i := by
    intro x hx
    have hc : IsCompact (({x} : Set X) ×ˢ (univ : Set K)) := isCompact_singleton.prod isCompact_univ
    obtain ⟨F, hF⟩ := hc.elim_finite_subcover U hU
      ((prod_mono (singleton_subset_iff.2 hx) le_rfl).trans hcov)
    obtain ⟨W, V, hW, -, hxW, hV, hWV⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
      (isOpen_biUnion fun i (_ : i ∈ F) => hU i) hF
    exact ⟨W, F, hW, singleton_subset_iff.1 hxW, (prod_mono le_rfl hV).trans hWV⟩
  choose! W F hW hxW hWF using key
  obtain ⟨t, ht, hts, hst⟩ := hs.elim_nhds_subcover W (fun x hx => (hW x hx).mem_nhds (hxW x hx))
  refine ⟨⋃ x ∈ t, (F x : Set ι), ht.biUnion fun x _ => (F x).countable_toSet, ?_⟩
  rintro ⟨x, k⟩ ⟨hx, -⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hst hx)
  obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 (hWF y (hts y hy) (show (x, k) ∈ _ from ⟨hxy, trivial⟩))
  exact mem_iUnion₂.2 ⟨i, mem_iUnion₂.2 ⟨y, hy, hi⟩, hm⟩

/-- the condition gives all products with second countable compact spaces -/
lemma up {X : Type} [TopologicalSpace X] (h : SigmaDiscretelyLindelof X)
    (K : Type) [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] :
    DiscretelyLindelof (X × K) := by
  intro D hD
  rw [disc_iff] at hD
  rcases D.eq_empty_or_nonempty with rfl | ⟨⟨x0, k0⟩, _⟩
  · simp
  have hne : (countableBasis K).Nonempty := by
    obtain ⟨B, hB, _⟩ := (isBasis_countableBasis K).exists_subset_of_mem_open (mem_univ k0) isOpen_univ
    exact ⟨B, hB⟩
  obtain ⟨B, hB⟩ := (countable_countableBasis K).exists_eq_range hne
  let E : ℕ → Set X := fun n => {x | ∃ k ∈ B n, (x, k) ∈ D ∧
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ×ˢ B n, y ∈ D → y = (x, k)}
  have hE : ∀ n, DiscreteTopology (E n) := by
    intro n
    rw [disc_iff]
    rintro x ⟨k, hk, hkD, U, hU, hxU, hu⟩
    refine ⟨U, hU, hxU, ?_⟩
    rintro y hy ⟨k', hk', hD', -⟩
    exact congrArg Prod.fst (hu (y, k') ⟨hy, hk'⟩ hD')
  have hsub : D ⊆ (⋃ n, E n) ×ˢ (univ : Set K) := by
    rintro ⟨x, k⟩ hx
    obtain ⟨W, hW, hxW, hw⟩ := hD _ hx
    obtain ⟨U, V, hU, hV, hxU, hkV, hUV⟩ := isOpen_prod_iff.1 hW x k hxW
    obtain ⟨C, hC, hkC, hCV⟩ := (isBasis_countableBasis K).exists_subset_of_mem_open hkV hV
    rw [hB] at hC
    obtain ⟨n, rfl⟩ := hC
    refine ⟨mem_iUnion.2 ⟨n, k, hkC, hx, U, hU, hxU, ?_⟩, trivial⟩
    intro y hy hyD
    exact hw y (hUV ⟨hy.1, hCV hy.2⟩) hyD
  have hL := lindelof_prod (K := K) (h E hE)
  refine hL.of_isClosed_subset isClosed_closure ?_
  exact closure_minimal (hsub.trans (prod_mono subset_closure le_rfl))
    (isClosed_closure.prod isClosed_univ)

/-- a compact space with a sequence of pairwise separated points gives the converse -/
lemma down {X : Type} [TopologicalSpace X] {K : Type} [TopologicalSpace K] [CompactSpace K]
    (a : ℕ → K) (V : ℕ → Set K) (hV : ∀ n, IsOpen (V n)) (ha : ∀ n m, a m ∈ V n ↔ m = n)
    (h : DiscretelyLindelof (X × K)) : SigmaDiscretelyLindelof X := by
  intro D hD
  let E : Set (X × K) := {p | ∃ n, p.1 ∈ D n ∧ p.2 = a n}
  have hE : DiscreteTopology E := by
    rw [disc_iff]
    rintro ⟨x, k⟩ ⟨n, hx, hk⟩
    dsimp at hx hk
    subst hk
    obtain ⟨U, hU, hxU, hu⟩ := (disc_iff _).1 (hD n) x hx
    refine ⟨U ×ˢ V n, hU.prod (hV n), ⟨hxU, (ha n n).2 rfl⟩, ?_⟩
    rintro ⟨y, l⟩ ⟨hy, hl⟩ ⟨m, hm, hl'⟩
    dsimp at hy hl hm hl'
    subst hl'
    obtain rfl := (ha n m).1 hl
    rw [hu y hy hm]
  have h1 := (h E hE).image (f := Prod.fst) continuous_fst
  refine h1.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace _ isClosed_closure)
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  exact ⟨(x, a n), subset_closure ⟨n, hn, rfl⟩, rfl⟩

lemma down_omega {X : Type} [TopologicalSpace X] (h : DiscretelyLindelof (X × OnePoint ℕ)) :
    SigmaDiscretelyLindelof X := by
  refine down (fun n : ℕ => (n : OnePoint ℕ)) (fun n => (fun m : ℕ => (m : OnePoint ℕ)) '' {n})
    (fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete _)) ?_ h
  intro n m
  simp

lemma down_I {X : Type} [TopologicalSpace X] (h : DiscretelyLindelof (X × unitInterval)) :
    SigmaDiscretelyLindelof X := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  refine down (fun n : ℕ => (⟨1 / ((n : ℝ) + 1), by have := hpos n; positivity, by
      rw [div_le_one (hpos n)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith⟩ : unitInterval))
    (fun n => {t | 1 / ((n : ℝ) + 2) < (t : ℝ) ∧ (t : ℝ) * n < 1}) ?_ ?_ h
  · intro n
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt (continuous_subtype_val.mul continuous_const) continuous_const)
  · intro n m
    have hm := hpos m
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [mem_ofPred_eq]
    rw [div_lt_div_iff₀ h2 hm, div_mul_eq_mul_div, div_lt_one hm]
    constructor
    · rintro ⟨h1, h3⟩
      have h1' : (m : ℝ) < n + 1 := by linarith
      have h3' : (n : ℝ) < m + 1 := by linarith
      have a1 : m < n + 1 := by exact_mod_cast h1'
      have a2 : n < m + 1 := by exact_mod_cast h3'
      omega
    · rintro rfl
      constructor <;> linarith

end P117103

open P117103 OMA.S_mo_117103_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_117103_c2.main := by
  intro X _
  refine ⟨⟨fun h => up h _, down_I⟩, ⟨fun h => up h _, down_omega⟩,
    ⟨fun h K _ _ _ => up h K, fun h => down_I (h _)⟩⟩
