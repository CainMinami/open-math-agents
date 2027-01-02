import OMAStatements.S_arxiv_2106_00618_c2
import Mathlib

namespace SAUBound
open Cardinal Topology Set

/-- In a Hausdorff space the closure of a countable set has at most `2^𝔠` points. -/
private theorem card_closure {X : Type} [TopologicalSpace X] [T2Space X] (D : Set X)
    (hD : D.Countable) : #(closure D) ≤ 2 ^ 𝔠 := by
  have hc : Countable D := hD.to_subtype
  let F : closure D → Set (Set D) := fun x => {S | ∃ U ∈ 𝓝 (x : X), S = {d : D | (d : X) ∈ U}}
  have hF : Function.Injective F := by
    intro x y h
    by_contra hne
    have hne' : (x : X) ≠ y := fun e => hne (Subtype.ext e)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne'
    have h1 : {d : D | (d : X) ∈ U} ∈ F y := by
      rw [← h]; exact ⟨U, hU.mem_nhds hxU, rfl⟩
    obtain ⟨W, hW, e⟩ := h1
    obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.1 y.2 (W ∩ V) (Filter.inter_mem hW (hV.mem_nhds hyV))
    have h2 : (⟨z, hzD⟩ : D) ∈ {d : D | (d : X) ∈ U} := by rw [e]; exact hz.1
    exact (Set.disjoint_left.1 hUV h2) hz.2
  calc #(closure D) ≤ #(Set (Set D)) := mk_le_of_injective hF
    _ = 2 ^ (2 ^ #D : Cardinal) := by rw [mk_set, mk_set]
    _ ≤ 2 ^ (2 ^ ℵ₀ : Cardinal) := by
        have : #D ≤ ℵ₀ := mk_le_aleph0
        exact power_le_power_left two_ne_zero (power_le_power_left two_ne_zero this)
    _ = 2 ^ 𝔠 := by rw [two_power_aleph0]

private theorem big : ℵ₀ ≤ (2 ^ 𝔠 : Cardinal.{0}) :=
  aleph0_le_continuum.trans (cantor _).le

/-- The key bound: only the points in the closure of one infinite set need small neighbourhoods. -/
private theorem key {X : Type} [TopologicalSpace X] [T2Space X]
    (h : ∀ A B : Set X, IsClosed A → IsClosed B → A.Infinite → B.Infinite → (A ∩ B).Nonempty)
    (D : Set X) (hD : D.Infinite) (hs : ∀ x ∈ closure D, ∃ U ∈ 𝓝 x, #U ≤ 2 ^ 𝔠) :
    #X ≤ 2 ^ 𝔠 := by
  obtain ⟨D', hD'D, hD'i⟩ : ∃ D' ⊆ D, D'.Infinite ∧ D'.Countable := by
    obtain ⟨t, ht, h1, h2⟩ := hD.exists_subset_countable_infinite
    exact ⟨t, ht, h2, h1⟩
  have hF := card_closure D' hD'i.2
  have hs' : ∀ x : closure D', ∃ U ∈ 𝓝 (x : X), #U ≤ 2 ^ 𝔠 := fun x =>
    hs x (closure_mono hD'D x.2)
  choose U hU hUc using hs'
  set N : Set X := ⋃ x : closure D', U x with hN
  have hNc : #N ≤ 2 ^ 𝔠 := by
    refine (mk_iUnion_le _).trans ?_
    refine (mul_le_mul' hF (ciSup_le' hUc)).trans ?_
    rw [mul_eq_self big]
  have hfin : Nᶜ.Finite := by
    by_contra hinf
    obtain ⟨z, hz1, hz2⟩ := h (closure D') (closure Nᶜ) isClosed_closure isClosed_closure
      (hD'i.1.mono subset_closure) (Set.Infinite.mono subset_closure hinf)
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hz2 _ (hU ⟨z, hz1⟩)
    exact hy2 (Set.mem_iUnion.2 ⟨⟨z, hz1⟩, hy1⟩)
  calc #X = #N + #(Nᶜ : Set X) := (mk_sum_compl N).symm
    _ ≤ 2 ^ 𝔠 + 2 ^ 𝔠 := add_le_add hNc (hfin.lt_aleph0.le.trans big)
    _ = 2 ^ 𝔠 := add_eq_self big

end SAUBound

open SAUBound Cardinal Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618_c2.main := by
  intro X _ ⟨hT, _, h⟩
  have A : (∀ x : X, ∃ U ∈ 𝓝 x, #U ≤ 2 ^ 𝔠) → #X ≤ 2 ^ 𝔠 := by
    intro hs
    rcases finite_or_infinite X with hf | hi
    · exact (mk_le_aleph0 (α := X)).trans big
    · exact key h Set.univ Set.infinite_univ fun x _ => hs x
  refine ⟨A, fun hs => A fun x => ?_, fun ⟨D, hD, hd⟩ => ?_, fun hX D hD => ?_⟩
  · obtain ⟨U, hU, hc⟩ := hs x
    exact ⟨U, hU, hc.le_aleph0.trans big⟩
  · have := card_closure D hD
    rwa [hd.closure_eq, mk_univ] at this
  · by_contra hcon
    push Not at hcon
    exact absurd (key h D hD hcon) (not_le.2 hX)
