import OMAReductions.R_UnionClosed_union_closed_R5
import Mathlib

/-
Proof of `UnionClosed.union_closed.R5.H2` (Poonen 1992 / Reinhold 2000: finite rings of sets /
distributive lattices).

If `A` is closed under both union and intersection, pick a minimal nonempty member `X₀ ∈ A` and
any element `i ∈ X₀`. For every `Y ∈ A` with `i ∉ Y`, the intersection `X₀ ∩ Y` belongs to `A`
and is strictly smaller than `X₀`, so by minimality `X₀ ∩ Y = ∅` (`Disjoint Y X₀`). Therefore
`Y ↦ Y ∪ X₀` maps `{Y ∈ A | i ∉ Y}` injectively into `{Z ∈ A | i ∈ Z}` (recovering
`Y = (Y ∪ X₀) \ X₀`), giving `A.card ≤ 2 * freq(i)`.
-/

open Finset

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R5.H2 := by
  intro m A _ hA7 huc _ _ _ _ hinter
  let P := A.filter Finset.Nonempty
  have hPne : P.Nonempty := by
    have hA2 : 2 ≤ A.card := by omega
    have hne : (A.erase ∅).Nonempty := by
      refine Finset.card_pos.mp ?_
      by_cases h0 : ∅ ∈ A
      · rw [Finset.card_erase_of_mem h0]; omega
      · rw [Finset.erase_eq_of_notMem h0]; omega
    obtain ⟨X, hX⟩ := hne
    simp only [Finset.mem_erase] at hX
    exact ⟨X, Finset.mem_filter.mpr ⟨hX.2, Finset.nonempty_iff_ne_empty.mpr hX.1⟩⟩
  obtain ⟨X0, hX0P, hX0min⟩ := Finset.exists_min_image P Finset.card hPne
  have hX0A : X0 ∈ A := (Finset.mem_filter.mp hX0P).1
  have hX0ne : X0.Nonempty := (Finset.mem_filter.mp hX0P).2
  obtain ⟨i, hiX0⟩ := hX0ne
  let B := A.filter (fun Y => i ∉ Y)
  let C := A.filter (fun Y => i ∈ Y)
  have hdisj : ∀ Y ∈ B, Disjoint Y X0 := by
    intro Y hY
    simp only [B, Finset.mem_filter] at hY
    have hXYA : X0 ∩ Y ∈ A := hinter X0 hX0A Y hY.1
    have hsub : X0 ∩ Y ⊂ X0 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun heq => ?_⟩
      have : i ∈ X0 ∩ Y := by rw [heq]; exact hiX0
      exact hY.2 (Finset.mem_inter.mp this).2
    have hlt : (X0 ∩ Y).card < X0.card := Finset.card_lt_card hsub
    have hnotP : X0 ∩ Y ∉ P := fun hmem => by
      have := hX0min (X0 ∩ Y) hmem
      omega
    have hempty : X0 ∩ Y = ∅ := by
      by_contra hne
      exact hnotP (Finset.mem_filter.mpr ⟨hXYA, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
    exact hempty
  have hmaps : Set.MapsTo (fun Y => Y ∪ X0) (B : Set (Finset (Fin m))) C := by
    intro Y hY
    simp only [Finset.mem_coe, Finset.mem_filter, B, C] at hY ⊢
    exact ⟨huc Y hY.1 X0 hX0A, Finset.mem_union_right Y hiX0⟩
  have hinj : Set.InjOn (fun Y => Y ∪ X0) (B : Set (Finset (Fin m))) := by
    intro Y hY Z hZ hYZ
    have hdY : Disjoint Y X0 := hdisj Y (Finset.mem_coe.mp hY)
    have hdZ : Disjoint Z X0 := hdisj Z (Finset.mem_coe.mp hZ)
    have hdiff := congrArg (fun W => W \ X0) hYZ
    rw [Finset.union_sdiff_cancel_right hdY, Finset.union_sdiff_cancel_right hdZ] at hdiff
    exact hdiff
  have hle : B.card ≤ C.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hpart : C.card + B.card = A.card := Finset.card_filter_add_card_filter_not (fun Y => i ∈ Y)
  refine ⟨i, ?_⟩
  change (1 / 2 : ℚ) * A.card ≤ (C.card : ℚ)
  have hq : (A.card : ℚ) ≤ 2 * (C.card : ℚ) := by exact_mod_cast (by omega : A.card ≤ 2 * C.card)
  linarith
