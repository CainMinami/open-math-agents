import OMAReductions.R_UnionClosed_union_closed_R5
import Mathlib

/-
Proof of `UnionClosed.union_closed.R5.H1` (Poonen 1992 two-pivot / 3-element trace-free theorem).

If a finite union-closed family `A` contains a set `S ∈ A` with two distinct elements `a, b ∈ S`
such that every member `X ∈ A` avoiding both `a` and `b` is disjoint from `S`, then `X ↦ X ∪ S`
maps `B = {X ∈ A | a ∉ X ∧ b ∉ X}` injectively into `C = {X ∈ A | a ∈ X ∧ b ∈ X}` (recovering
`X = (X ∪ S) \ S` by disjointness). Hence `|B| ≤ |C|`, which implies
`freq(a) + freq(b) = (|A| - |B|) + |C| ≥ |A|`, so at least one of `a, b` lies in at least `|A| / 2`
sets of `A`.
-/

open Finset

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R5.H1 := by
  intro m A _ _ huc _ _ _ _ hpiv
  obtain ⟨S, hS, a, b, haS, hbS, _, hdisj⟩ := hpiv
  let B := A.filter (fun X => a ∉ X ∧ b ∉ X)
  let C := A.filter (fun X => a ∈ X ∧ b ∈ X)
  have hmaps : Set.MapsTo (fun X => X ∪ S) (B : Set (Finset (Fin m))) C := by
    intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, B, C] at hX ⊢
    exact ⟨huc X hX.1 S hS, Finset.mem_union_right X haS, Finset.mem_union_right X hbS⟩
  have hinj : Set.InjOn (fun X => X ∪ S) (B : Set (Finset (Fin m))) := by
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_filter, B] at hX hY
    have hdX : Disjoint X S := hdisj X hX.1 hX.2.1 hX.2.2
    have hdY : Disjoint Y S := hdisj Y hY.1 hY.2.1 hY.2.2
    have hdiff := congrArg (fun Z => Z \ S) hXY
    rw [Finset.union_sdiff_cancel_right hdX, Finset.union_sdiff_cancel_right hdY] at hdiff
    exact hdiff
  have hle : B.card ≤ C.card := Finset.card_le_card_of_injOn _ hmaps hinj
  let Aa := A.filter (fun X => a ∈ X)
  let Ab := A.filter (fun X => b ∈ X)
  have hU : Aa ∪ Ab = A.filter (fun X => a ∈ X ∨ b ∈ X) := by
    ext X
    simp [Aa, Ab, and_or_left]
  have hI : Aa ∩ Ab = C := by
    ext X
    simp [Aa, Ab, C, and_left_comm, and_assoc]
  have hpart : (A.filter (fun X => a ∈ X ∨ b ∈ X)).card + B.card = A.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun X => a ∈ X ∨ b ∈ X)
    have hB : A.filter (fun X => ¬(a ∈ X ∨ b ∈ X)) = B := by
      ext X
      simp [B, not_or]
    rw [hB] at h1
    exact h1
  have hinc := Finset.card_union_add_card_inter Aa Ab
  rw [hU, hI] at hinc
  have hmax : A.card ≤ 2 * Aa.card ∨ A.card ≤ 2 * Ab.card := by omega
  rcases hmax with ha | hb
  · refine ⟨a, ?_⟩
    change (1 / 2 : ℚ) * A.card ≤ (Aa.card : ℚ)
    have hq : (A.card : ℚ) ≤ 2 * (Aa.card : ℚ) := by exact_mod_cast ha
    linarith
  · refine ⟨b, ?_⟩
    change (1 / 2 : ℚ) * A.card ≤ (Ab.card : ℚ)
    have hq : (A.card : ℚ) ≤ 2 * (Ab.card : ℚ) := by exact_mod_cast hb
    linarith
