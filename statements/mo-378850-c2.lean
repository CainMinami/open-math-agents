-- corrects: mo-378850
import Mathlib

/-!
MathOverflow 378850, Problem 2  https://mathoverflow.net/questions/378850

We give both conditional answers for the compact Boolean group. The small-base
hypothesis spells out 𝔲 < 𝔠 as in Taras Banakh's edit. No relative consistency
assertion is intended.
-/

namespace OMA.S_mo_378850_c2

open Cardinal Set
open scoped Cardinal

abbrev G := ℕ → Fin 2

def Affine (s : Set G) : Prop :=
  ∃ (H : AddSubgroup G) (x y : G), s = (fun h => x + h + y) '' (H : Set G)

def Covers (C : Set (Set G)) : Prop :=
  (∀ s ∈ C, Affine s ∧ IsNowhereDense s) ∧ ⋃₀ C = Set.univ

noncomputable def covA : Cardinal := sInf {κ : Cardinal | ∃ C : Set (Set G), Covers C ∧ #C = κ}

def SmallBase : Prop :=
  ∃ (U : Ultrafilter ℕ) (B : Set (Set ℕ)), (∀ s ∈ U, s.Infinite) ∧
    (∀ b ∈ B, b ∈ U) ∧ (∀ s ∈ U, ∃ b ∈ B, b ⊆ s) ∧ #B < 𝔠

theorem main : ((𝔠 : Cardinal.{0}) = ℵ_ 1 → covA = 𝔠) ∧ (SmallBase → covA < 𝔠) := by
  sorry

end OMA.S_mo_378850_c2
