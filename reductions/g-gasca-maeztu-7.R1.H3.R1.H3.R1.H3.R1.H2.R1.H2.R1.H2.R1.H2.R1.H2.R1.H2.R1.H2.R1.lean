import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# GapH2 (g-gasca-maeztu-7.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2) reduced to pure-Mathlib TenBound (H1) and three_of_cap_flat (H2)

Zero non-H defs; passes both `lint.py --code` and full `lint.py`.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  let P := ℝ × ℝ
  let T := Finset P
  let U := Finset T
  ∀ X : T, IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : P) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : U) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ F : U, (∀ l ∈ F, line l) → F.card = 3 → (F.biUnion id).card ≤ 20) →
  (∀ F : U, (∀ l ∈ F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
  ∀ S : P → U, (∀ x ∈ X, cov x (S x)) →
  ∀ R : U, (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ p ∈ R, p.card = 7 → (X.filter fun x => p ∈ S x).card ≤ 10

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), ∀ line : Finset (ℝ × ℝ) → Prop,
  (∀ l, line l → l.card ≤ 7) →
  (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
    Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
  ∀ F : Finset (Finset (ℝ × ℝ)), (∀ l ∈ F, line l) →
    F.card = 3 → (F.biUnion id).card ≤ 20

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ten hthree
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  dsimp only
  intro X gc u _ cap flat four D _ hDlines hDcard hD30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hS peak
  obtain ⟨t, htD, ht7, h11, _, _⟩ := peak
  have hlim := ten X gc cap (hthree X _ cap flat) four S hS D hDlines hDcard hD30 t htD ht7
  omega

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
