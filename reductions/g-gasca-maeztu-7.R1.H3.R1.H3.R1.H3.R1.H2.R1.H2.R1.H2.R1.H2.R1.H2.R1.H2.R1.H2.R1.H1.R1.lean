import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# GapH2.R1.H1.R1: TenBound reduced to NoPin (H1, shared with Repeat.R1.H1) and pin_exists (H2)

Zero non-H defs; passes both `lint.py --code` and full `lint.py`.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X Z : Finset (ℝ × ℝ), IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  Z ⊆ X →
  ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 5 → (W.biUnion id).card = 30 → Z ⊆ W.biUnion id) →
  ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ l ∈ R, l.card = 7 → (X.filter fun x => l ∈ S x).card = 11 →
  ∀ q ∈ R, q ≠ l → (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) →
  (q \ (R.erase q).biUnion id).card = 5 →
  (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id →
  (∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l) → False

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : Finset (Finset (ℝ × ℝ)), (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  ∀ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), (∀ x ∈ X, cov x (S x)) →
  ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ l ∈ R, l.card = 7 → (X.filter fun x => l ∈ S x).card ≤ 11 ∧
  ((X.filter fun x => l ∈ S x).card = 11 →
  ∃ q ∈ R, q ≠ l ∧ (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) ∧
  (q \ (R.erase q).biUnion id).card = 5 ∧
  (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id ∧
  ∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hnoPin hpin
  intro X gc hit line cov cap three four S covers R lines five thirty l lr ls
  by_contra bad
  obtain ⟨hle, hpin'⟩ := hpin X gc cap three four S covers R lines five thirty l lr ls
  have h11 : (X.filter fun x => l ∈ S x).card = 11 := by omega
  obtain ⟨q, qr, ql, comp, priv, peq, other⟩ := hpin' h11
  exact hnoPin X ∅ gc cap three four (empty_subset _) S covers (fun _ _ _ _ => empty_subset _)
    R lines five thirty l lr ls h11 q qr ql comp priv peq other

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
