import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# GapH3.R1.H1.R1.H1.R1: NoPin reduced to pure-Mathlib NoScene (H1) and pin_to_scene (H2)

Zero non-H defs; passes both `lint.py --code` and full `lint.py`.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  ∀ B : Grid, ∀ H : M → C → Prop,
  (∀ i : U, (∀ z : I, ∃ j, (B i j).1 = z) ∧ (∀ z : I, ∃ j, (B i j).2.1 = z) ∧ (∀ z : I, ∃ j, (B i j).2.2 = z)) →
  (∃ x y z : I → ℝ × ZMod 2, Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
    ∀ i j, x (B i j).1 + y (B i j).2.1 + z (B i j).2.2 = 0) →
  (∀ i w, w ≠ Sum.inl i → ∃ j, H w (B i j)) →
  (∀ i j, ¬ H (Sum.inl i) (B i j)) →
  (∀ i j k l, i ≠ k → B i j = B k l → ∃ a, H (Sum.inl a) (B i j)) →
  (∀ i j d, H (Sum.inl i) d → H (Sum.inl j) d → i = j) →
  (∀ w d e, H w d → H w e → (d.1 = e.1 ∨ d.2.1 = e.2.1 ∨ d.2.2 = e.2.2) → d = e) →
  (∀ w z d e, w ≠ z → H w d → H w e → H z d → H z e → d = e) →
  (∀ d e, (∃ i, ∀ k, k ≠ i → ∃ j, B k j = d) → (∃ i, ∀ k, k ≠ i → ∃ j, B k j = e) → d = e) →
  (∃ i j k l, i ≠ k ∧ B i j = B k l) → False

def H2 : Prop :=
  let T := Finset (ℝ × ℝ)
  let U := Finset T
  let C := Fin 6 × Fin 6 × Fin 6
  ∀ X Z : T, IsGC 7 X →
  let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
  let cov := fun x (S : U) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
  (∀ l, line l → l.card ≤ 7) →
  (∀ W : U, (∀ l ∈ W, line l) → W.card = 3 → (W.biUnion id).card ≤ 20) →
  (∀ W : U, (∀ l ∈ W, line l) → W.card ≤ 4 → (W.biUnion id).card ≤ 25) →
  Z ⊆ X →
  ∀ S : (ℝ × ℝ) → U, (∀ x ∈ X, cov x (S x)) →
  (∀ W : U, (∀ l ∈ W, line l) → W.card = 5 → (W.biUnion id).card = 30 → Z ⊆ W.biUnion id) →
  ∀ R : U, (∀ l ∈ R, line l) → R.card = 5 → (R.biUnion id).card = 30 →
  ∀ l ∈ R, l.card = 7 → (X.filter fun x => l ∈ S x).card = 11 →
  ∀ q ∈ R, q ≠ l → (R.erase q).biUnion id = X \ (X.filter fun x => l ∈ S x) →
  (q \ (R.erase q).biUnion id).card = 5 →
  (R.biUnion id).filter (fun x => l ∈ S x) = q \ (R.erase q).biUnion id →
  (∀ m ∈ (R.erase q).erase l, (m \ l).card = 6 ∧ m \ ((R.erase q).erase m).biUnion id = m \ l) →
  ∃ B : Fin 5 → Fin 6 → C, ∃ H : (Fin 5 ⊕ Fin 6) → C → Prop,
  (∀ i, (∀ z, ∃ j, (B i j).1 = z) ∧ (∀ z, ∃ j, (B i j).2.1 = z) ∧ (∀ z, ∃ j, (B i j).2.2 = z)) ∧
  (∃ x y z : Fin 6 → ℝ × ZMod 2, Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
    ∀ i j, x (B i j).1 + y (B i j).2.1 + z (B i j).2.2 = 0) ∧
  (∀ i w, w ≠ Sum.inl i → ∃ j, H w (B i j)) ∧
  (∀ i j, ¬ H (Sum.inl i) (B i j)) ∧
  (∀ i j k l, i ≠ k → B i j = B k l → ∃ a, H (Sum.inl a) (B i j)) ∧
  (∀ i j d, H (Sum.inl i) d → H (Sum.inl j) d → i = j) ∧
  (∀ w d e, H w d → H w e → (d.1 = e.1 ∨ d.2.1 = e.2.1 ∨ d.2.2 = e.2.2) → d = e) ∧
  (∀ w z d e, w ≠ z → H w d → H w e → H z d → H z e → d = e) ∧
  (∀ d e, (∃ i, ∀ k, k ≠ i → ∃ j, B k j = d) → (∃ i, ∀ k, k ≠ i → ∃ j, B k j = e) → d = e) ∧
  (∃ i j k l, i ≠ k ∧ B i j = B k l)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro hnoScene hpinToScene
  intro X Z gc hit line cov cap three four sub S covers common R lines five thirty l lr ls h11 q qr ql comp priv peq other
  obtain ⟨B, H, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hpinToScene X Z gc cap three four sub S covers common R lines five thirty l lr ls h11 q qr ql comp priv peq other
  exact hnoScene B H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
