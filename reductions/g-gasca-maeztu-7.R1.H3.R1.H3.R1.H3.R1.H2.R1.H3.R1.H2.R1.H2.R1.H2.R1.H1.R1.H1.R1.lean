import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Repeat.R1.H1.R1.H1.R1: NoScene reduced to canonical (diag, seed[0..5]) form

Zero non-H defs; both H1 and H2 <= 2,000 chars; passes full `tools/lint.py`.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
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
  (∃ i j k l, i ≠ k ∧ B i j = B k l) →
  enc (B 0) = 48929514048 →
  (enc (B 1) = 38079111744 ∨ enc (B 1) = 30428246592 ∨ enc (B 1) = 21972529728 ∨ enc (B 1) = 20630869632 ∨ enc (B 1) = 35797382784 ∨ enc (B 1) = 18483394176) → False

def H2 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let P := fun (B : Grid) (H : M → C → Prop) =>
    (∀ i : U, (∀ z : I, ∃ j, (B i j).1 = z) ∧ (∀ z : I, ∃ j, (B i j).2.1 = z) ∧ (∀ z : I, ∃ j, (B i j).2.2 = z)) ∧
    (∃ x y z : I → ℝ × ZMod 2, Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
      ∀ i j, x (B i j).1 + y (B i j).2.1 + z (B i j).2.2 = 0) ∧
    (∀ i w, w ≠ Sum.inl i → ∃ j, H w (B i j)) ∧
    (∀ i j, ¬ H (Sum.inl i) (B i j)) ∧
    (∀ i j k l, i ≠ k → B i j = B k l → ∃ a, H (Sum.inl a) (B i j)) ∧
    (∀ i j d, H (Sum.inl i) d → H (Sum.inl j) d → i = j) ∧
    (∀ w d e, H w d → H w e → (d.1 = e.1 ∨ d.2.1 = e.2.1 ∨ d.2.2 = e.2.2) → d = e) ∧
    (∀ w z d e, w ≠ z → H w d → H w e → H z d → H z e → d = e) ∧
    (∀ d e, (∃ i, ∀ k, k ≠ i → ∃ j, B k j = d) → (∃ i, ∀ k, k ≠ i → ∃ j, B k j = e) → d = e) ∧
    (∃ i j k l, i ≠ k ∧ B i j = B k l)
  ∀ B : Grid, ∀ H : M → C → Prop,
  P B H → ∃ D : Grid, ∃ G : M → C → Prop, P D G ∧ enc (D 0) = 48929514048 ∧ (enc (D 1) = 38079111744 ∨ enc (D 1) = 30428246592 ∨ enc (D 1) = 21972529728 ∨ enc (D 1) = 20630869632 ∨ enc (D 1) = 35797382784 ∨ enc (D 1) = 18483394176)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hcanon hto
  intro B H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨D, G, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, hd0, hd1⟩ :=
    hto B H ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact hcanon D G g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 hd0 hd1

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
