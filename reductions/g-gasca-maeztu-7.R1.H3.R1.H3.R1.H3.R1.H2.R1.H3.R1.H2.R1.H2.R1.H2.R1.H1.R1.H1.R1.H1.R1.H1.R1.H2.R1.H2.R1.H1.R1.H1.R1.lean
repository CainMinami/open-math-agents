import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# S0b_H2_H1_H1.R1: ov5 2..4-way split

Zero non-H defs; 2-4 pure-forall hypotheses (0 crossings); all H_i <= 2,000 chars.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let ov := fun r s : I → C => (univ.filter fun j : I => ∃ l : I, r j = s l).card
  ∀ B : Grid, ∀ H : M → C → Prop,
  let ov4 := ov (B 0) (B 2) + ov (B 1) (B 2) + ov (B 0) (B 3) + ov (B 1) (B 3) + ov (B 2) (B 3)
  let ov5 := ov4 + ov (B 0) (B 4) + ov (B 1) (B 4) + ov (B 2) (B 4) + ov (B 3) (B 4)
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
  enc (B 1) = 38079111744 →
  ov (B 0) (B 2) + ov (B 1) (B 2) = 1 →
  4 ≤ ov4 ∧ ov4 ≤ 5 →
  ov4 ≤ 4 →
  ov5 ≤ 8 →
  ov5 ≤ 5 → False

def H2 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let ov := fun r s : I → C => (univ.filter fun j : I => ∃ l : I, r j = s l).card
  ∀ B : Grid, ∀ H : M → C → Prop,
  let ov4 := ov (B 0) (B 2) + ov (B 1) (B 2) + ov (B 0) (B 3) + ov (B 1) (B 3) + ov (B 2) (B 3)
  let ov5 := ov4 + ov (B 0) (B 4) + ov (B 1) (B 4) + ov (B 2) (B 4) + ov (B 3) (B 4)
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
  enc (B 1) = 38079111744 →
  ov (B 0) (B 2) + ov (B 1) (B 2) = 1 →
  4 ≤ ov4 ∧ ov4 ≤ 5 →
  ov4 ≤ 4 →
  ov5 ≤ 8 →
  ov5 = 6 → False

def H3 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let ov := fun r s : I → C => (univ.filter fun j : I => ∃ l : I, r j = s l).card
  ∀ B : Grid, ∀ H : M → C → Prop,
  let ov4 := ov (B 0) (B 2) + ov (B 1) (B 2) + ov (B 0) (B 3) + ov (B 1) (B 3) + ov (B 2) (B 3)
  let ov5 := ov4 + ov (B 0) (B 4) + ov (B 1) (B 4) + ov (B 2) (B 4) + ov (B 3) (B 4)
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
  enc (B 1) = 38079111744 →
  ov (B 0) (B 2) + ov (B 1) (B 2) = 1 →
  4 ≤ ov4 ∧ ov4 ≤ 5 →
  ov4 ≤ 4 →
  ov5 ≤ 8 →
  ov5 = 7 → False

def H4 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let ov := fun r s : I → C => (univ.filter fun j : I => ∃ l : I, r j = s l).card
  ∀ B : Grid, ∀ H : M → C → Prop,
  let ov4 := ov (B 0) (B 2) + ov (B 1) (B 2) + ov (B 0) (B 3) + ov (B 1) (B 3) + ov (B 2) (B 3)
  let ov5 := ov4 + ov (B 0) (B 4) + ov (B 1) (B 4) + ov (B 2) (B 4) + ov (B 3) (B 4)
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
  enc (B 1) = 38079111744 →
  ov (B 0) (B 2) + ov (B 1) (B 2) = 1 →
  4 ≤ ov4 ∧ ov4 ≤ 5 →
  ov4 ≤ 4 →
  ov5 ≤ 8 →
  8 ≤ ov5 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  intro B H _pov4 _pov5 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs p0 p1 p2 p3
  let ov := fun r s : Fin 6 → Fin 6 × Fin 6 × Fin 6 => (univ.filter fun j : Fin 6 => ∃ l : Fin 6, r j = s l).card
  let ov4 : Nat := ov (B 0) (B 2) + ov (B 1) (B 2) + ov (B 0) (B 3) + ov (B 1) (B 3) + ov (B 2) (B 3)
  let ov5 : Nat := ov4 + ov (B 0) (B 4) + ov (B 1) (B 4) + ov (B 2) (B 4) + ov (B 3) (B 4)
  by_cases c1 : ov5 ≤ 5
  · exact h1 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs p0 p1 p2 p3 c1
  ·
    by_cases c2 : ov5 ≤ 6
    · exact h2 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs p0 p1 p2 p3 (by change ov5 = 6; omega)
    ·
      by_cases c3 : ov5 ≤ 7
      · exact h3 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs p0 p1 p2 p3 (by change ov5 = 7; omega)
      ·
        exact h4 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs p0 p1 p2 p3 (by change 8 ≤ ov5; omega)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
