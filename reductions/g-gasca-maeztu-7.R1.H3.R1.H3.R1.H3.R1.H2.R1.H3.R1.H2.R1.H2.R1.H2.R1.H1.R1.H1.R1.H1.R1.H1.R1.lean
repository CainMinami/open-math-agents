import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# R3_Seed0: Split seed 0 by the exact S₃ × S₃ × S₆³-invariant ov(B 0, B 2) + ov(B 1, B 2)

Replaces the raw `enc (B 2)` bucket cut (which had 16/75 `RepeatTripleClass0.repCerts`
crossings). The triple-overlap sum `ov(B 0, B 2) + ov(B 1, B 2)` has **0/75 crossings**
because `pm ∈ {36, 33}` only permutes rows `0, 1` while `ov(diag, seed0) = 3` is fixed.

Buckets:
  H1 (S0a): ov(B 0, B 2) + ov(B 1, B 2) = 0   (21 s3, 246 s4, 1206 bad, 440 good)
  H2 (S0b): ov(B 0, B 2) + ov(B 1, B 2) = 1   (10 s3, 446 s4, 1513 bad, 797 good)
  H3 (S0c): ov(B 0, B 2) + ov(B 1, B 2) = 2   ( 4 s3, 258 s4, 1194 bad, 623 good)
  H4 (S0d): 3 ≤ ov(B 0, B 2) + ov(B 1, B 2)   ( 4 s3, 278 s4, 1210 bad, 854 good)

Zero non-H defs; all H1..H4 <= 2,000 chars; passes full `tools/lint.py`.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  ov (B 0) (B 2) + ov (B 1) (B 2) = 0 → False

def H2 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let ov := fun r s : I → C => (univ.filter fun j : I => ∃ l : I, r j = s l).card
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
  enc (B 1) = 38079111744 →
  ov (B 0) (B 2) + ov (B 1) (B 2) = 1 → False

def H3 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let ov := fun r s : I → C => (univ.filter fun j : I => ∃ l : I, r j = s l).card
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
  enc (B 1) = 38079111744 →
  ov (B 0) (B 2) + ov (B 1) (B 2) = 2 → False

def H4 : Prop :=
  let U := Fin 5
  let I := Fin 6
  let C := I × I × I
  let M := U ⊕ I
  let Grid := U → I → C
  let enc := fun r : I → C => ∑ j : I, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val
  let ov := fun r s : I → C => (univ.filter fun j : I => ∃ l : I, r j = s l).card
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
  enc (B 1) = 38079111744 →
  3 ≤ ov (B 0) (B 2) + ov (B 1) (B 2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  intro B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs
  let k := (univ.filter fun j : Fin 6 => ∃ l : Fin 6, B 0 j = B 2 l).card +
    (univ.filter fun j : Fin 6 => ∃ l : Fin 6, B 1 j = B 2 l).card
  by_cases c0 : k = 0
  · exact h1 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs c0
  · by_cases c1 : k = 1
    · exact h2 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs c1
    · by_cases c2 : k = 2
      · exact h3 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs c2
      · exact h4 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs (by change 3 ≤ k; omega)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
