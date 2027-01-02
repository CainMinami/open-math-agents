import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# R3_Seed2: Split seed 2 by the exact S₃ × S₃ × S₆³-invariant ov(B 0, B 2) + ov(B 1, B 2)

Replaces the raw `enc (B 2)` bucket cut (which had 55/167 `RepeatTripleClass2.repCerts`
crossings). Because `ov(diag, seed1) = ov(diag, seed2) = 2`, the overlap sum
`ov(B 0, B 2) + ov(B 1, B 2)` has **0/167 crossings**, and both Seed-2 → Seed-1 targets
(`s3[46]`, `s3[51]`) have `ovsum = 2` and live cleanly inside `H2` (`S2b`).

Buckets:
  H1 (S2a): ov(B 0, B 2) + ov(B 1, B 2) ≤ 1   (71 s3, 360 s4, 1597 bad, 297 good)
  H2 (S2b): 2 ≤ ov(B 0, B 2) + ov(B 1, B 2)   (13 Seed-2 s3 + Seed-1 s3[46],s3[51] = 15 s3, 333 s4, 1119 bad, 303 good)

Zero non-H defs; both H1 and H2 <= 2,000 chars; passes full `tools/lint.py`.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
  enc (B 1) = 21972529728 →
  ov (B 0) (B 2) + ov (B 1) (B 2) ≤ 1 → False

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
  enc (B 1) = 21972529728 →
  2 ≤ ov (B 0) (B 2) + ov (B 1) (B 2) → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  intro B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs
  let k := (univ.filter fun j : Fin 6 => ∃ l : Fin 6, B 0 j = B 2 l).card +
    (univ.filter fun j : Fin 6 => ∃ l : Fin 6, B 1 j = B 2 l).card
  by_cases c1 : k ≤ 1
  · exact h1 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs c1
  · exact h2 B H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hd0 hs (by change 2 ≤ k; omega)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
