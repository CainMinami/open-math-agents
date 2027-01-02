import OMAReductions.R_oeis_a176549_R1_H2_R1_H1_R1
import Mathlib

/-!
# Lucas-Lehmer residue for exponent 429661

The Mersenne folding step and the checkpoint scheme follow @ErwinTxp
(reduction oeis-a176549.R1.H1.R1.H1.R1) and the proof of
oeis-a176549.R1.H1.R1.H1.R1.H1. Each checkpoint is elaborated to a numeral
so that checking a block only requires reducing that block.
-/

namespace LL429661
open LucasLehmer LucasLehmer.norm_num_ext

/-- The p-bit fold replaces reduction of a double-length number by a shift, a mask,
    and reduction of a sum of two shorter numbers (Mathlib `modEq_mersenne`). -/
private def block (p q : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    let z := (block p q x k)^2 + (q-2)
    ((z >>> p) + (z &&& q)) % q

private theorem advance (p q m i x : ℕ) (hq : q = 2^p-1) (hx : x = sModNat q m) :
    block p q x i = sModNat q (m+i) := by
  subst q
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [show m + i.succ = (m+i)+1 from rfl, sModNat, block, ih]
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    exact (modEq_mersenne _ _).symm

private theorem joinBlocks (p q m i x y : ℕ) (hq : q = 2^p-1)
    (hx : x = sModNat q m) (hy : y = block p q x i) :
    y = sModNat q (m+i) :=
  hy.trans (advance p q m i x hq hx)

/-- Keep the value as a numeral so later blocks only refer to their own input. -/
private def pack {x y : ℕ} (h : x = y) : {v : ℕ // v = y} := ⟨x,h⟩

private def q : ℕ := (1 <<< 429661) - 1
private theorem shift_modulus (n : ℕ) : (1 <<< n)-1 = 2^n-1 := by
  rw [Nat.shiftLeft_eq, one_mul]

private theorem modulus : q = 2^429661-1 := shift_modulus 429661

private theorem init : 4 = sModNat q 0 := by
  rw [sModNat]
  decide +kernel

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r0 : {v : ℕ // v = block 429661 q 4 1400} := by
  have h := Eq.refl (block 429661 q 4 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h0 : r0.val = sModNat q 1400 :=
  joinBlocks 429661 q 0 1400 4 r0.val modulus init r0.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r1 : {v : ℕ // v = block 429661 q r0.val 1400} := by
  have h := Eq.refl (block 429661 q r0.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h1 : r1.val = sModNat q 2800 :=
  joinBlocks 429661 q 1400 1400 r0.val r1.val modulus h0 r1.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r2 : {v : ℕ // v = block 429661 q r1.val 1400} := by
  have h := Eq.refl (block 429661 q r1.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h2 : r2.val = sModNat q 4200 :=
  joinBlocks 429661 q 2800 1400 r1.val r2.val modulus h1 r2.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r3 : {v : ℕ // v = block 429661 q r2.val 1400} := by
  have h := Eq.refl (block 429661 q r2.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h3 : r3.val = sModNat q 5600 :=
  joinBlocks 429661 q 4200 1400 r2.val r3.val modulus h2 r3.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r4 : {v : ℕ // v = block 429661 q r3.val 1400} := by
  have h := Eq.refl (block 429661 q r3.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h4 : r4.val = sModNat q 7000 :=
  joinBlocks 429661 q 5600 1400 r3.val r4.val modulus h3 r4.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r5 : {v : ℕ // v = block 429661 q r4.val 1400} := by
  have h := Eq.refl (block 429661 q r4.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h5 : r5.val = sModNat q 8400 :=
  joinBlocks 429661 q 7000 1400 r4.val r5.val modulus h4 r5.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r6 : {v : ℕ // v = block 429661 q r5.val 1400} := by
  have h := Eq.refl (block 429661 q r5.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h6 : r6.val = sModNat q 9800 :=
  joinBlocks 429661 q 8400 1400 r5.val r6.val modulus h5 r6.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r7 : {v : ℕ // v = block 429661 q r6.val 1400} := by
  have h := Eq.refl (block 429661 q r6.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h7 : r7.val = sModNat q 11200 :=
  joinBlocks 429661 q 9800 1400 r6.val r7.val modulus h6 r7.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r8 : {v : ℕ // v = block 429661 q r7.val 1400} := by
  have h := Eq.refl (block 429661 q r7.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h8 : r8.val = sModNat q 12600 :=
  joinBlocks 429661 q 11200 1400 r7.val r8.val modulus h7 r8.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r9 : {v : ℕ // v = block 429661 q r8.val 1400} := by
  have h := Eq.refl (block 429661 q r8.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h9 : r9.val = sModNat q 14000 :=
  joinBlocks 429661 q 12600 1400 r8.val r9.val modulus h8 r9.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r10 : {v : ℕ // v = block 429661 q r9.val 1400} := by
  have h := Eq.refl (block 429661 q r9.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h10 : r10.val = sModNat q 15400 :=
  joinBlocks 429661 q 14000 1400 r9.val r10.val modulus h9 r10.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r11 : {v : ℕ // v = block 429661 q r10.val 1400} := by
  have h := Eq.refl (block 429661 q r10.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h11 : r11.val = sModNat q 16800 :=
  joinBlocks 429661 q 15400 1400 r10.val r11.val modulus h10 r11.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r12 : {v : ℕ // v = block 429661 q r11.val 1400} := by
  have h := Eq.refl (block 429661 q r11.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h12 : r12.val = sModNat q 18200 :=
  joinBlocks 429661 q 16800 1400 r11.val r12.val modulus h11 r12.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r13 : {v : ℕ // v = block 429661 q r12.val 1400} := by
  have h := Eq.refl (block 429661 q r12.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h13 : r13.val = sModNat q 19600 :=
  joinBlocks 429661 q 18200 1400 r12.val r13.val modulus h12 r13.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r14 : {v : ℕ // v = block 429661 q r13.val 1400} := by
  have h := Eq.refl (block 429661 q r13.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h14 : r14.val = sModNat q 21000 :=
  joinBlocks 429661 q 19600 1400 r13.val r14.val modulus h13 r14.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r15 : {v : ℕ // v = block 429661 q r14.val 1400} := by
  have h := Eq.refl (block 429661 q r14.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h15 : r15.val = sModNat q 22400 :=
  joinBlocks 429661 q 21000 1400 r14.val r15.val modulus h14 r15.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r16 : {v : ℕ // v = block 429661 q r15.val 1400} := by
  have h := Eq.refl (block 429661 q r15.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h16 : r16.val = sModNat q 23800 :=
  joinBlocks 429661 q 22400 1400 r15.val r16.val modulus h15 r16.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r17 : {v : ℕ // v = block 429661 q r16.val 1400} := by
  have h := Eq.refl (block 429661 q r16.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h17 : r17.val = sModNat q 25200 :=
  joinBlocks 429661 q 23800 1400 r16.val r17.val modulus h16 r17.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r18 : {v : ℕ // v = block 429661 q r17.val 1400} := by
  have h := Eq.refl (block 429661 q r17.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h18 : r18.val = sModNat q 26600 :=
  joinBlocks 429661 q 25200 1400 r17.val r18.val modulus h17 r18.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r19 : {v : ℕ // v = block 429661 q r18.val 1400} := by
  have h := Eq.refl (block 429661 q r18.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h19 : r19.val = sModNat q 28000 :=
  joinBlocks 429661 q 26600 1400 r18.val r19.val modulus h18 r19.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r20 : {v : ℕ // v = block 429661 q r19.val 1400} := by
  have h := Eq.refl (block 429661 q r19.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h20 : r20.val = sModNat q 29400 :=
  joinBlocks 429661 q 28000 1400 r19.val r20.val modulus h19 r20.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r21 : {v : ℕ // v = block 429661 q r20.val 1400} := by
  have h := Eq.refl (block 429661 q r20.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h21 : r21.val = sModNat q 30800 :=
  joinBlocks 429661 q 29400 1400 r20.val r21.val modulus h20 r21.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r22 : {v : ℕ // v = block 429661 q r21.val 1400} := by
  have h := Eq.refl (block 429661 q r21.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h22 : r22.val = sModNat q 32200 :=
  joinBlocks 429661 q 30800 1400 r21.val r22.val modulus h21 r22.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r23 : {v : ℕ // v = block 429661 q r22.val 1400} := by
  have h := Eq.refl (block 429661 q r22.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h23 : r23.val = sModNat q 33600 :=
  joinBlocks 429661 q 32200 1400 r22.val r23.val modulus h22 r23.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r24 : {v : ℕ // v = block 429661 q r23.val 1400} := by
  have h := Eq.refl (block 429661 q r23.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h24 : r24.val = sModNat q 35000 :=
  joinBlocks 429661 q 33600 1400 r23.val r24.val modulus h23 r24.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r25 : {v : ℕ // v = block 429661 q r24.val 1400} := by
  have h := Eq.refl (block 429661 q r24.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h25 : r25.val = sModNat q 36400 :=
  joinBlocks 429661 q 35000 1400 r24.val r25.val modulus h24 r25.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r26 : {v : ℕ // v = block 429661 q r25.val 1400} := by
  have h := Eq.refl (block 429661 q r25.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h26 : r26.val = sModNat q 37800 :=
  joinBlocks 429661 q 36400 1400 r25.val r26.val modulus h25 r26.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r27 : {v : ℕ // v = block 429661 q r26.val 1400} := by
  have h := Eq.refl (block 429661 q r26.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h27 : r27.val = sModNat q 39200 :=
  joinBlocks 429661 q 37800 1400 r26.val r27.val modulus h26 r27.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r28 : {v : ℕ // v = block 429661 q r27.val 1400} := by
  have h := Eq.refl (block 429661 q r27.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h28 : r28.val = sModNat q 40600 :=
  joinBlocks 429661 q 39200 1400 r27.val r28.val modulus h27 r28.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r29 : {v : ℕ // v = block 429661 q r28.val 1400} := by
  have h := Eq.refl (block 429661 q r28.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h29 : r29.val = sModNat q 42000 :=
  joinBlocks 429661 q 40600 1400 r28.val r29.val modulus h28 r29.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r30 : {v : ℕ // v = block 429661 q r29.val 1400} := by
  have h := Eq.refl (block 429661 q r29.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h30 : r30.val = sModNat q 43400 :=
  joinBlocks 429661 q 42000 1400 r29.val r30.val modulus h29 r30.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r31 : {v : ℕ // v = block 429661 q r30.val 1400} := by
  have h := Eq.refl (block 429661 q r30.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h31 : r31.val = sModNat q 44800 :=
  joinBlocks 429661 q 43400 1400 r30.val r31.val modulus h30 r31.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r32 : {v : ℕ // v = block 429661 q r31.val 1400} := by
  have h := Eq.refl (block 429661 q r31.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h32 : r32.val = sModNat q 46200 :=
  joinBlocks 429661 q 44800 1400 r31.val r32.val modulus h31 r32.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r33 : {v : ℕ // v = block 429661 q r32.val 1400} := by
  have h := Eq.refl (block 429661 q r32.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h33 : r33.val = sModNat q 47600 :=
  joinBlocks 429661 q 46200 1400 r32.val r33.val modulus h32 r33.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r34 : {v : ℕ // v = block 429661 q r33.val 1400} := by
  have h := Eq.refl (block 429661 q r33.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h34 : r34.val = sModNat q 49000 :=
  joinBlocks 429661 q 47600 1400 r33.val r34.val modulus h33 r34.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r35 : {v : ℕ // v = block 429661 q r34.val 1400} := by
  have h := Eq.refl (block 429661 q r34.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h35 : r35.val = sModNat q 50400 :=
  joinBlocks 429661 q 49000 1400 r34.val r35.val modulus h34 r35.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r36 : {v : ℕ // v = block 429661 q r35.val 1400} := by
  have h := Eq.refl (block 429661 q r35.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h36 : r36.val = sModNat q 51800 :=
  joinBlocks 429661 q 50400 1400 r35.val r36.val modulus h35 r36.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r37 : {v : ℕ // v = block 429661 q r36.val 1400} := by
  have h := Eq.refl (block 429661 q r36.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h37 : r37.val = sModNat q 53200 :=
  joinBlocks 429661 q 51800 1400 r36.val r37.val modulus h36 r37.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r38 : {v : ℕ // v = block 429661 q r37.val 1400} := by
  have h := Eq.refl (block 429661 q r37.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h38 : r38.val = sModNat q 54600 :=
  joinBlocks 429661 q 53200 1400 r37.val r38.val modulus h37 r38.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r39 : {v : ℕ // v = block 429661 q r38.val 1400} := by
  have h := Eq.refl (block 429661 q r38.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h39 : r39.val = sModNat q 56000 :=
  joinBlocks 429661 q 54600 1400 r38.val r39.val modulus h38 r39.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r40 : {v : ℕ // v = block 429661 q r39.val 1400} := by
  have h := Eq.refl (block 429661 q r39.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h40 : r40.val = sModNat q 57400 :=
  joinBlocks 429661 q 56000 1400 r39.val r40.val modulus h39 r40.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r41 : {v : ℕ // v = block 429661 q r40.val 1400} := by
  have h := Eq.refl (block 429661 q r40.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h41 : r41.val = sModNat q 58800 :=
  joinBlocks 429661 q 57400 1400 r40.val r41.val modulus h40 r41.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r42 : {v : ℕ // v = block 429661 q r41.val 1400} := by
  have h := Eq.refl (block 429661 q r41.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h42 : r42.val = sModNat q 60200 :=
  joinBlocks 429661 q 58800 1400 r41.val r42.val modulus h41 r42.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r43 : {v : ℕ // v = block 429661 q r42.val 1400} := by
  have h := Eq.refl (block 429661 q r42.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h43 : r43.val = sModNat q 61600 :=
  joinBlocks 429661 q 60200 1400 r42.val r43.val modulus h42 r43.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r44 : {v : ℕ // v = block 429661 q r43.val 1400} := by
  have h := Eq.refl (block 429661 q r43.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h44 : r44.val = sModNat q 63000 :=
  joinBlocks 429661 q 61600 1400 r43.val r44.val modulus h43 r44.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r45 : {v : ℕ // v = block 429661 q r44.val 1400} := by
  have h := Eq.refl (block 429661 q r44.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h45 : r45.val = sModNat q 64400 :=
  joinBlocks 429661 q 63000 1400 r44.val r45.val modulus h44 r45.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r46 : {v : ℕ // v = block 429661 q r45.val 1400} := by
  have h := Eq.refl (block 429661 q r45.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h46 : r46.val = sModNat q 65800 :=
  joinBlocks 429661 q 64400 1400 r45.val r46.val modulus h45 r46.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r47 : {v : ℕ // v = block 429661 q r46.val 1400} := by
  have h := Eq.refl (block 429661 q r46.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h47 : r47.val = sModNat q 67200 :=
  joinBlocks 429661 q 65800 1400 r46.val r47.val modulus h46 r47.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r48 : {v : ℕ // v = block 429661 q r47.val 1400} := by
  have h := Eq.refl (block 429661 q r47.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h48 : r48.val = sModNat q 68600 :=
  joinBlocks 429661 q 67200 1400 r47.val r48.val modulus h47 r48.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r49 : {v : ℕ // v = block 429661 q r48.val 1400} := by
  have h := Eq.refl (block 429661 q r48.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h49 : r49.val = sModNat q 70000 :=
  joinBlocks 429661 q 68600 1400 r48.val r49.val modulus h48 r49.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r50 : {v : ℕ // v = block 429661 q r49.val 1400} := by
  have h := Eq.refl (block 429661 q r49.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h50 : r50.val = sModNat q 71400 :=
  joinBlocks 429661 q 70000 1400 r49.val r50.val modulus h49 r50.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r51 : {v : ℕ // v = block 429661 q r50.val 1400} := by
  have h := Eq.refl (block 429661 q r50.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h51 : r51.val = sModNat q 72800 :=
  joinBlocks 429661 q 71400 1400 r50.val r51.val modulus h50 r51.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r52 : {v : ℕ // v = block 429661 q r51.val 1400} := by
  have h := Eq.refl (block 429661 q r51.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h52 : r52.val = sModNat q 74200 :=
  joinBlocks 429661 q 72800 1400 r51.val r52.val modulus h51 r52.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r53 : {v : ℕ // v = block 429661 q r52.val 1400} := by
  have h := Eq.refl (block 429661 q r52.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h53 : r53.val = sModNat q 75600 :=
  joinBlocks 429661 q 74200 1400 r52.val r53.val modulus h52 r53.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r54 : {v : ℕ // v = block 429661 q r53.val 1400} := by
  have h := Eq.refl (block 429661 q r53.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h54 : r54.val = sModNat q 77000 :=
  joinBlocks 429661 q 75600 1400 r53.val r54.val modulus h53 r54.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r55 : {v : ℕ // v = block 429661 q r54.val 1400} := by
  have h := Eq.refl (block 429661 q r54.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h55 : r55.val = sModNat q 78400 :=
  joinBlocks 429661 q 77000 1400 r54.val r55.val modulus h54 r55.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r56 : {v : ℕ // v = block 429661 q r55.val 1400} := by
  have h := Eq.refl (block 429661 q r55.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h56 : r56.val = sModNat q 79800 :=
  joinBlocks 429661 q 78400 1400 r55.val r56.val modulus h55 r56.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r57 : {v : ℕ // v = block 429661 q r56.val 1400} := by
  have h := Eq.refl (block 429661 q r56.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h57 : r57.val = sModNat q 81200 :=
  joinBlocks 429661 q 79800 1400 r56.val r57.val modulus h56 r57.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r58 : {v : ℕ // v = block 429661 q r57.val 1400} := by
  have h := Eq.refl (block 429661 q r57.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h58 : r58.val = sModNat q 82600 :=
  joinBlocks 429661 q 81200 1400 r57.val r58.val modulus h57 r58.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r59 : {v : ℕ // v = block 429661 q r58.val 1400} := by
  have h := Eq.refl (block 429661 q r58.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h59 : r59.val = sModNat q 84000 :=
  joinBlocks 429661 q 82600 1400 r58.val r59.val modulus h58 r59.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r60 : {v : ℕ // v = block 429661 q r59.val 1400} := by
  have h := Eq.refl (block 429661 q r59.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h60 : r60.val = sModNat q 85400 :=
  joinBlocks 429661 q 84000 1400 r59.val r60.val modulus h59 r60.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r61 : {v : ℕ // v = block 429661 q r60.val 1400} := by
  have h := Eq.refl (block 429661 q r60.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h61 : r61.val = sModNat q 86800 :=
  joinBlocks 429661 q 85400 1400 r60.val r61.val modulus h60 r61.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r62 : {v : ℕ // v = block 429661 q r61.val 1400} := by
  have h := Eq.refl (block 429661 q r61.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h62 : r62.val = sModNat q 88200 :=
  joinBlocks 429661 q 86800 1400 r61.val r62.val modulus h61 r62.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r63 : {v : ℕ // v = block 429661 q r62.val 1400} := by
  have h := Eq.refl (block 429661 q r62.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h63 : r63.val = sModNat q 89600 :=
  joinBlocks 429661 q 88200 1400 r62.val r63.val modulus h62 r63.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r64 : {v : ℕ // v = block 429661 q r63.val 1400} := by
  have h := Eq.refl (block 429661 q r63.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h64 : r64.val = sModNat q 91000 :=
  joinBlocks 429661 q 89600 1400 r63.val r64.val modulus h63 r64.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r65 : {v : ℕ // v = block 429661 q r64.val 1400} := by
  have h := Eq.refl (block 429661 q r64.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h65 : r65.val = sModNat q 92400 :=
  joinBlocks 429661 q 91000 1400 r64.val r65.val modulus h64 r65.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r66 : {v : ℕ // v = block 429661 q r65.val 1400} := by
  have h := Eq.refl (block 429661 q r65.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h66 : r66.val = sModNat q 93800 :=
  joinBlocks 429661 q 92400 1400 r65.val r66.val modulus h65 r66.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r67 : {v : ℕ // v = block 429661 q r66.val 1400} := by
  have h := Eq.refl (block 429661 q r66.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h67 : r67.val = sModNat q 95200 :=
  joinBlocks 429661 q 93800 1400 r66.val r67.val modulus h66 r67.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r68 : {v : ℕ // v = block 429661 q r67.val 1400} := by
  have h := Eq.refl (block 429661 q r67.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h68 : r68.val = sModNat q 96600 :=
  joinBlocks 429661 q 95200 1400 r67.val r68.val modulus h67 r68.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r69 : {v : ℕ // v = block 429661 q r68.val 1400} := by
  have h := Eq.refl (block 429661 q r68.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h69 : r69.val = sModNat q 98000 :=
  joinBlocks 429661 q 96600 1400 r68.val r69.val modulus h68 r69.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r70 : {v : ℕ // v = block 429661 q r69.val 1400} := by
  have h := Eq.refl (block 429661 q r69.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h70 : r70.val = sModNat q 99400 :=
  joinBlocks 429661 q 98000 1400 r69.val r70.val modulus h69 r70.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r71 : {v : ℕ // v = block 429661 q r70.val 1400} := by
  have h := Eq.refl (block 429661 q r70.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h71 : r71.val = sModNat q 100800 :=
  joinBlocks 429661 q 99400 1400 r70.val r71.val modulus h70 r71.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r72 : {v : ℕ // v = block 429661 q r71.val 1400} := by
  have h := Eq.refl (block 429661 q r71.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h72 : r72.val = sModNat q 102200 :=
  joinBlocks 429661 q 100800 1400 r71.val r72.val modulus h71 r72.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r73 : {v : ℕ // v = block 429661 q r72.val 1400} := by
  have h := Eq.refl (block 429661 q r72.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h73 : r73.val = sModNat q 103600 :=
  joinBlocks 429661 q 102200 1400 r72.val r73.val modulus h72 r73.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r74 : {v : ℕ // v = block 429661 q r73.val 1400} := by
  have h := Eq.refl (block 429661 q r73.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h74 : r74.val = sModNat q 105000 :=
  joinBlocks 429661 q 103600 1400 r73.val r74.val modulus h73 r74.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r75 : {v : ℕ // v = block 429661 q r74.val 1400} := by
  have h := Eq.refl (block 429661 q r74.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h75 : r75.val = sModNat q 106400 :=
  joinBlocks 429661 q 105000 1400 r74.val r75.val modulus h74 r75.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r76 : {v : ℕ // v = block 429661 q r75.val 1400} := by
  have h := Eq.refl (block 429661 q r75.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h76 : r76.val = sModNat q 107800 :=
  joinBlocks 429661 q 106400 1400 r75.val r76.val modulus h75 r76.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r77 : {v : ℕ // v = block 429661 q r76.val 1400} := by
  have h := Eq.refl (block 429661 q r76.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h77 : r77.val = sModNat q 109200 :=
  joinBlocks 429661 q 107800 1400 r76.val r77.val modulus h76 r77.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r78 : {v : ℕ // v = block 429661 q r77.val 1400} := by
  have h := Eq.refl (block 429661 q r77.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h78 : r78.val = sModNat q 110600 :=
  joinBlocks 429661 q 109200 1400 r77.val r78.val modulus h77 r78.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r79 : {v : ℕ // v = block 429661 q r78.val 1400} := by
  have h := Eq.refl (block 429661 q r78.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h79 : r79.val = sModNat q 112000 :=
  joinBlocks 429661 q 110600 1400 r78.val r79.val modulus h78 r79.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r80 : {v : ℕ // v = block 429661 q r79.val 1400} := by
  have h := Eq.refl (block 429661 q r79.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h80 : r80.val = sModNat q 113400 :=
  joinBlocks 429661 q 112000 1400 r79.val r80.val modulus h79 r80.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r81 : {v : ℕ // v = block 429661 q r80.val 1400} := by
  have h := Eq.refl (block 429661 q r80.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h81 : r81.val = sModNat q 114800 :=
  joinBlocks 429661 q 113400 1400 r80.val r81.val modulus h80 r81.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r82 : {v : ℕ // v = block 429661 q r81.val 1400} := by
  have h := Eq.refl (block 429661 q r81.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h82 : r82.val = sModNat q 116200 :=
  joinBlocks 429661 q 114800 1400 r81.val r82.val modulus h81 r82.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r83 : {v : ℕ // v = block 429661 q r82.val 1400} := by
  have h := Eq.refl (block 429661 q r82.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h83 : r83.val = sModNat q 117600 :=
  joinBlocks 429661 q 116200 1400 r82.val r83.val modulus h82 r83.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r84 : {v : ℕ // v = block 429661 q r83.val 1400} := by
  have h := Eq.refl (block 429661 q r83.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h84 : r84.val = sModNat q 119000 :=
  joinBlocks 429661 q 117600 1400 r83.val r84.val modulus h83 r84.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r85 : {v : ℕ // v = block 429661 q r84.val 1400} := by
  have h := Eq.refl (block 429661 q r84.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h85 : r85.val = sModNat q 120400 :=
  joinBlocks 429661 q 119000 1400 r84.val r85.val modulus h84 r85.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r86 : {v : ℕ // v = block 429661 q r85.val 1400} := by
  have h := Eq.refl (block 429661 q r85.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h86 : r86.val = sModNat q 121800 :=
  joinBlocks 429661 q 120400 1400 r85.val r86.val modulus h85 r86.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r87 : {v : ℕ // v = block 429661 q r86.val 1400} := by
  have h := Eq.refl (block 429661 q r86.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h87 : r87.val = sModNat q 123200 :=
  joinBlocks 429661 q 121800 1400 r86.val r87.val modulus h86 r87.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r88 : {v : ℕ // v = block 429661 q r87.val 1400} := by
  have h := Eq.refl (block 429661 q r87.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h88 : r88.val = sModNat q 124600 :=
  joinBlocks 429661 q 123200 1400 r87.val r88.val modulus h87 r88.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r89 : {v : ℕ // v = block 429661 q r88.val 1400} := by
  have h := Eq.refl (block 429661 q r88.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h89 : r89.val = sModNat q 126000 :=
  joinBlocks 429661 q 124600 1400 r88.val r89.val modulus h88 r89.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r90 : {v : ℕ // v = block 429661 q r89.val 1400} := by
  have h := Eq.refl (block 429661 q r89.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h90 : r90.val = sModNat q 127400 :=
  joinBlocks 429661 q 126000 1400 r89.val r90.val modulus h89 r90.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r91 : {v : ℕ // v = block 429661 q r90.val 1400} := by
  have h := Eq.refl (block 429661 q r90.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h91 : r91.val = sModNat q 128800 :=
  joinBlocks 429661 q 127400 1400 r90.val r91.val modulus h90 r91.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r92 : {v : ℕ // v = block 429661 q r91.val 1400} := by
  have h := Eq.refl (block 429661 q r91.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h92 : r92.val = sModNat q 130200 :=
  joinBlocks 429661 q 128800 1400 r91.val r92.val modulus h91 r92.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r93 : {v : ℕ // v = block 429661 q r92.val 1400} := by
  have h := Eq.refl (block 429661 q r92.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h93 : r93.val = sModNat q 131600 :=
  joinBlocks 429661 q 130200 1400 r92.val r93.val modulus h92 r93.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r94 : {v : ℕ // v = block 429661 q r93.val 1400} := by
  have h := Eq.refl (block 429661 q r93.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h94 : r94.val = sModNat q 133000 :=
  joinBlocks 429661 q 131600 1400 r93.val r94.val modulus h93 r94.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r95 : {v : ℕ // v = block 429661 q r94.val 1400} := by
  have h := Eq.refl (block 429661 q r94.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h95 : r95.val = sModNat q 134400 :=
  joinBlocks 429661 q 133000 1400 r94.val r95.val modulus h94 r95.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r96 : {v : ℕ // v = block 429661 q r95.val 1400} := by
  have h := Eq.refl (block 429661 q r95.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h96 : r96.val = sModNat q 135800 :=
  joinBlocks 429661 q 134400 1400 r95.val r96.val modulus h95 r96.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r97 : {v : ℕ // v = block 429661 q r96.val 1400} := by
  have h := Eq.refl (block 429661 q r96.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h97 : r97.val = sModNat q 137200 :=
  joinBlocks 429661 q 135800 1400 r96.val r97.val modulus h96 r97.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r98 : {v : ℕ // v = block 429661 q r97.val 1400} := by
  have h := Eq.refl (block 429661 q r97.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h98 : r98.val = sModNat q 138600 :=
  joinBlocks 429661 q 137200 1400 r97.val r98.val modulus h97 r98.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r99 : {v : ℕ // v = block 429661 q r98.val 1400} := by
  have h := Eq.refl (block 429661 q r98.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h99 : r99.val = sModNat q 140000 :=
  joinBlocks 429661 q 138600 1400 r98.val r99.val modulus h98 r99.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r100 : {v : ℕ // v = block 429661 q r99.val 1400} := by
  have h := Eq.refl (block 429661 q r99.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h100 : r100.val = sModNat q 141400 :=
  joinBlocks 429661 q 140000 1400 r99.val r100.val modulus h99 r100.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r101 : {v : ℕ // v = block 429661 q r100.val 1400} := by
  have h := Eq.refl (block 429661 q r100.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h101 : r101.val = sModNat q 142800 :=
  joinBlocks 429661 q 141400 1400 r100.val r101.val modulus h100 r101.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r102 : {v : ℕ // v = block 429661 q r101.val 1400} := by
  have h := Eq.refl (block 429661 q r101.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h102 : r102.val = sModNat q 144200 :=
  joinBlocks 429661 q 142800 1400 r101.val r102.val modulus h101 r102.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r103 : {v : ℕ // v = block 429661 q r102.val 1400} := by
  have h := Eq.refl (block 429661 q r102.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h103 : r103.val = sModNat q 145600 :=
  joinBlocks 429661 q 144200 1400 r102.val r103.val modulus h102 r103.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r104 : {v : ℕ // v = block 429661 q r103.val 1400} := by
  have h := Eq.refl (block 429661 q r103.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h104 : r104.val = sModNat q 147000 :=
  joinBlocks 429661 q 145600 1400 r103.val r104.val modulus h103 r104.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r105 : {v : ℕ // v = block 429661 q r104.val 1400} := by
  have h := Eq.refl (block 429661 q r104.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h105 : r105.val = sModNat q 148400 :=
  joinBlocks 429661 q 147000 1400 r104.val r105.val modulus h104 r105.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r106 : {v : ℕ // v = block 429661 q r105.val 1400} := by
  have h := Eq.refl (block 429661 q r105.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h106 : r106.val = sModNat q 149800 :=
  joinBlocks 429661 q 148400 1400 r105.val r106.val modulus h105 r106.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r107 : {v : ℕ // v = block 429661 q r106.val 1400} := by
  have h := Eq.refl (block 429661 q r106.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h107 : r107.val = sModNat q 151200 :=
  joinBlocks 429661 q 149800 1400 r106.val r107.val modulus h106 r107.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r108 : {v : ℕ // v = block 429661 q r107.val 1400} := by
  have h := Eq.refl (block 429661 q r107.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h108 : r108.val = sModNat q 152600 :=
  joinBlocks 429661 q 151200 1400 r107.val r108.val modulus h107 r108.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r109 : {v : ℕ // v = block 429661 q r108.val 1400} := by
  have h := Eq.refl (block 429661 q r108.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h109 : r109.val = sModNat q 154000 :=
  joinBlocks 429661 q 152600 1400 r108.val r109.val modulus h108 r109.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r110 : {v : ℕ // v = block 429661 q r109.val 1400} := by
  have h := Eq.refl (block 429661 q r109.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h110 : r110.val = sModNat q 155400 :=
  joinBlocks 429661 q 154000 1400 r109.val r110.val modulus h109 r110.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r111 : {v : ℕ // v = block 429661 q r110.val 1400} := by
  have h := Eq.refl (block 429661 q r110.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h111 : r111.val = sModNat q 156800 :=
  joinBlocks 429661 q 155400 1400 r110.val r111.val modulus h110 r111.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r112 : {v : ℕ // v = block 429661 q r111.val 1400} := by
  have h := Eq.refl (block 429661 q r111.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h112 : r112.val = sModNat q 158200 :=
  joinBlocks 429661 q 156800 1400 r111.val r112.val modulus h111 r112.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r113 : {v : ℕ // v = block 429661 q r112.val 1400} := by
  have h := Eq.refl (block 429661 q r112.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h113 : r113.val = sModNat q 159600 :=
  joinBlocks 429661 q 158200 1400 r112.val r113.val modulus h112 r113.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r114 : {v : ℕ // v = block 429661 q r113.val 1400} := by
  have h := Eq.refl (block 429661 q r113.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h114 : r114.val = sModNat q 161000 :=
  joinBlocks 429661 q 159600 1400 r113.val r114.val modulus h113 r114.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r115 : {v : ℕ // v = block 429661 q r114.val 1400} := by
  have h := Eq.refl (block 429661 q r114.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h115 : r115.val = sModNat q 162400 :=
  joinBlocks 429661 q 161000 1400 r114.val r115.val modulus h114 r115.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r116 : {v : ℕ // v = block 429661 q r115.val 1400} := by
  have h := Eq.refl (block 429661 q r115.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h116 : r116.val = sModNat q 163800 :=
  joinBlocks 429661 q 162400 1400 r115.val r116.val modulus h115 r116.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r117 : {v : ℕ // v = block 429661 q r116.val 1400} := by
  have h := Eq.refl (block 429661 q r116.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h117 : r117.val = sModNat q 165200 :=
  joinBlocks 429661 q 163800 1400 r116.val r117.val modulus h116 r117.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r118 : {v : ℕ // v = block 429661 q r117.val 1400} := by
  have h := Eq.refl (block 429661 q r117.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h118 : r118.val = sModNat q 166600 :=
  joinBlocks 429661 q 165200 1400 r117.val r118.val modulus h117 r118.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r119 : {v : ℕ // v = block 429661 q r118.val 1400} := by
  have h := Eq.refl (block 429661 q r118.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h119 : r119.val = sModNat q 168000 :=
  joinBlocks 429661 q 166600 1400 r118.val r119.val modulus h118 r119.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r120 : {v : ℕ // v = block 429661 q r119.val 1400} := by
  have h := Eq.refl (block 429661 q r119.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h120 : r120.val = sModNat q 169400 :=
  joinBlocks 429661 q 168000 1400 r119.val r120.val modulus h119 r120.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r121 : {v : ℕ // v = block 429661 q r120.val 1400} := by
  have h := Eq.refl (block 429661 q r120.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h121 : r121.val = sModNat q 170800 :=
  joinBlocks 429661 q 169400 1400 r120.val r121.val modulus h120 r121.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r122 : {v : ℕ // v = block 429661 q r121.val 1400} := by
  have h := Eq.refl (block 429661 q r121.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h122 : r122.val = sModNat q 172200 :=
  joinBlocks 429661 q 170800 1400 r121.val r122.val modulus h121 r122.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r123 : {v : ℕ // v = block 429661 q r122.val 1400} := by
  have h := Eq.refl (block 429661 q r122.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h123 : r123.val = sModNat q 173600 :=
  joinBlocks 429661 q 172200 1400 r122.val r123.val modulus h122 r123.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r124 : {v : ℕ // v = block 429661 q r123.val 1400} := by
  have h := Eq.refl (block 429661 q r123.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h124 : r124.val = sModNat q 175000 :=
  joinBlocks 429661 q 173600 1400 r123.val r124.val modulus h123 r124.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r125 : {v : ℕ // v = block 429661 q r124.val 1400} := by
  have h := Eq.refl (block 429661 q r124.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h125 : r125.val = sModNat q 176400 :=
  joinBlocks 429661 q 175000 1400 r124.val r125.val modulus h124 r125.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r126 : {v : ℕ // v = block 429661 q r125.val 1400} := by
  have h := Eq.refl (block 429661 q r125.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h126 : r126.val = sModNat q 177800 :=
  joinBlocks 429661 q 176400 1400 r125.val r126.val modulus h125 r126.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r127 : {v : ℕ // v = block 429661 q r126.val 1400} := by
  have h := Eq.refl (block 429661 q r126.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h127 : r127.val = sModNat q 179200 :=
  joinBlocks 429661 q 177800 1400 r126.val r127.val modulus h126 r127.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r128 : {v : ℕ // v = block 429661 q r127.val 1400} := by
  have h := Eq.refl (block 429661 q r127.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h128 : r128.val = sModNat q 180600 :=
  joinBlocks 429661 q 179200 1400 r127.val r128.val modulus h127 r128.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r129 : {v : ℕ // v = block 429661 q r128.val 1400} := by
  have h := Eq.refl (block 429661 q r128.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h129 : r129.val = sModNat q 182000 :=
  joinBlocks 429661 q 180600 1400 r128.val r129.val modulus h128 r129.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r130 : {v : ℕ // v = block 429661 q r129.val 1400} := by
  have h := Eq.refl (block 429661 q r129.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h130 : r130.val = sModNat q 183400 :=
  joinBlocks 429661 q 182000 1400 r129.val r130.val modulus h129 r130.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r131 : {v : ℕ // v = block 429661 q r130.val 1400} := by
  have h := Eq.refl (block 429661 q r130.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h131 : r131.val = sModNat q 184800 :=
  joinBlocks 429661 q 183400 1400 r130.val r131.val modulus h130 r131.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r132 : {v : ℕ // v = block 429661 q r131.val 1400} := by
  have h := Eq.refl (block 429661 q r131.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h132 : r132.val = sModNat q 186200 :=
  joinBlocks 429661 q 184800 1400 r131.val r132.val modulus h131 r132.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r133 : {v : ℕ // v = block 429661 q r132.val 1400} := by
  have h := Eq.refl (block 429661 q r132.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h133 : r133.val = sModNat q 187600 :=
  joinBlocks 429661 q 186200 1400 r132.val r133.val modulus h132 r133.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r134 : {v : ℕ // v = block 429661 q r133.val 1400} := by
  have h := Eq.refl (block 429661 q r133.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h134 : r134.val = sModNat q 189000 :=
  joinBlocks 429661 q 187600 1400 r133.val r134.val modulus h133 r134.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r135 : {v : ℕ // v = block 429661 q r134.val 1400} := by
  have h := Eq.refl (block 429661 q r134.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h135 : r135.val = sModNat q 190400 :=
  joinBlocks 429661 q 189000 1400 r134.val r135.val modulus h134 r135.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r136 : {v : ℕ // v = block 429661 q r135.val 1400} := by
  have h := Eq.refl (block 429661 q r135.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h136 : r136.val = sModNat q 191800 :=
  joinBlocks 429661 q 190400 1400 r135.val r136.val modulus h135 r136.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r137 : {v : ℕ // v = block 429661 q r136.val 1400} := by
  have h := Eq.refl (block 429661 q r136.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h137 : r137.val = sModNat q 193200 :=
  joinBlocks 429661 q 191800 1400 r136.val r137.val modulus h136 r137.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r138 : {v : ℕ // v = block 429661 q r137.val 1400} := by
  have h := Eq.refl (block 429661 q r137.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h138 : r138.val = sModNat q 194600 :=
  joinBlocks 429661 q 193200 1400 r137.val r138.val modulus h137 r138.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r139 : {v : ℕ // v = block 429661 q r138.val 1400} := by
  have h := Eq.refl (block 429661 q r138.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h139 : r139.val = sModNat q 196000 :=
  joinBlocks 429661 q 194600 1400 r138.val r139.val modulus h138 r139.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r140 : {v : ℕ // v = block 429661 q r139.val 1400} := by
  have h := Eq.refl (block 429661 q r139.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h140 : r140.val = sModNat q 197400 :=
  joinBlocks 429661 q 196000 1400 r139.val r140.val modulus h139 r140.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r141 : {v : ℕ // v = block 429661 q r140.val 1400} := by
  have h := Eq.refl (block 429661 q r140.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h141 : r141.val = sModNat q 198800 :=
  joinBlocks 429661 q 197400 1400 r140.val r141.val modulus h140 r141.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r142 : {v : ℕ // v = block 429661 q r141.val 1400} := by
  have h := Eq.refl (block 429661 q r141.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h142 : r142.val = sModNat q 200200 :=
  joinBlocks 429661 q 198800 1400 r141.val r142.val modulus h141 r142.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r143 : {v : ℕ // v = block 429661 q r142.val 1400} := by
  have h := Eq.refl (block 429661 q r142.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h143 : r143.val = sModNat q 201600 :=
  joinBlocks 429661 q 200200 1400 r142.val r143.val modulus h142 r143.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r144 : {v : ℕ // v = block 429661 q r143.val 1400} := by
  have h := Eq.refl (block 429661 q r143.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h144 : r144.val = sModNat q 203000 :=
  joinBlocks 429661 q 201600 1400 r143.val r144.val modulus h143 r144.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r145 : {v : ℕ // v = block 429661 q r144.val 1400} := by
  have h := Eq.refl (block 429661 q r144.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h145 : r145.val = sModNat q 204400 :=
  joinBlocks 429661 q 203000 1400 r144.val r145.val modulus h144 r145.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r146 : {v : ℕ // v = block 429661 q r145.val 1400} := by
  have h := Eq.refl (block 429661 q r145.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h146 : r146.val = sModNat q 205800 :=
  joinBlocks 429661 q 204400 1400 r145.val r146.val modulus h145 r146.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r147 : {v : ℕ // v = block 429661 q r146.val 1400} := by
  have h := Eq.refl (block 429661 q r146.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h147 : r147.val = sModNat q 207200 :=
  joinBlocks 429661 q 205800 1400 r146.val r147.val modulus h146 r147.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r148 : {v : ℕ // v = block 429661 q r147.val 1400} := by
  have h := Eq.refl (block 429661 q r147.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h148 : r148.val = sModNat q 208600 :=
  joinBlocks 429661 q 207200 1400 r147.val r148.val modulus h147 r148.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r149 : {v : ℕ // v = block 429661 q r148.val 1400} := by
  have h := Eq.refl (block 429661 q r148.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h149 : r149.val = sModNat q 210000 :=
  joinBlocks 429661 q 208600 1400 r148.val r149.val modulus h148 r149.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r150 : {v : ℕ // v = block 429661 q r149.val 1400} := by
  have h := Eq.refl (block 429661 q r149.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h150 : r150.val = sModNat q 211400 :=
  joinBlocks 429661 q 210000 1400 r149.val r150.val modulus h149 r150.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r151 : {v : ℕ // v = block 429661 q r150.val 1400} := by
  have h := Eq.refl (block 429661 q r150.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h151 : r151.val = sModNat q 212800 :=
  joinBlocks 429661 q 211400 1400 r150.val r151.val modulus h150 r151.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r152 : {v : ℕ // v = block 429661 q r151.val 1400} := by
  have h := Eq.refl (block 429661 q r151.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h152 : r152.val = sModNat q 214200 :=
  joinBlocks 429661 q 212800 1400 r151.val r152.val modulus h151 r152.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r153 : {v : ℕ // v = block 429661 q r152.val 1400} := by
  have h := Eq.refl (block 429661 q r152.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h153 : r153.val = sModNat q 215600 :=
  joinBlocks 429661 q 214200 1400 r152.val r153.val modulus h152 r153.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r154 : {v : ℕ // v = block 429661 q r153.val 1400} := by
  have h := Eq.refl (block 429661 q r153.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h154 : r154.val = sModNat q 217000 :=
  joinBlocks 429661 q 215600 1400 r153.val r154.val modulus h153 r154.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r155 : {v : ℕ // v = block 429661 q r154.val 1400} := by
  have h := Eq.refl (block 429661 q r154.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h155 : r155.val = sModNat q 218400 :=
  joinBlocks 429661 q 217000 1400 r154.val r155.val modulus h154 r155.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r156 : {v : ℕ // v = block 429661 q r155.val 1400} := by
  have h := Eq.refl (block 429661 q r155.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h156 : r156.val = sModNat q 219800 :=
  joinBlocks 429661 q 218400 1400 r155.val r156.val modulus h155 r156.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r157 : {v : ℕ // v = block 429661 q r156.val 1400} := by
  have h := Eq.refl (block 429661 q r156.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h157 : r157.val = sModNat q 221200 :=
  joinBlocks 429661 q 219800 1400 r156.val r157.val modulus h156 r157.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r158 : {v : ℕ // v = block 429661 q r157.val 1400} := by
  have h := Eq.refl (block 429661 q r157.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h158 : r158.val = sModNat q 222600 :=
  joinBlocks 429661 q 221200 1400 r157.val r158.val modulus h157 r158.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r159 : {v : ℕ // v = block 429661 q r158.val 1400} := by
  have h := Eq.refl (block 429661 q r158.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h159 : r159.val = sModNat q 224000 :=
  joinBlocks 429661 q 222600 1400 r158.val r159.val modulus h158 r159.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r160 : {v : ℕ // v = block 429661 q r159.val 1400} := by
  have h := Eq.refl (block 429661 q r159.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h160 : r160.val = sModNat q 225400 :=
  joinBlocks 429661 q 224000 1400 r159.val r160.val modulus h159 r160.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r161 : {v : ℕ // v = block 429661 q r160.val 1400} := by
  have h := Eq.refl (block 429661 q r160.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h161 : r161.val = sModNat q 226800 :=
  joinBlocks 429661 q 225400 1400 r160.val r161.val modulus h160 r161.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r162 : {v : ℕ // v = block 429661 q r161.val 1400} := by
  have h := Eq.refl (block 429661 q r161.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h162 : r162.val = sModNat q 228200 :=
  joinBlocks 429661 q 226800 1400 r161.val r162.val modulus h161 r162.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r163 : {v : ℕ // v = block 429661 q r162.val 1400} := by
  have h := Eq.refl (block 429661 q r162.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h163 : r163.val = sModNat q 229600 :=
  joinBlocks 429661 q 228200 1400 r162.val r163.val modulus h162 r163.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r164 : {v : ℕ // v = block 429661 q r163.val 1400} := by
  have h := Eq.refl (block 429661 q r163.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h164 : r164.val = sModNat q 231000 :=
  joinBlocks 429661 q 229600 1400 r163.val r164.val modulus h163 r164.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r165 : {v : ℕ // v = block 429661 q r164.val 1400} := by
  have h := Eq.refl (block 429661 q r164.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h165 : r165.val = sModNat q 232400 :=
  joinBlocks 429661 q 231000 1400 r164.val r165.val modulus h164 r165.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r166 : {v : ℕ // v = block 429661 q r165.val 1400} := by
  have h := Eq.refl (block 429661 q r165.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h166 : r166.val = sModNat q 233800 :=
  joinBlocks 429661 q 232400 1400 r165.val r166.val modulus h165 r166.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r167 : {v : ℕ // v = block 429661 q r166.val 1400} := by
  have h := Eq.refl (block 429661 q r166.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h167 : r167.val = sModNat q 235200 :=
  joinBlocks 429661 q 233800 1400 r166.val r167.val modulus h166 r167.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r168 : {v : ℕ // v = block 429661 q r167.val 1400} := by
  have h := Eq.refl (block 429661 q r167.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h168 : r168.val = sModNat q 236600 :=
  joinBlocks 429661 q 235200 1400 r167.val r168.val modulus h167 r168.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r169 : {v : ℕ // v = block 429661 q r168.val 1400} := by
  have h := Eq.refl (block 429661 q r168.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h169 : r169.val = sModNat q 238000 :=
  joinBlocks 429661 q 236600 1400 r168.val r169.val modulus h168 r169.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r170 : {v : ℕ // v = block 429661 q r169.val 1400} := by
  have h := Eq.refl (block 429661 q r169.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h170 : r170.val = sModNat q 239400 :=
  joinBlocks 429661 q 238000 1400 r169.val r170.val modulus h169 r170.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r171 : {v : ℕ // v = block 429661 q r170.val 1400} := by
  have h := Eq.refl (block 429661 q r170.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h171 : r171.val = sModNat q 240800 :=
  joinBlocks 429661 q 239400 1400 r170.val r171.val modulus h170 r171.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r172 : {v : ℕ // v = block 429661 q r171.val 1400} := by
  have h := Eq.refl (block 429661 q r171.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h172 : r172.val = sModNat q 242200 :=
  joinBlocks 429661 q 240800 1400 r171.val r172.val modulus h171 r172.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r173 : {v : ℕ // v = block 429661 q r172.val 1400} := by
  have h := Eq.refl (block 429661 q r172.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h173 : r173.val = sModNat q 243600 :=
  joinBlocks 429661 q 242200 1400 r172.val r173.val modulus h172 r173.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r174 : {v : ℕ // v = block 429661 q r173.val 1400} := by
  have h := Eq.refl (block 429661 q r173.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h174 : r174.val = sModNat q 245000 :=
  joinBlocks 429661 q 243600 1400 r173.val r174.val modulus h173 r174.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r175 : {v : ℕ // v = block 429661 q r174.val 1400} := by
  have h := Eq.refl (block 429661 q r174.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h175 : r175.val = sModNat q 246400 :=
  joinBlocks 429661 q 245000 1400 r174.val r175.val modulus h174 r175.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r176 : {v : ℕ // v = block 429661 q r175.val 1400} := by
  have h := Eq.refl (block 429661 q r175.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h176 : r176.val = sModNat q 247800 :=
  joinBlocks 429661 q 246400 1400 r175.val r176.val modulus h175 r176.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r177 : {v : ℕ // v = block 429661 q r176.val 1400} := by
  have h := Eq.refl (block 429661 q r176.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h177 : r177.val = sModNat q 249200 :=
  joinBlocks 429661 q 247800 1400 r176.val r177.val modulus h176 r177.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r178 : {v : ℕ // v = block 429661 q r177.val 1400} := by
  have h := Eq.refl (block 429661 q r177.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h178 : r178.val = sModNat q 250600 :=
  joinBlocks 429661 q 249200 1400 r177.val r178.val modulus h177 r178.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r179 : {v : ℕ // v = block 429661 q r178.val 1400} := by
  have h := Eq.refl (block 429661 q r178.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h179 : r179.val = sModNat q 252000 :=
  joinBlocks 429661 q 250600 1400 r178.val r179.val modulus h178 r179.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r180 : {v : ℕ // v = block 429661 q r179.val 1400} := by
  have h := Eq.refl (block 429661 q r179.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h180 : r180.val = sModNat q 253400 :=
  joinBlocks 429661 q 252000 1400 r179.val r180.val modulus h179 r180.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r181 : {v : ℕ // v = block 429661 q r180.val 1400} := by
  have h := Eq.refl (block 429661 q r180.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h181 : r181.val = sModNat q 254800 :=
  joinBlocks 429661 q 253400 1400 r180.val r181.val modulus h180 r181.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r182 : {v : ℕ // v = block 429661 q r181.val 1400} := by
  have h := Eq.refl (block 429661 q r181.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h182 : r182.val = sModNat q 256200 :=
  joinBlocks 429661 q 254800 1400 r181.val r182.val modulus h181 r182.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r183 : {v : ℕ // v = block 429661 q r182.val 1400} := by
  have h := Eq.refl (block 429661 q r182.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h183 : r183.val = sModNat q 257600 :=
  joinBlocks 429661 q 256200 1400 r182.val r183.val modulus h182 r183.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r184 : {v : ℕ // v = block 429661 q r183.val 1400} := by
  have h := Eq.refl (block 429661 q r183.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h184 : r184.val = sModNat q 259000 :=
  joinBlocks 429661 q 257600 1400 r183.val r184.val modulus h183 r184.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r185 : {v : ℕ // v = block 429661 q r184.val 1400} := by
  have h := Eq.refl (block 429661 q r184.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h185 : r185.val = sModNat q 260400 :=
  joinBlocks 429661 q 259000 1400 r184.val r185.val modulus h184 r185.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r186 : {v : ℕ // v = block 429661 q r185.val 1400} := by
  have h := Eq.refl (block 429661 q r185.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h186 : r186.val = sModNat q 261800 :=
  joinBlocks 429661 q 260400 1400 r185.val r186.val modulus h185 r186.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r187 : {v : ℕ // v = block 429661 q r186.val 1400} := by
  have h := Eq.refl (block 429661 q r186.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h187 : r187.val = sModNat q 263200 :=
  joinBlocks 429661 q 261800 1400 r186.val r187.val modulus h186 r187.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r188 : {v : ℕ // v = block 429661 q r187.val 1400} := by
  have h := Eq.refl (block 429661 q r187.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h188 : r188.val = sModNat q 264600 :=
  joinBlocks 429661 q 263200 1400 r187.val r188.val modulus h187 r188.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r189 : {v : ℕ // v = block 429661 q r188.val 1400} := by
  have h := Eq.refl (block 429661 q r188.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h189 : r189.val = sModNat q 266000 :=
  joinBlocks 429661 q 264600 1400 r188.val r189.val modulus h188 r189.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r190 : {v : ℕ // v = block 429661 q r189.val 1400} := by
  have h := Eq.refl (block 429661 q r189.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h190 : r190.val = sModNat q 267400 :=
  joinBlocks 429661 q 266000 1400 r189.val r190.val modulus h189 r190.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r191 : {v : ℕ // v = block 429661 q r190.val 1400} := by
  have h := Eq.refl (block 429661 q r190.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h191 : r191.val = sModNat q 268800 :=
  joinBlocks 429661 q 267400 1400 r190.val r191.val modulus h190 r191.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r192 : {v : ℕ // v = block 429661 q r191.val 1400} := by
  have h := Eq.refl (block 429661 q r191.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h192 : r192.val = sModNat q 270200 :=
  joinBlocks 429661 q 268800 1400 r191.val r192.val modulus h191 r192.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r193 : {v : ℕ // v = block 429661 q r192.val 1400} := by
  have h := Eq.refl (block 429661 q r192.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h193 : r193.val = sModNat q 271600 :=
  joinBlocks 429661 q 270200 1400 r192.val r193.val modulus h192 r193.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r194 : {v : ℕ // v = block 429661 q r193.val 1400} := by
  have h := Eq.refl (block 429661 q r193.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h194 : r194.val = sModNat q 273000 :=
  joinBlocks 429661 q 271600 1400 r193.val r194.val modulus h193 r194.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r195 : {v : ℕ // v = block 429661 q r194.val 1400} := by
  have h := Eq.refl (block 429661 q r194.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h195 : r195.val = sModNat q 274400 :=
  joinBlocks 429661 q 273000 1400 r194.val r195.val modulus h194 r195.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r196 : {v : ℕ // v = block 429661 q r195.val 1400} := by
  have h := Eq.refl (block 429661 q r195.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h196 : r196.val = sModNat q 275800 :=
  joinBlocks 429661 q 274400 1400 r195.val r196.val modulus h195 r196.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r197 : {v : ℕ // v = block 429661 q r196.val 1400} := by
  have h := Eq.refl (block 429661 q r196.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h197 : r197.val = sModNat q 277200 :=
  joinBlocks 429661 q 275800 1400 r196.val r197.val modulus h196 r197.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r198 : {v : ℕ // v = block 429661 q r197.val 1400} := by
  have h := Eq.refl (block 429661 q r197.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h198 : r198.val = sModNat q 278600 :=
  joinBlocks 429661 q 277200 1400 r197.val r198.val modulus h197 r198.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r199 : {v : ℕ // v = block 429661 q r198.val 1400} := by
  have h := Eq.refl (block 429661 q r198.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h199 : r199.val = sModNat q 280000 :=
  joinBlocks 429661 q 278600 1400 r198.val r199.val modulus h198 r199.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r200 : {v : ℕ // v = block 429661 q r199.val 1400} := by
  have h := Eq.refl (block 429661 q r199.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h200 : r200.val = sModNat q 281400 :=
  joinBlocks 429661 q 280000 1400 r199.val r200.val modulus h199 r200.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r201 : {v : ℕ // v = block 429661 q r200.val 1400} := by
  have h := Eq.refl (block 429661 q r200.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h201 : r201.val = sModNat q 282800 :=
  joinBlocks 429661 q 281400 1400 r200.val r201.val modulus h200 r201.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r202 : {v : ℕ // v = block 429661 q r201.val 1400} := by
  have h := Eq.refl (block 429661 q r201.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h202 : r202.val = sModNat q 284200 :=
  joinBlocks 429661 q 282800 1400 r201.val r202.val modulus h201 r202.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r203 : {v : ℕ // v = block 429661 q r202.val 1400} := by
  have h := Eq.refl (block 429661 q r202.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h203 : r203.val = sModNat q 285600 :=
  joinBlocks 429661 q 284200 1400 r202.val r203.val modulus h202 r203.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r204 : {v : ℕ // v = block 429661 q r203.val 1400} := by
  have h := Eq.refl (block 429661 q r203.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h204 : r204.val = sModNat q 287000 :=
  joinBlocks 429661 q 285600 1400 r203.val r204.val modulus h203 r204.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r205 : {v : ℕ // v = block 429661 q r204.val 1400} := by
  have h := Eq.refl (block 429661 q r204.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h205 : r205.val = sModNat q 288400 :=
  joinBlocks 429661 q 287000 1400 r204.val r205.val modulus h204 r205.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r206 : {v : ℕ // v = block 429661 q r205.val 1400} := by
  have h := Eq.refl (block 429661 q r205.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h206 : r206.val = sModNat q 289800 :=
  joinBlocks 429661 q 288400 1400 r205.val r206.val modulus h205 r206.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r207 : {v : ℕ // v = block 429661 q r206.val 1400} := by
  have h := Eq.refl (block 429661 q r206.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h207 : r207.val = sModNat q 291200 :=
  joinBlocks 429661 q 289800 1400 r206.val r207.val modulus h206 r207.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r208 : {v : ℕ // v = block 429661 q r207.val 1400} := by
  have h := Eq.refl (block 429661 q r207.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h208 : r208.val = sModNat q 292600 :=
  joinBlocks 429661 q 291200 1400 r207.val r208.val modulus h207 r208.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r209 : {v : ℕ // v = block 429661 q r208.val 1400} := by
  have h := Eq.refl (block 429661 q r208.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h209 : r209.val = sModNat q 294000 :=
  joinBlocks 429661 q 292600 1400 r208.val r209.val modulus h208 r209.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r210 : {v : ℕ // v = block 429661 q r209.val 1400} := by
  have h := Eq.refl (block 429661 q r209.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h210 : r210.val = sModNat q 295400 :=
  joinBlocks 429661 q 294000 1400 r209.val r210.val modulus h209 r210.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r211 : {v : ℕ // v = block 429661 q r210.val 1400} := by
  have h := Eq.refl (block 429661 q r210.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h211 : r211.val = sModNat q 296800 :=
  joinBlocks 429661 q 295400 1400 r210.val r211.val modulus h210 r211.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r212 : {v : ℕ // v = block 429661 q r211.val 1400} := by
  have h := Eq.refl (block 429661 q r211.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h212 : r212.val = sModNat q 298200 :=
  joinBlocks 429661 q 296800 1400 r211.val r212.val modulus h211 r212.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r213 : {v : ℕ // v = block 429661 q r212.val 1400} := by
  have h := Eq.refl (block 429661 q r212.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h213 : r213.val = sModNat q 299600 :=
  joinBlocks 429661 q 298200 1400 r212.val r213.val modulus h212 r213.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r214 : {v : ℕ // v = block 429661 q r213.val 1400} := by
  have h := Eq.refl (block 429661 q r213.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h214 : r214.val = sModNat q 301000 :=
  joinBlocks 429661 q 299600 1400 r213.val r214.val modulus h213 r214.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r215 : {v : ℕ // v = block 429661 q r214.val 1400} := by
  have h := Eq.refl (block 429661 q r214.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h215 : r215.val = sModNat q 302400 :=
  joinBlocks 429661 q 301000 1400 r214.val r215.val modulus h214 r215.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r216 : {v : ℕ // v = block 429661 q r215.val 1400} := by
  have h := Eq.refl (block 429661 q r215.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h216 : r216.val = sModNat q 303800 :=
  joinBlocks 429661 q 302400 1400 r215.val r216.val modulus h215 r216.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r217 : {v : ℕ // v = block 429661 q r216.val 1400} := by
  have h := Eq.refl (block 429661 q r216.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h217 : r217.val = sModNat q 305200 :=
  joinBlocks 429661 q 303800 1400 r216.val r217.val modulus h216 r217.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r218 : {v : ℕ // v = block 429661 q r217.val 1400} := by
  have h := Eq.refl (block 429661 q r217.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h218 : r218.val = sModNat q 306600 :=
  joinBlocks 429661 q 305200 1400 r217.val r218.val modulus h217 r218.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r219 : {v : ℕ // v = block 429661 q r218.val 1400} := by
  have h := Eq.refl (block 429661 q r218.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h219 : r219.val = sModNat q 308000 :=
  joinBlocks 429661 q 306600 1400 r218.val r219.val modulus h218 r219.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r220 : {v : ℕ // v = block 429661 q r219.val 1400} := by
  have h := Eq.refl (block 429661 q r219.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h220 : r220.val = sModNat q 309400 :=
  joinBlocks 429661 q 308000 1400 r219.val r220.val modulus h219 r220.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r221 : {v : ℕ // v = block 429661 q r220.val 1400} := by
  have h := Eq.refl (block 429661 q r220.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h221 : r221.val = sModNat q 310800 :=
  joinBlocks 429661 q 309400 1400 r220.val r221.val modulus h220 r221.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r222 : {v : ℕ // v = block 429661 q r221.val 1400} := by
  have h := Eq.refl (block 429661 q r221.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h222 : r222.val = sModNat q 312200 :=
  joinBlocks 429661 q 310800 1400 r221.val r222.val modulus h221 r222.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r223 : {v : ℕ // v = block 429661 q r222.val 1400} := by
  have h := Eq.refl (block 429661 q r222.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h223 : r223.val = sModNat q 313600 :=
  joinBlocks 429661 q 312200 1400 r222.val r223.val modulus h222 r223.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r224 : {v : ℕ // v = block 429661 q r223.val 1400} := by
  have h := Eq.refl (block 429661 q r223.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h224 : r224.val = sModNat q 315000 :=
  joinBlocks 429661 q 313600 1400 r223.val r224.val modulus h223 r224.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r225 : {v : ℕ // v = block 429661 q r224.val 1400} := by
  have h := Eq.refl (block 429661 q r224.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h225 : r225.val = sModNat q 316400 :=
  joinBlocks 429661 q 315000 1400 r224.val r225.val modulus h224 r225.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r226 : {v : ℕ // v = block 429661 q r225.val 1400} := by
  have h := Eq.refl (block 429661 q r225.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h226 : r226.val = sModNat q 317800 :=
  joinBlocks 429661 q 316400 1400 r225.val r226.val modulus h225 r226.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r227 : {v : ℕ // v = block 429661 q r226.val 1400} := by
  have h := Eq.refl (block 429661 q r226.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h227 : r227.val = sModNat q 319200 :=
  joinBlocks 429661 q 317800 1400 r226.val r227.val modulus h226 r227.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r228 : {v : ℕ // v = block 429661 q r227.val 1400} := by
  have h := Eq.refl (block 429661 q r227.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h228 : r228.val = sModNat q 320600 :=
  joinBlocks 429661 q 319200 1400 r227.val r228.val modulus h227 r228.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r229 : {v : ℕ // v = block 429661 q r228.val 1400} := by
  have h := Eq.refl (block 429661 q r228.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h229 : r229.val = sModNat q 322000 :=
  joinBlocks 429661 q 320600 1400 r228.val r229.val modulus h228 r229.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r230 : {v : ℕ // v = block 429661 q r229.val 1400} := by
  have h := Eq.refl (block 429661 q r229.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h230 : r230.val = sModNat q 323400 :=
  joinBlocks 429661 q 322000 1400 r229.val r230.val modulus h229 r230.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r231 : {v : ℕ // v = block 429661 q r230.val 1400} := by
  have h := Eq.refl (block 429661 q r230.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h231 : r231.val = sModNat q 324800 :=
  joinBlocks 429661 q 323400 1400 r230.val r231.val modulus h230 r231.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r232 : {v : ℕ // v = block 429661 q r231.val 1400} := by
  have h := Eq.refl (block 429661 q r231.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h232 : r232.val = sModNat q 326200 :=
  joinBlocks 429661 q 324800 1400 r231.val r232.val modulus h231 r232.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r233 : {v : ℕ // v = block 429661 q r232.val 1400} := by
  have h := Eq.refl (block 429661 q r232.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h233 : r233.val = sModNat q 327600 :=
  joinBlocks 429661 q 326200 1400 r232.val r233.val modulus h232 r233.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r234 : {v : ℕ // v = block 429661 q r233.val 1400} := by
  have h := Eq.refl (block 429661 q r233.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h234 : r234.val = sModNat q 329000 :=
  joinBlocks 429661 q 327600 1400 r233.val r234.val modulus h233 r234.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r235 : {v : ℕ // v = block 429661 q r234.val 1400} := by
  have h := Eq.refl (block 429661 q r234.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h235 : r235.val = sModNat q 330400 :=
  joinBlocks 429661 q 329000 1400 r234.val r235.val modulus h234 r235.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r236 : {v : ℕ // v = block 429661 q r235.val 1400} := by
  have h := Eq.refl (block 429661 q r235.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h236 : r236.val = sModNat q 331800 :=
  joinBlocks 429661 q 330400 1400 r235.val r236.val modulus h235 r236.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r237 : {v : ℕ // v = block 429661 q r236.val 1400} := by
  have h := Eq.refl (block 429661 q r236.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h237 : r237.val = sModNat q 333200 :=
  joinBlocks 429661 q 331800 1400 r236.val r237.val modulus h236 r237.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r238 : {v : ℕ // v = block 429661 q r237.val 1400} := by
  have h := Eq.refl (block 429661 q r237.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h238 : r238.val = sModNat q 334600 :=
  joinBlocks 429661 q 333200 1400 r237.val r238.val modulus h237 r238.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r239 : {v : ℕ // v = block 429661 q r238.val 1400} := by
  have h := Eq.refl (block 429661 q r238.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h239 : r239.val = sModNat q 336000 :=
  joinBlocks 429661 q 334600 1400 r238.val r239.val modulus h238 r239.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r240 : {v : ℕ // v = block 429661 q r239.val 1400} := by
  have h := Eq.refl (block 429661 q r239.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h240 : r240.val = sModNat q 337400 :=
  joinBlocks 429661 q 336000 1400 r239.val r240.val modulus h239 r240.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r241 : {v : ℕ // v = block 429661 q r240.val 1400} := by
  have h := Eq.refl (block 429661 q r240.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h241 : r241.val = sModNat q 338800 :=
  joinBlocks 429661 q 337400 1400 r240.val r241.val modulus h240 r241.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r242 : {v : ℕ // v = block 429661 q r241.val 1400} := by
  have h := Eq.refl (block 429661 q r241.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h242 : r242.val = sModNat q 340200 :=
  joinBlocks 429661 q 338800 1400 r241.val r242.val modulus h241 r242.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r243 : {v : ℕ // v = block 429661 q r242.val 1400} := by
  have h := Eq.refl (block 429661 q r242.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h243 : r243.val = sModNat q 341600 :=
  joinBlocks 429661 q 340200 1400 r242.val r243.val modulus h242 r243.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r244 : {v : ℕ // v = block 429661 q r243.val 1400} := by
  have h := Eq.refl (block 429661 q r243.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h244 : r244.val = sModNat q 343000 :=
  joinBlocks 429661 q 341600 1400 r243.val r244.val modulus h243 r244.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r245 : {v : ℕ // v = block 429661 q r244.val 1400} := by
  have h := Eq.refl (block 429661 q r244.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h245 : r245.val = sModNat q 344400 :=
  joinBlocks 429661 q 343000 1400 r244.val r245.val modulus h244 r245.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r246 : {v : ℕ // v = block 429661 q r245.val 1400} := by
  have h := Eq.refl (block 429661 q r245.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h246 : r246.val = sModNat q 345800 :=
  joinBlocks 429661 q 344400 1400 r245.val r246.val modulus h245 r246.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r247 : {v : ℕ // v = block 429661 q r246.val 1400} := by
  have h := Eq.refl (block 429661 q r246.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h247 : r247.val = sModNat q 347200 :=
  joinBlocks 429661 q 345800 1400 r246.val r247.val modulus h246 r247.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r248 : {v : ℕ // v = block 429661 q r247.val 1400} := by
  have h := Eq.refl (block 429661 q r247.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h248 : r248.val = sModNat q 348600 :=
  joinBlocks 429661 q 347200 1400 r247.val r248.val modulus h247 r248.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r249 : {v : ℕ // v = block 429661 q r248.val 1400} := by
  have h := Eq.refl (block 429661 q r248.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h249 : r249.val = sModNat q 350000 :=
  joinBlocks 429661 q 348600 1400 r248.val r249.val modulus h248 r249.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r250 : {v : ℕ // v = block 429661 q r249.val 1400} := by
  have h := Eq.refl (block 429661 q r249.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h250 : r250.val = sModNat q 351400 :=
  joinBlocks 429661 q 350000 1400 r249.val r250.val modulus h249 r250.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r251 : {v : ℕ // v = block 429661 q r250.val 1400} := by
  have h := Eq.refl (block 429661 q r250.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h251 : r251.val = sModNat q 352800 :=
  joinBlocks 429661 q 351400 1400 r250.val r251.val modulus h250 r251.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r252 : {v : ℕ // v = block 429661 q r251.val 1400} := by
  have h := Eq.refl (block 429661 q r251.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h252 : r252.val = sModNat q 354200 :=
  joinBlocks 429661 q 352800 1400 r251.val r252.val modulus h251 r252.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r253 : {v : ℕ // v = block 429661 q r252.val 1400} := by
  have h := Eq.refl (block 429661 q r252.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h253 : r253.val = sModNat q 355600 :=
  joinBlocks 429661 q 354200 1400 r252.val r253.val modulus h252 r253.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r254 : {v : ℕ // v = block 429661 q r253.val 1400} := by
  have h := Eq.refl (block 429661 q r253.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h254 : r254.val = sModNat q 357000 :=
  joinBlocks 429661 q 355600 1400 r253.val r254.val modulus h253 r254.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r255 : {v : ℕ // v = block 429661 q r254.val 1400} := by
  have h := Eq.refl (block 429661 q r254.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h255 : r255.val = sModNat q 358400 :=
  joinBlocks 429661 q 357000 1400 r254.val r255.val modulus h254 r255.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r256 : {v : ℕ // v = block 429661 q r255.val 1400} := by
  have h := Eq.refl (block 429661 q r255.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h256 : r256.val = sModNat q 359800 :=
  joinBlocks 429661 q 358400 1400 r255.val r256.val modulus h255 r256.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r257 : {v : ℕ // v = block 429661 q r256.val 1400} := by
  have h := Eq.refl (block 429661 q r256.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h257 : r257.val = sModNat q 361200 :=
  joinBlocks 429661 q 359800 1400 r256.val r257.val modulus h256 r257.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r258 : {v : ℕ // v = block 429661 q r257.val 1400} := by
  have h := Eq.refl (block 429661 q r257.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h258 : r258.val = sModNat q 362600 :=
  joinBlocks 429661 q 361200 1400 r257.val r258.val modulus h257 r258.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r259 : {v : ℕ // v = block 429661 q r258.val 1400} := by
  have h := Eq.refl (block 429661 q r258.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h259 : r259.val = sModNat q 364000 :=
  joinBlocks 429661 q 362600 1400 r258.val r259.val modulus h258 r259.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r260 : {v : ℕ // v = block 429661 q r259.val 1400} := by
  have h := Eq.refl (block 429661 q r259.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h260 : r260.val = sModNat q 365400 :=
  joinBlocks 429661 q 364000 1400 r259.val r260.val modulus h259 r260.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r261 : {v : ℕ // v = block 429661 q r260.val 1400} := by
  have h := Eq.refl (block 429661 q r260.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h261 : r261.val = sModNat q 366800 :=
  joinBlocks 429661 q 365400 1400 r260.val r261.val modulus h260 r261.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r262 : {v : ℕ // v = block 429661 q r261.val 1400} := by
  have h := Eq.refl (block 429661 q r261.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h262 : r262.val = sModNat q 368200 :=
  joinBlocks 429661 q 366800 1400 r261.val r262.val modulus h261 r262.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r263 : {v : ℕ // v = block 429661 q r262.val 1400} := by
  have h := Eq.refl (block 429661 q r262.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h263 : r263.val = sModNat q 369600 :=
  joinBlocks 429661 q 368200 1400 r262.val r263.val modulus h262 r263.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r264 : {v : ℕ // v = block 429661 q r263.val 1400} := by
  have h := Eq.refl (block 429661 q r263.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h264 : r264.val = sModNat q 371000 :=
  joinBlocks 429661 q 369600 1400 r263.val r264.val modulus h263 r264.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r265 : {v : ℕ // v = block 429661 q r264.val 1400} := by
  have h := Eq.refl (block 429661 q r264.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h265 : r265.val = sModNat q 372400 :=
  joinBlocks 429661 q 371000 1400 r264.val r265.val modulus h264 r265.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r266 : {v : ℕ // v = block 429661 q r265.val 1400} := by
  have h := Eq.refl (block 429661 q r265.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h266 : r266.val = sModNat q 373800 :=
  joinBlocks 429661 q 372400 1400 r265.val r266.val modulus h265 r266.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r267 : {v : ℕ // v = block 429661 q r266.val 1400} := by
  have h := Eq.refl (block 429661 q r266.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h267 : r267.val = sModNat q 375200 :=
  joinBlocks 429661 q 373800 1400 r266.val r267.val modulus h266 r267.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r268 : {v : ℕ // v = block 429661 q r267.val 1400} := by
  have h := Eq.refl (block 429661 q r267.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h268 : r268.val = sModNat q 376600 :=
  joinBlocks 429661 q 375200 1400 r267.val r268.val modulus h267 r268.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r269 : {v : ℕ // v = block 429661 q r268.val 1400} := by
  have h := Eq.refl (block 429661 q r268.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h269 : r269.val = sModNat q 378000 :=
  joinBlocks 429661 q 376600 1400 r268.val r269.val modulus h268 r269.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r270 : {v : ℕ // v = block 429661 q r269.val 1400} := by
  have h := Eq.refl (block 429661 q r269.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h270 : r270.val = sModNat q 379400 :=
  joinBlocks 429661 q 378000 1400 r269.val r270.val modulus h269 r270.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r271 : {v : ℕ // v = block 429661 q r270.val 1400} := by
  have h := Eq.refl (block 429661 q r270.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h271 : r271.val = sModNat q 380800 :=
  joinBlocks 429661 q 379400 1400 r270.val r271.val modulus h270 r271.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r272 : {v : ℕ // v = block 429661 q r271.val 1400} := by
  have h := Eq.refl (block 429661 q r271.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h272 : r272.val = sModNat q 382200 :=
  joinBlocks 429661 q 380800 1400 r271.val r272.val modulus h271 r272.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r273 : {v : ℕ // v = block 429661 q r272.val 1400} := by
  have h := Eq.refl (block 429661 q r272.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h273 : r273.val = sModNat q 383600 :=
  joinBlocks 429661 q 382200 1400 r272.val r273.val modulus h272 r273.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r274 : {v : ℕ // v = block 429661 q r273.val 1400} := by
  have h := Eq.refl (block 429661 q r273.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h274 : r274.val = sModNat q 385000 :=
  joinBlocks 429661 q 383600 1400 r273.val r274.val modulus h273 r274.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r275 : {v : ℕ // v = block 429661 q r274.val 1400} := by
  have h := Eq.refl (block 429661 q r274.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h275 : r275.val = sModNat q 386400 :=
  joinBlocks 429661 q 385000 1400 r274.val r275.val modulus h274 r275.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r276 : {v : ℕ // v = block 429661 q r275.val 1400} := by
  have h := Eq.refl (block 429661 q r275.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h276 : r276.val = sModNat q 387800 :=
  joinBlocks 429661 q 386400 1400 r275.val r276.val modulus h275 r276.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r277 : {v : ℕ // v = block 429661 q r276.val 1400} := by
  have h := Eq.refl (block 429661 q r276.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h277 : r277.val = sModNat q 389200 :=
  joinBlocks 429661 q 387800 1400 r276.val r277.val modulus h276 r277.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r278 : {v : ℕ // v = block 429661 q r277.val 1400} := by
  have h := Eq.refl (block 429661 q r277.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h278 : r278.val = sModNat q 390600 :=
  joinBlocks 429661 q 389200 1400 r277.val r278.val modulus h277 r278.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r279 : {v : ℕ // v = block 429661 q r278.val 1400} := by
  have h := Eq.refl (block 429661 q r278.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h279 : r279.val = sModNat q 392000 :=
  joinBlocks 429661 q 390600 1400 r278.val r279.val modulus h278 r279.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r280 : {v : ℕ // v = block 429661 q r279.val 1400} := by
  have h := Eq.refl (block 429661 q r279.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h280 : r280.val = sModNat q 393400 :=
  joinBlocks 429661 q 392000 1400 r279.val r280.val modulus h279 r280.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r281 : {v : ℕ // v = block 429661 q r280.val 1400} := by
  have h := Eq.refl (block 429661 q r280.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h281 : r281.val = sModNat q 394800 :=
  joinBlocks 429661 q 393400 1400 r280.val r281.val modulus h280 r281.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r282 : {v : ℕ // v = block 429661 q r281.val 1400} := by
  have h := Eq.refl (block 429661 q r281.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h282 : r282.val = sModNat q 396200 :=
  joinBlocks 429661 q 394800 1400 r281.val r282.val modulus h281 r282.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r283 : {v : ℕ // v = block 429661 q r282.val 1400} := by
  have h := Eq.refl (block 429661 q r282.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h283 : r283.val = sModNat q 397600 :=
  joinBlocks 429661 q 396200 1400 r282.val r283.val modulus h282 r283.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r284 : {v : ℕ // v = block 429661 q r283.val 1400} := by
  have h := Eq.refl (block 429661 q r283.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h284 : r284.val = sModNat q 399000 :=
  joinBlocks 429661 q 397600 1400 r283.val r284.val modulus h283 r284.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r285 : {v : ℕ // v = block 429661 q r284.val 1400} := by
  have h := Eq.refl (block 429661 q r284.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h285 : r285.val = sModNat q 400400 :=
  joinBlocks 429661 q 399000 1400 r284.val r285.val modulus h284 r285.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r286 : {v : ℕ // v = block 429661 q r285.val 1400} := by
  have h := Eq.refl (block 429661 q r285.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h286 : r286.val = sModNat q 401800 :=
  joinBlocks 429661 q 400400 1400 r285.val r286.val modulus h285 r286.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r287 : {v : ℕ // v = block 429661 q r286.val 1400} := by
  have h := Eq.refl (block 429661 q r286.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h287 : r287.val = sModNat q 403200 :=
  joinBlocks 429661 q 401800 1400 r286.val r287.val modulus h286 r287.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r288 : {v : ℕ // v = block 429661 q r287.val 1400} := by
  have h := Eq.refl (block 429661 q r287.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h288 : r288.val = sModNat q 404600 :=
  joinBlocks 429661 q 403200 1400 r287.val r288.val modulus h287 r288.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r289 : {v : ℕ // v = block 429661 q r288.val 1400} := by
  have h := Eq.refl (block 429661 q r288.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h289 : r289.val = sModNat q 406000 :=
  joinBlocks 429661 q 404600 1400 r288.val r289.val modulus h288 r289.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r290 : {v : ℕ // v = block 429661 q r289.val 1400} := by
  have h := Eq.refl (block 429661 q r289.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h290 : r290.val = sModNat q 407400 :=
  joinBlocks 429661 q 406000 1400 r289.val r290.val modulus h289 r290.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r291 : {v : ℕ // v = block 429661 q r290.val 1400} := by
  have h := Eq.refl (block 429661 q r290.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h291 : r291.val = sModNat q 408800 :=
  joinBlocks 429661 q 407400 1400 r290.val r291.val modulus h290 r291.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r292 : {v : ℕ // v = block 429661 q r291.val 1400} := by
  have h := Eq.refl (block 429661 q r291.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h292 : r292.val = sModNat q 410200 :=
  joinBlocks 429661 q 408800 1400 r291.val r292.val modulus h291 r292.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r293 : {v : ℕ // v = block 429661 q r292.val 1400} := by
  have h := Eq.refl (block 429661 q r292.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h293 : r293.val = sModNat q 411600 :=
  joinBlocks 429661 q 410200 1400 r292.val r293.val modulus h292 r293.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r294 : {v : ℕ // v = block 429661 q r293.val 1400} := by
  have h := Eq.refl (block 429661 q r293.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h294 : r294.val = sModNat q 413000 :=
  joinBlocks 429661 q 411600 1400 r293.val r294.val modulus h293 r294.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r295 : {v : ℕ // v = block 429661 q r294.val 1400} := by
  have h := Eq.refl (block 429661 q r294.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h295 : r295.val = sModNat q 414400 :=
  joinBlocks 429661 q 413000 1400 r294.val r295.val modulus h294 r295.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r296 : {v : ℕ // v = block 429661 q r295.val 1400} := by
  have h := Eq.refl (block 429661 q r295.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h296 : r296.val = sModNat q 415800 :=
  joinBlocks 429661 q 414400 1400 r295.val r296.val modulus h295 r296.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r297 : {v : ℕ // v = block 429661 q r296.val 1400} := by
  have h := Eq.refl (block 429661 q r296.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h297 : r297.val = sModNat q 417200 :=
  joinBlocks 429661 q 415800 1400 r296.val r297.val modulus h296 r297.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r298 : {v : ℕ // v = block 429661 q r297.val 1400} := by
  have h := Eq.refl (block 429661 q r297.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h298 : r298.val = sModNat q 418600 :=
  joinBlocks 429661 q 417200 1400 r297.val r298.val modulus h297 r298.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r299 : {v : ℕ // v = block 429661 q r298.val 1400} := by
  have h := Eq.refl (block 429661 q r298.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h299 : r299.val = sModNat q 420000 :=
  joinBlocks 429661 q 418600 1400 r298.val r299.val modulus h298 r299.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r300 : {v : ℕ // v = block 429661 q r299.val 1400} := by
  have h := Eq.refl (block 429661 q r299.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h300 : r300.val = sModNat q 421400 :=
  joinBlocks 429661 q 420000 1400 r299.val r300.val modulus h299 r300.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r301 : {v : ℕ // v = block 429661 q r300.val 1400} := by
  have h := Eq.refl (block 429661 q r300.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h301 : r301.val = sModNat q 422800 :=
  joinBlocks 429661 q 421400 1400 r300.val r301.val modulus h300 r301.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r302 : {v : ℕ // v = block 429661 q r301.val 1400} := by
  have h := Eq.refl (block 429661 q r301.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h302 : r302.val = sModNat q 424200 :=
  joinBlocks 429661 q 422800 1400 r301.val r302.val modulus h301 r302.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r303 : {v : ℕ // v = block 429661 q r302.val 1400} := by
  have h := Eq.refl (block 429661 q r302.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h303 : r303.val = sModNat q 425600 :=
  joinBlocks 429661 q 424200 1400 r302.val r303.val modulus h302 r303.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r304 : {v : ℕ // v = block 429661 q r303.val 1400} := by
  have h := Eq.refl (block 429661 q r303.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h304 : r304.val = sModNat q 427000 :=
  joinBlocks 429661 q 425600 1400 r303.val r304.val modulus h303 r304.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r305 : {v : ℕ // v = block 429661 q r304.val 1400} := by
  have h := Eq.refl (block 429661 q r304.val 1400)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h305 : r305.val = sModNat q 428400 :=
  joinBlocks 429661 q 427000 1400 r304.val r305.val modulus h304 r305.property

set_option maxRecDepth 88000 in
set_option maxHeartbeats 5000000 in
private noncomputable def r306 : {v : ℕ // v = block 429661 q r305.val 1259} := by
  have h := Eq.refl (block 429661 q r305.val 1259)
  conv at h =>
    lhs
    whnf
  exact pack h

private theorem h306 : r306.val = sModNat q 429659 :=
  joinBlocks 429661 q 428400 1259 r305.val r306.val modulus h305 r306.property

theorem nonzero : sModNat (2^429661-1) 429659 ≠ 0 := by
  rw [← modulus, ← h306]
  decide +kernel

end LL429661

theorem OMA.solution : OMA.R_oeis_a176549_R1_H2_R1_H1_R1.H1 :=
  LL429661.nonzero
