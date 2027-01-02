import OMAReductions.R_oeis_a077713_R1_H1_R1_H1_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A077713 and https://github.com/lefttosolve2/open-math-agents/pull/428942
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429289 (first residual block)
-- Credit: @ErwinTxp and @SultanovIlnur (radix-16 modular powering, adapted)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403074
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380307

/-!
For each selected digit d at position k, the proposed prime is
p = d * 10^k + (t mod 10^k). It suffices to show that 2^p mod p differs
from 2. Compute this by scanning the octal digits of p from the
most significant down, reducing after each digit. The kernel checks the
original mask in 31 blocks of 27 positions and nine digits per position.
The 544 selected candidates lie in the interval 838 ≤ k < 1675.
-/

namespace OMA.A077713SecondBlock

private def stp (q e j a : ℕ) : ℕ := (a ^ 8 * 2 ^ ((e >>> (3*j)) % 8)) % q

private def fe (q e : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | j + 1, a => match a with
    | 0 => fe q e j (stp q e j 0)
    | b + 1 => fe q e j (stp q e j (b + 1))

private theorem fe_succ (q e j a : ℕ) : fe q e (j + 1) a = fe q e j (stp q e j a) := by
  cases a <;> rfl

private theorem fe_spec (q e : ℕ) : ∀ n a, fe q e n a % q = a ^ (8 ^ n) * 2 ^ (e % 8 ^ n) % q := by
  intro n
  induction n with
  | zero => intro a; simp [fe, Nat.mod_one]
  | succ n ih =>
    intro a
    have key : ∀ X Y : ℕ, (X % q) ^ (8 ^ n) * Y % q = X ^ (8 ^ n) * Y % q := by
      intro X Y
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    rw [fe_succ, ih, stp, Nat.shiftRight_eq_div_pow, pow_mul, show (2:ℕ)^3 = 8 by rfl,
        key, Nat.mod_pow_succ]
    congr 1
    ring

private def pw (q e : ℕ) : ℕ := fe q e (Nat.log2 e / 3 + 1) 1 % q

private theorem pw_eq (q e : ℕ) : pw q e = 2 ^ e % q := by
  unfold pw
  rw [fe_spec, one_pow, one_mul]
  congr 2
  apply Nat.mod_eq_of_lt
  calc e < 2 ^ (Nat.log2 e + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ (3 * (Nat.log2 e / 3 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 8 ^ (Nat.log2 e / 3 + 1) := by rw [pow_mul]; norm_num

private theorem composite (p : ℕ) (h : (decide (2 < p) && (pw p p != 2)) = true) :
    ¬ p.Prime := by
  intro hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, pw_eq] at h
  have ff : ((2 ^ p : ℕ) : ℤ) ≡ ((2 : ℕ) : ℤ) [ZMOD ((p : ℕ) : ℤ)] := by
    push_cast
    exact Int.ModEq.pow_prime_eq_self hp 2
  rw [Int.natCast_modEq_iff] at ff
  unfold Nat.ModEq at ff
  exact h.2 (ff.trans (Nat.mod_eq_of_lt h.1))

-- These are definitionally the two constants bound by the parent hypothesis.
private def t : ℕ := ((List.range 55).map fun i =>
    let z := 0x3e7ac2ad7fcdb2a5e40ad478214e7439801c005263fee3be92a3e943535b1edf7acb924bcf280562ccc6cbb0c2218bf1b87b98006159c7619a071247cfa0ee7e2466ea3cbf32787ff534f15a5e5779bd4c1c39712e3978737d8a18811af3cf3cb763d9fdb2613 / 30000^i % 30000
    z % 10 * 10^(z / 10)).sum
private def mask : ℕ := 0x400000028002000804000003020300100040600000420200a004011020604004042800020080010030040a0004d042c20801040000484001000000002400000000a042120000040040404002000400040100040008018000000800000008081000090055000410001000000a14090800008441400240184000200284100080081000180080190b624469002801040a0200480010100400000000000080342005080141120000200041800100013202020004020000200203000000110029080084811184004420028100c100200004230080020000800268090000000080000008080200200000840004840000000000800000000492004800090000901080446880040000000000902000010140000810004100000114008000000002400000001404802080084018101003000000080100809000042000000c0818000004010000140a00000000218084000010800800480008000200000c00000001401000900004404101090c08000000080000810001100480400108000004800410000004000000800004000300401400040000214280e00010000110000000000000140001c00004000000008000a00040410200800000a0500480000020000080080140020020001140000049089420000040414400021c0000800800000004000008404840088502000000100000000000040011000800000c000000009020c00000000880800580c000105400100000008805801400008040e00800590400001000000100185808100600410080010000041010019001200c003044002010044808000080148100000c060408040001000040500400c640a900040004001090c0c80808100200008014014140100210080001a001

private def test (k d : ℕ) : Bool :=
  let x := t % 10^k
  let bit := 6*(k-838) + 2*((d-1)/3) + ((x+d)%3-1)
  if (x+d)%3 = 0 then true
  else if mask.testBit bit then
    let p := d*10^k + x
    decide (2 < p) && (pw p p != 2)
  else true

private def block (i : ℕ) : Bool :=
  (List.range 27).all fun j =>
    (List.range 9).all fun r => test (27*i+j+838) (r+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block0 : block 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block1 : block 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block2 : block 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block3 : block 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block4 : block 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block5 : block 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block6 : block 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block7 : block 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block8 : block 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block9 : block 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block10 : block 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block11 : block 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block12 : block 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block13 : block 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block14 : block 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block15 : block 15 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block16 : block 16 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block17 : block 17 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block18 : block 18 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block19 : block 19 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block20 : block 20 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block21 : block 21 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block22 : block 22 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block23 : block 23 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block24 : block 24 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block25 : block 25 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block26 : block 26 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block27 : block 27 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block28 : block 28 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block29 : block 29 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem block30 : block 30 = true := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem checked (i : ℕ) (hi : i < 31) : block i = true := by
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30

private theorem covered (k d : ℕ) (hk : 838 ≤ k) (hu : k < 1675)
    (hd : 1 ≤ d) (he : d ≤ 9) : test k d = true := by
  have h := checked ((k-838)/27) (by omega)
  unfold block at h
  have row := List.all_eq_true.mp h ((k-838)%27) (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row (d-1) (List.mem_range.mpr (by omega))
  rw [show 27*((k-838)/27)+(k-838)%27+838 = k by omega,
      show d-1+1 = d by omega] at entry
  exact entry

end OMA.A077713SecondBlock

open OMA.A077713SecondBlock

theorem OMA.solution : OMA.R_oeis_a077713_R1_H1_R1_H1_R2.H3 := by
  intro k d hk hu hd he x nz selected
  have h := covered k d hk hu hd he
  change (t % 10^k + d)%3 ≠ 0 at nz
  change mask.testBit (6*(k-838) + 2*((d-1)/3) + ((t%10^k+d)%3-1)) = true at selected
  simp only [test, nz, if_false, selected, if_true] at h
  exact composite _ h
