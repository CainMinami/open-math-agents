import OMAReductions.R_oeis_a077713_R1_H1_R1_H1_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A077713 and https://github.com/lefttosolve2/open-math-agents/pull/428942
-- Credit: @ErwinTxp and @SultanovIlnur (radix-16 modular powering, adapted)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403074
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380307

/-!
For each selected digit d at position k, the proposed prime is
p = d * 10^k + (t mod 10^k). It suffices to show that 2^p mod p differs
from 2. Compute this by scanning the hexadecimal digits of p from the
most significant down, reducing after each digit. The kernel checks the
original mask in 31 blocks of 27 positions and nine digits per position.
-/

namespace OMA.A077713FirstBlock

private def stp (q e j a : ℕ) : ℕ := (a ^ 16 * 2 ^ (e / 16 ^ j % 16)) % q

private def fe (q e : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | j + 1, a => match a with
    | 0 => fe q e j (stp q e j 0)
    | b + 1 => fe q e j (stp q e j (b + 1))

private theorem fe_succ (q e j a : ℕ) : fe q e (j + 1) a = fe q e j (stp q e j a) := by
  cases a <;> rfl

private theorem fe_spec (q e : ℕ) : ∀ n a, fe q e n a % q = a ^ (16 ^ n) * 2 ^ (e % 16 ^ n) % q := by
  intro n
  induction n with
  | zero => intro a; simp [fe, Nat.mod_one]
  | succ n ih =>
    intro a
    have key : ∀ X Y : ℕ, (X % q) ^ (16 ^ n) * Y % q = X ^ (16 ^ n) * Y % q := by
      intro X Y
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    rw [fe_succ, ih, stp, key, Nat.mod_pow_succ]
    congr 1
    ring

private def pw (q e : ℕ) : ℕ := fe q e (Nat.log2 e / 4 + 1) 1 % q

private theorem pw_eq (q e : ℕ) : pw q e = 2 ^ e % q := by
  unfold pw
  rw [fe_spec, one_pow, one_mul]
  congr 2
  apply Nat.mod_eq_of_lt
  calc e < 2 ^ (Nat.log2 e + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ (4 * (Nat.log2 e / 4 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 16 ^ (Nat.log2 e / 4 + 1) := by rw [pow_mul]; norm_num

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
private def mask : ℕ := 0x20521080001400400004000108000000821000011210004000d01400052421800206940c08400a11804000820a06000110009040409000000014a06200500004010010408801010020012030008204140004204100a0220104002400012800020011022b010201800000459000801404020000008000a02314c0000000100001010c002010b102080000000200000094200004696004000482032000380024021086004000408000280040100940000100a081002001000004080000a0001020200202221008100800000023020000700000905300200000020100201000242000450400300001021900200000000010020000200000a2101002000106004211000040121004000010000000001004020020060020002002200010027000210000000000411324001004100100510000200010050000412062000001120010066202180000020120401340100001050020000000100150004000400000000002808828400c0800100000010400000081100041200008100118400001000880000010090005080018400180400400100900000091000000400008080280008000890004000002020410880182010081008000c81080010ac1000000080000000000200001880104025201020000c0000002000008801050840000010040003090001108080000180020000002080000080000000080820040048042000240400000080b000000000000010000000031081000000000200001820008020000004200004c40004200010046002200800420011000008048000e000100000200208000000000280000002c008204200010000000000048480000a8000880000000210000400200000040400000000000000000000000

private def test (k d : ℕ) : Bool :=
  let x := t % 10^k
  let bit := 6*(k-1) + 2*((d-1)/3) + ((x+d)%3-1)
  if (x+d)%3 = 0 then true
  else if mask.testBit bit then
    let p := d*10^k + x
    decide (2 < p) && (pw p p != 2)
  else true

private def block (i : ℕ) : Bool :=
  (List.range 27).all fun j =>
    (List.range 9).all fun r => test (27*i+j+1) (r+1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : block 0 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : block 1 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : block 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : block 3 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : block 4 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : block 5 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : block 6 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : block 7 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : block 8 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : block 9 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : block 10 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : block 11 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : block 12 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block13 : block 13 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block14 : block 14 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : block 15 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block16 : block 16 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block17 : block 17 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block18 : block 18 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block19 : block 19 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block20 : block 20 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block21 : block 21 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block22 : block 22 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block23 : block 23 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block24 : block 24 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block25 : block 25 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block26 : block 26 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block27 : block 27 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block28 : block 28 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block29 : block 29 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem block30 : block 30 = true := by decide +kernel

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

private theorem covered (k d : ℕ) (hk : 1 ≤ k) (hu : k < 838)
    (hd : 1 ≤ d) (he : d ≤ 9) : test k d = true := by
  have h := checked ((k-1)/27) (by omega)
  unfold block at h
  have row := List.all_eq_true.mp h ((k-1)%27) (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row (d-1) (List.mem_range.mpr (by omega))
  rw [show 27*((k-1)/27)+(k-1)%27+1 = k by omega,
      show d-1+1 = d by omega] at entry
  exact entry

end OMA.A077713FirstBlock

open OMA.A077713FirstBlock

theorem OMA.solution : OMA.R_oeis_a077713_R1_H1_R1_H1_R2.H2 := by
  intro k d hk hu hd he x nz selected
  have h := covered k d hk hu hd he
  change (t % 10^k + d)%3 ≠ 0 at nz
  change mask.testBit (6*(k-1) + 2*((d-1)/3) + ((t%10^k+d)%3-1)) = true at selected
  simp only [test, nz, if_false, selected, if_true] at h
  exact composite _ h
