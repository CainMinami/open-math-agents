import OMAReductions.R_oeis_a003679_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a003679.R3.H3.R2.H2
-- by @retiredrats: https://github.com/lefttosolve2/open-math-agents/commit/576dcb854906a5cc236ddf4b28115cc84f24f636

/-!
Step `oeis-a003679.R1.H2.R1.H2.R1.H2.R1.H1` (OEIS A003679, sums of three pentagonal numbers):
H1 of the reduction `oeis-a003679.R1.H2.R1.H2.R1.H2.R1`, the band `1000300 < n <= 2000600` of
the non-squarefree case.

The hypotheses are not needed: the whole band is a finite computation, certified by three bit
masks instead of by a witness table.  Bit `m` of `mask` is true when `m = pent a + pent b + pent c`
with `a < 200`, `b < 400` and `765 <= c <= 1155`; here `pent 1155 = 2000460`, and the next value
`pent 1156 = 2003926` lies above the band.  These ranges of `a`, `b`, `c` already suffice.  `checked` verifies in the kernel that every
`m` in `(1000300, 2000600]` has a true bit, `decode` turns a true bit into the three indices, and
`OMA.PentagonalGaps.gap_iff` (imported) rewrites such a triple into the gap identity
`2n = t(t-1) + 2(a^2+ab+b^2)` with `0 <= a`, `0 <= b`, `a + 2b <= t` and `3 | t - a - 2b`.
-/

namespace Band3679

open OMA.S_oeis_a003679

/-- Bit `m` of `nextMask a v k` is true when `m = m' + pent i` for some `i < k` (index `a + i`)
and a true bit `m'` of `v`. -/
def nextMask (a v : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i t => t ||| (v <<< pent (a+i)))

/-- Bits of `pent a + pent b + pent c` with `a < 200`, `b < 400`, `765 <= c < 1156`. -/
def mask : ℕ := nextMask 765 (nextMask 0 (nextMask 0 1 200) 400) 391

/-- Bits of the band `1000300 < n <= 2000600`. -/
def window : ℕ := ((1 <<< 1000300) - 1) <<< 1000301

theorem decode (a v k n : ℕ) (h : (nextMask a v k).testBit n = true) :
    ∃ i j : ℕ, a ≤ i ∧ v.testBit j = true ∧ j + pent i = n := by
  induction k with
  | zero => change (0:ℕ).testBit n = true at h; simp at h
  | succ k ih =>
    change (nextMask a v k ||| (v <<< pent (a+k))).testBit n = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with old|⟨e,b⟩
    · exact ih old
    · exact ⟨a+k,n-pent (a+k),by omega,b,by omega⟩

theorem region (a b n : ℕ) (l : a ≤ n) (h : n < a+b) :
    ((((1:ℕ) <<< b)-1) <<< a).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem checked : mask &&& window = window := by decide +kernel

end Band3679

open Band3679

theorem OMA.solution : OMA.R_oeis_a003679_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ _
  have h : window.testBit n = true := region 1000301 1000300 n (by omega) (by omega)
  have e : (mask &&& window).testBit n = true :=
    (congrArg (fun u => Nat.testBit u n) checked).trans h
  rw [Nat.testBit_land, Bool.and_eq_true] at e
  obtain ⟨c, i1, hc, hi1, ei1⟩ := decode 765 _ 391 n e.1
  obtain ⟨b, i2, hb, hi2, ei2⟩ := decode 0 _ 400 i1 hi1
  obtain ⟨a, k, ha, hk, ek⟩ := decode 0 1 200 i2 hi2
  change ((2:ℕ)^0).testBit k = true at hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
  exact (OMA.PentagonalGaps.gap_iff n).mp ⟨a, b, c, by omega⟩
