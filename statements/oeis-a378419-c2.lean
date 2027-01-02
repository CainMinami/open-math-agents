-- corrects: oeis-a378419
import Mathlib

/-!
# OEIS A378419

从 A376842 的定义出发，证明全部正值恰为所列的 21 个数，并验证首次出现的顺序。
10 的倍数在 A376842 中取值为 -1，故只考察其余不小于 2 的底数。

按 A371074 的首层速度约定，S₀ = 0。原表第 12、13 项顺序有误，
4862 首见于底数 19，2486 首见于底数 21。换序不改变原猜想的值集。

来源 https://oeis.org/A378419 和 https://oeis.org/A376842
Marco Ripà, Graham's number stable digits: An exact solution, §3 and Appendix.
Marco Ripà and Aldo Roberto Pessolano, Phase shifts of integer tetration in
squarefree radices, https://hexagonmath.org/2612.12723v1 (含 Lean 附件)。
以下定义改编自该文 PhaseShifts 及 Left to Solve 的 A376842 (@NOELOO6)，
Apache-2.0, Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-/

namespace OMA.S_oeis_a378419_c2

def Dom (a : ℕ) := 2 ≤ a ∧ ¬10 ∣ a

def tet (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => n ^ tet n k

/-- 相邻幂塔相同的十进制末位数。 -/
noncomputable def stableDigits (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  min (padicValNat 2 diff) (padicValNat 5 diff)

noncomputable def S (a b : ℕ) := if b = 0 then 0 else stableDigits a b

/-- 从高度 h 起，每升一层新增的稳定位数恒为 v。 -/
def Stable (a h v : ℕ) :=
  1 ≤ h ∧ ∀ k, h ≤ k + 1 → S a (k + 1) = S a k + v

def FirstStable (a h : ℕ) :=
  (∃ v, Stable a h v) ∧ ∀ i v, Stable a i v → h ≤ i

/-- 首个不同数位上的差按低塔减高塔取模 10。 -/
noncomputable def phaseDigit (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  (10 - (diff / 10 ^ stableDigits n k) % 10) % 10

def compressDigits (s1 s2 s3 s4 : ℕ) : ℕ :=
  if s1 = s3 ∧ s2 = s4 then
    if s1 = s2 then s1 else 10 * s1 + s2
  else 1000 * s1 + 100 * s2 + 10 * s3 + s4

def Occurs (n x : ℕ) : Prop :=
  Dom n ∧ ∃ b, FirstStable n b ∧
    compressDigits (phaseDigit n b) (phaseDigit n (b + 1))
      (phaseDigit n (b + 2)) (phaseDigit n (b + 3)) = x

def FirstOccurrence (n x : ℕ) : Prop :=
  Occurs n x ∧ ∀ m, Occurs m x → n ≤ m

def terms : List ℕ :=
  [8, 46, 6248, 5, 4268, 2684, 6842, 2, 4, 64, 28, 4862, 2486, 8426, 82,
   6, 8624, 9, 3971, 7931, 19]

theorem main :
    (∀ n, Dom n → ∃ x, Occurs n x) ∧
    (∀ x, x ∈ terms ↔ ∃ n, Occurs n x) ∧
    terms.length = 21 ∧ terms.Nodup ∧ (∀ x ∈ terms, 0 < x) ∧
    ∃ hits : List (ℕ × ℕ), hits.map Prod.snd = terms ∧
      (hits.map Prod.fst).Pairwise (· < ·) ∧
      ∀ r ∈ hits, FirstOccurrence r.1 r.2 := by
  sorry

end OMA.S_oeis_a378419_c2
