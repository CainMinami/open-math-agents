-- corrects: oeis-a016729
import Mathlib

/-!
# OEIS A016729 — Chai Wah Wu 的两个猜想（2024-04-13）

https://oeis.org/A016729

用基 (1, ω) 表示 GF(4) = GF(2)[ω]/(ω² + ω + 1)。坐标对 (a,b) 表示 a + bω，
加法逐坐标进行。这里只用到加法和 Hermitian 迹配对。由 ω² = ω + 1 可得
Tr((a + bω) (c + dω)²) = ad + bc，取值于 GF(2)。
允许所有加性自对偶码，不要求 GF(4) 线性或码字重量为偶数。
-/

namespace OMA.S_oeis_a016729_c2

open Finset PowerSeries

abbrev F4 := ZMod 2 × ZMod 2
abbrev Word (n : ℕ) := Fin n → F4

def traceHermitian {n : ℕ} (x y : Word n) : ZMod 2 :=
  ∑ i, ((x i).1 * (y i).2 + (x i).2 * (y i).1)

/-- Type 4^H+。特征为二，含零且对加法封闭即为加性子群。
自对偶性要求该子群等于它关于迹配对的正交补。 -/
def isCode {n : ℕ} (C : Finset (Word n)) : Prop :=
  0 ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
  ∀ x, x ∈ C ↔ ∀ y ∈ C, traceHermitian x y = 0

/-- 所有合格码中最大的最小 Hamming 距离。按序列的起始下标，a(0) = 0。 -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((range (n + 1)).filter fun d =>
    ∃ C : Finset (Word n), isCode C ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y).sup id

def recurrence : Prop :=
  ∀ n : ℕ, 7 < n → a n + a (n - 7) = a (n - 1) + a (n - 6)

def generatingFunction : Prop :=
  PowerSeries.mk (fun n => (a n : ℤ)) * (X ^ 7 - X ^ 6 - X + 1) =
    (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ)

theorem main : recurrence ∧ generatingFunction := by sorry

end OMA.S_oeis_a016729_c2
