-- corrects: mo-358297
import Mathlib

/-!
# 平衡多部超图的 Turán 数

原题 https://mathoverflow.net/questions/358297
以下把部数写作 r + 1，将最后一部单列。每条边在每一部恰选一个顶点。
用容斥公式给出精确极值，另给出无需计算该公式的缺边数双边界。
最后一项断言在部数至少为二时，对任意固定正指数，当 ℓ 至少为 n 的该次幂时，缺边比例一致趋于零。
-/

namespace OMA.S_mo_358297_c2

open Finset Filter

abbrev Edge (r n : ℕ) := (Fin r → Fin n) × Fin n

/-- 所有可能的完全子超图的边集，每一部各选 ℓ 个顶点。 -/
def boxes (r n ℓ : ℕ) : Finset (Finset (Edge r n)) :=
  let S := (univ : Finset (Fin n)).powersetCard ℓ
  ((Fintype.piFinset fun _ : Fin r => S) ×ˢ S).image fun p =>
    Fintype.piFinset p.1 ×ˢ p.2

def Avoids {r n : ℕ} (ℓ : ℕ) (H : Finset (Edge r n)) : Prop :=
  ∀ B ∈ boxes r n ℓ, ¬ B ⊆ H

/-- 对完全子超图族做容斥，计算能击中每个完全子超图的有序 m 元边列数（允许重复）。 -/
def sieve (r n ℓ m : ℕ) : ℤ :=
  ∑ T ∈ (boxes r n ℓ).powerset,
    (-1 : ℤ) ^ T.card * ((↑(n ^ (r + 1) - (T.biUnion id).card) : ℤ) ^ m)

/-- 只用完全子超图的并集大小和整数运算计算极值。 -/
def answer (r n ℓ : ℕ) : ℕ :=
  (range (n ^ (r + 1) + 1)).sup fun m =>
    if 0 < sieve r n ℓ m then n ^ (r + 1) - m else 0

theorem main :
    ∀ r : ℕ,
    (∀ n ℓ : ℕ, 1 ≤ ℓ →
      IsGreatest {k : ℕ | ∃ H : Finset (Edge r n), Avoids ℓ H ∧ H.card = k}
        (answer r n ℓ) ∧
      n ^ r * (n + 1 - ℓ) ≤ (n ^ (r + 1) - answer r n ℓ) * ℓ ^ r ∧
      (↑(n ^ (r + 1) - answer r n ℓ) : ℝ) * (ℓ : ℝ) ^ r ≤
        (n : ℝ) ^ (r + 1) * (((r : ℝ) + 1) * Real.log n + 1)) ∧
    (1 ≤ r → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ ℓ : ℕ, (n : ℝ) ^ ε ≤ ℓ → ℓ ≤ n →
        (↑(n ^ (r + 1) - answer r n ℓ) : ℝ) ≤ δ * (n : ℝ) ^ (r + 1)) := by sorry

end OMA.S_mo_358297_c2
