-- corrects: mo-427978
import Mathlib

open Set
namespace OMA.S_mo_427978_c2
noncomputable section

/-! 对 MathOverflow 427978 的共享二分解法。采用精确实数查询模型，
只计 f 的求值。每轮先收集互异中点，再按中点查表更新所有目标。
与从 [0,1] 分别做 n 轮二分的 k*n 次查询比较，不估计 Brent 法的耗时。 -/

variable {k : ℕ}

def radius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

def batch (x : Fin k → ℝ) : Finset ℝ := Finset.univ.image x

def advance (c x : Fin k → ℝ) (n : ℕ) (table : ↥(batch x) → ℝ) (i : Fin k) : ℝ :=
  if table ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ < c i
  then x i + radius (n + 1) else x i - radius (n + 1)

def centers (f : ℝ → ℝ) (c : Fin k → ℝ) : ℕ → Fin k → ℝ
  | 0 => fun _ => 1 / 2
  | n + 1 => advance c (centers f c n) n (fun p => f p.val)

def queries (f : ℝ → ℝ) (c : Fin k → ℝ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (batch (centers f c j)).card

/-- 同一组有序精确解在每轮都有误差保证。第 j 轮最多查询 min(k,2^j)
个点，多个目标时从第一轮开始就严格节省查询。 -/
theorem main : ∀ (k : ℕ) (f : ℝ → ℝ) (c : Fin k → ℝ),
    ContinuousOn f (Icc 0 1) → MonotoneOn f (Icc 0 1) →
    Monotone c → (∀ i, 0 < c i) → (∀ i, f 0 < c i) → (∀ i, c i < f 1) →
    (∃ a : Fin k → ℝ, Monotone a ∧ (StrictMono c → StrictMono a) ∧
      ∀ i, a i ∈ Icc 0 1 ∧ f (a i) = c i ∧
        ∀ n, centers f c n i ∈ Icc 0 1 ∧ |centers f c n i - a i| ≤ radius n) ∧
    (∀ n, queries f c n ≤ ∑ j ∈ Finset.range n, min k (2 ^ j)) ∧
    (∀ n, 1 < k → 0 < n → queries f c n < k * n) := by
  sorry

end
end OMA.S_mo_427978_c2
