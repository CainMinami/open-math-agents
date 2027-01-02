-- corrects: mo-402538
import Mathlib

/-!
# 单位正方形中最远点贪心抽样的插入距离
https://mathoverflow.net/questions/402538

总样本数 N = n + 1，已选 k 个点，第 i = k + 1 个点的插入距离记为 D。
以独立均匀样本为概率空间，给出每一步的双侧尾界。对任意给定的置信水平，
D 的概率量级为 √((N-k)/(N k))，常数与 N 和 k 无关。除末步外，这与
原帖猜测的曲线乘以 N^(-1/2) 同阶。末步的量级为 1/N。
用欧氏距离的平方进行比较，允许任意打破平局。两侧均控制存在某种
打破平局方式使距离越界的概率。具体地，记 a² = (N-k)/(N k)，
则 P(D < r) ≤ 64 r²/a²，P(D > √8 r) ≤ 2 a²/r²。
-/
namespace OMA.S_mo_402538_c2
open MeasureTheory Set
noncomputable section

def uniformSquare : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))

def samples (N : ℕ) := Measure.pi (fun _ : Fin N => uniformSquare)

def squared (p q : ℝ × ℝ) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

variable {n : ℕ}

def nearest (x : Fin (n+1) → ℝ × ℝ) (s : Finset (Fin (n+1))) (j : Fin (n+1)) : ℝ :=
  (insert 0 s : Finset _).inf' (Finset.insert_nonempty _ _) (fun a => squared (x j) (x a))

def radiusSq (x : Fin (n+1) → ℝ × ℝ) (s : Finset (Fin (n+1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (nearest x s)

/-- 初始点为下标 0。再执行 t 次贪心选点后可能得到的所有下标集合。 -/
def prefixes (x : Fin (n+1) → ℝ × ℝ) : ℕ → Set (Finset (Fin (n+1)))
  | 0 => {{0}}
  | t+1 => {s | ∃ u ∈ prefixes x t, ∃ j, nearest x u j = radiusSq x u ∧ s = insert j u}

theorem main : ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
    (∀ x : Fin (n+1) → ℝ × ℝ, (prefixes x (k-1)).Nonempty) ∧
    ∀ r : ℝ, 0 < r →
    (samples (n+1)).real {x | ∃ s ∈ prefixes x (k-1), radiusSq x s < r^2} *
      ((n+1 : ℕ) - (k : ℝ)) ≤ (64 : ℝ) * (n+1 : ℕ) * (k : ℝ) * r^2 ∧
    (samples (n+1)).real {x | ∃ s ∈ prefixes x (k-1), 8*r^2 < radiusSq x s} *
      (n+1 : ℕ) * (k : ℝ) * r^2 ≤ 2 * ((n+1 : ℕ) - (k : ℝ)) := by sorry

end
end OMA.S_mo_402538_c2
