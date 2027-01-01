-- corrects: mo-338328
import Mathlib

/-!
源自 guigux 的 MathOverflow 338328（CC BY-SA 4.0）
https://mathoverflow.net/questions/338328

以有界解为对象，直接从边界值作有限次展开。连续边界数据在紧区间上
总有绝对值上界 M，以下公式只需这个界。截断误差与趋近零点时
解本身的振荡是两件事，故同时给出完整的右极限判据和极限存在时的数列公式。
-/
namespace OMA.S_mo_338328_c2
open Filter Set
open scoped Topology
noncomputable section

def average (a : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1/2) * u (a*x) + (1/4)*(1-x)*u (a*x/(1-x)) + (1/4)*(1+x)*u (a*x/(1+x))

def Solves (a : ℝ) (g f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (1/2 : ℝ) a, f x = g x) ∧
  (∀ x ∈ Ioo (0 : ℝ) (1/2), f x = average a f x)

/-- 一到边界就取 g，深度用尽仍未到边界的分支取零。 -/
def tree (a : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 1/2 ≤ x then g x else 0
  | n+1, x => if 1/2 ≤ x then g x else average a (tree a g n) x

def budget (a x : ℝ) : ℝ :=
  (a*(a-1)/x + (a-x)) / (a-1)^2

def estimate (a : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  tree a g ⌈budget a x / x⌉₊ x

theorem main : ∀ (a : ℝ) (g f : ℝ → ℝ) (M : ℝ),
    1 < a → a < 3/2 → Solves a g f →
    (∃ B : ℝ, ∀ x ∈ Ioc (0 : ℝ) a, |f x| ≤ B) →
    (∀ x ∈ Icc (1/2 : ℝ) a, |g x| ≤ M) →
    (∀ x ∈ Ioc (0 : ℝ) a, |f x - estimate a g x| ≤ M*x) ∧
    (∀ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) ↔ Tendsto (estimate a g) (𝓝[>] 0) (𝓝 L)) ∧
    (∀ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) →
      Tendsto (fun n : ℕ => estimate a g (1 / ((n : ℝ) + 1))) atTop (𝓝 L)) := by sorry

end
end OMA.S_mo_338328_c2
