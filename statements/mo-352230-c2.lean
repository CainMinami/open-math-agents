-- corrects: mo-352230
import Mathlib

namespace OMA.S_mo_352230_c2
open Matrix Filter Topology
noncomputable section

/-!
原题 https://mathoverflow.net/questions/352230 只规定各元素的一、二阶矩。
取允许的 k = 1，两个块的大小均为 N，方差为 1。
随机样本由等概率的振幅标签、符号和模 N 反射参数组成。
用特征多项式的全部实根（计重数）定义经验谱测度对测试函数的积分。
-/

abbrev Block (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def chain {n : ℕ} (M : Block n) :=
  Matrix.fromBlocks (0 : Block n) M M.transpose (0 : Block n)

def avg {n : ℕ} (g : Bool → Bool → Fin n → ℝ) : ℝ :=
  (∑ b, ∑ s, ∑ r, g b s r) / (4 * (n : ℝ))

abbrev Ensemble (n : ℕ) := Bool → Bool → Fin n → Block n

def moments {n : ℕ} (M : Ensemble n) : Prop :=
  ∀ i j, avg (fun b s r => M b s r i j) = 0 ∧
    avg (fun b s r => (M b s r i j)^2) = 1

def empirical {n : ℕ} (M : Block n) (f : ℝ → ℝ) : ℝ :=
  (((chain M).charpoly.roots.map (fun x => f (x / Real.sqrt n))).sum) / (2 * (n : ℝ))

def law {n : ℕ} (M : Ensemble n) (f : ℝ → ℝ) : ℝ :=
  avg (fun b s r => empirical (M b s r) f)

def limitLaw (M : ∀ n, Ensemble n) (L : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun n => law (M n) f) atTop (𝓝 (L f))

def atoms (a : Bool → ℝ) (f : ℝ → ℝ) : ℝ :=
  (f (a true) + f (-a true) + f (a false) + f (-a false)) / 4

/-- 以 √N 为除数。每对均方为 1 的振幅都给出一个可实现的四原子平均谱（允许重合），
对所有正尺寸精确成立。因此矩条件既不能确定有限谱分布，也不能确定弱极限。
在 (1,1) 和 (√2,0) 之间交替，甚至能让平均谱没有弱极限。 -/
theorem main :
    (∀ a : Bool → ℝ, (a true)^2 + (a false)^2 = 2 →
      ∃ M : ∀ n, Ensemble n,
        (∀ n, 0 < n → moments (M n) ∧
          (∀ b s r f, empirical (M n b s r) f = (f (a b) + f (-a b)) / 2) ∧
          ∀ f, law (M n) f = atoms a f) ∧ limitLaw M (atoms a)) ∧
    (∃ M : ∀ n, Ensemble n, (∀ n, 0 < n → moments (M n)) ∧
      ¬ ∃ L, limitLaw M L) := by sorry

end
end OMA.S_mo_352230_c2
