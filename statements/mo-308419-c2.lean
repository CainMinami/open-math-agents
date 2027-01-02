-- corrects: mo-308419
import Mathlib

/-!
对每个本原表示给出大比值的精确判据。r² + 1/q 等于
ub - va = 1 的整数解的最小平方长度，因而可用短向量的缺失判定任意阈值。
只考虑指定表示所给的根，合数模数可能另有其他根。
随机模型在 2 ≤ a < N，a < b < 2a 的所有互素对上均匀取样。
用 d = b - a 编号，每行的样本数为 φ(a)。同时给出固定 a 时的条件概率极限。
-/

namespace OMA.S_mo_308419_c2
open Filter Finset
open scoped Topology

def root (a b x : ℤ) : Prop :=
  let q := a^2 + b^2;
  -q ≤ 2*x ∧ 2*x < q ∧ Int.ModEq q (x*b) a ∧ Int.ModEq q (x^2) (-1 : ℤ)

noncomputable def ratio (a b x : ℤ) : ℝ :=
  |(x : ℝ)| / Real.sqrt ((a : ℝ)^2 + (b : ℝ)^2)

noncomputable def hits (ε : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (range a).filter fun d => a.Coprime d ∧
    ∃ x : ℤ, root a (a+d : ℕ) x ∧
      ratio a (a+d : ℕ) x < ((a : ℝ)^2 + ((a+d : ℕ) : ℝ)^2)^ε

theorem main :
    (∀ a b : ℤ, a ≠ b → IsCoprime a b →
      ∃ x : ℤ, root a b x ∧ ∀ T : ℝ,
        T ≤ ratio a b x ^ 2 ↔
        ∀ u v : ℤ, u*b - v*a = 1 →
          T + 1 / ((a : ℝ)^2 + (b : ℝ)^2) ≤ (u : ℝ)^2 + (v : ℝ)^2) ∧
    (∀ ε : ℝ, ε ∈ Set.Icc (0 : ℝ) (1/2) →
      let L : ℝ := if ε = 1/2 then 1 else 0
      Tendsto (fun a : ℕ => ((hits ε a).card : ℝ) / a.totient) atTop (𝓝 L) ∧
      Tendsto (fun N : ℕ => (∑ a ∈ Ico 2 N, ((hits ε a).card : ℝ)) /
        (∑ a ∈ Ico 2 N, (a.totient : ℝ))) atTop (𝓝 L)) := by sorry

end OMA.S_mo_308419_c2
