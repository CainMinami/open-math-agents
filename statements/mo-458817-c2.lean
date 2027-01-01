-- corrects: mo-458817
import Mathlib

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace OMA.S_mo_458817_c2

/-!
https://mathoverflow.net/questions/458817
取环境欧氏空间上的有界连续函数，赋予上确界范数。泛函只使用在 Ω 上的限制。
结论适用于所有有界开集，因而包括光滑域。沿任一直线，连续性迫使原零集
的加权积分等于沿整条直线保持为零的部分的积分。若零附近带状区域的
绝对权重为 o(r)，则泛函在该点 Fréchet 可微。
-/

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev X (n : ℕ) := BoundedContinuousFunction (E n) ℝ

noncomputable def F {n : ℕ} (Ω : Set (E n)) (g : E n → ℝ) (u : X n) : ℝ :=
  ∫ x in Ω ∩ {x | u x = 0}, g x

theorem main :
    ∀ (n : ℕ) (Ω : Set (E n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ g : E n → ℝ, ContDiffOn ℝ ∞ g (closure Ω) →
    ∀ u : X n,
      (∀ (v : X n) (a : ℝ), HasLineDerivAt ℝ (F Ω g) a u v →
        F Ω g u = (∫ x in Ω ∩ {x | u x = 0 ∧ v x = 0}, g x) ∧ a = 0) ∧
      (∀ L : X n →L[ℝ] ℝ, HasFDerivAt (F Ω g) L u → F Ω g u = 0 ∧ L = 0) ∧
      ((∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝 0,
          (∫ x in Ω ∩ {x | ‖u x‖ ≤ |r|}, ‖g x‖) ≤ ε * |r|) →
        HasFDerivAt (F Ω g) (0 : X n →L[ℝ] ℝ) u) := by
  sorry

end OMA.S_mo_458817_c2
