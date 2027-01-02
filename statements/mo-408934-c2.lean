-- corrects: mo-408934
import Mathlib

/-!
# Schwartz 卷积保持普通符号与经典符号
原题 https://mathoverflow.net/questions/408934

采用经典符号的 Euler 算子判据。记 R = ξ·∂ξ。对每个 N 要求
(R-m+N-1)⋯(R-m)a ∈ S^(m-N)，包括 N = 0。
这刻画的是步长为一的完整齐次渐近展开。确实，正向由各因子消去相应的
齐次项且 R 保持符号阶得到。反向令 b=(R-m)a，按展开长度归纳先将 b
展开至余项 S^(m-N)。将 b 的 m-j 次项除以 -j (j ≥ 1)，从 a 减去
这些带截断的项得到 c。此时 (R-m)c ∈ S^(m-N)。在单位球面上沿射线
积分 ∂r(r^(-m)c(rω))，得到光滑极限即首项，尾积分为 O(r^(-N))。
所有角导数满足相同估计，径向导数由方程恢复，故余项属于 S^(m-N)。
各长度的展开由齐次项唯一性相容。
-/

namespace OMA.S_mo_408934_c2
open MeasureTheory
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def SymbolClass (m : ℝ) (a : E n → F) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x,
    ‖iteratedFDeriv ℝ k a x‖ ≤ C * (1 + ‖x‖) ^ (m - k)

noncomputable def radial (m : ℝ) (a : E n → F) (x : E n) : F :=
  fderiv ℝ a x x - m • a x

def ClassicalTo : ℕ → ℝ → (E n → F) → Prop
  | 0, m, a => SymbolClass m a
  | k + 1, m, a => SymbolClass m a ∧ ClassicalTo k (m - 1) (radial m a)

def ClassicalSymbol (m : ℝ) (a : E n → F) : Prop := ∀ k, ClassicalTo k m a

theorem main : ∀ (n : ℕ) (m : ℝ) (φ : SchwartzMap (E n) ℂ) (a : E n → ℂ),
    (SymbolClass m a → SymbolClass m (fun x => ∫ y, φ y * a (x - y))) ∧
    (ClassicalSymbol m a → ClassicalSymbol m (fun x => ∫ y, φ y * a (x - y))) := by
  sorry

end OMA.S_mo_408934_c2
