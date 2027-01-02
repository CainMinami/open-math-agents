-- corrects: mo-248097
import Mathlib

/-!
# Legendre 族截断超几何和的素数幂解释

原题 https://mathoverflow.net/questions/248097

令 q = p^k，n = (p-1)/2，N = (q-1)/2。按 Vlasenko 的 Higher Hasse–Witt
matrices（https://arxiv.org/abs/1605.06440，第 1、5 节），取 Legendre 族
方程的 q-1 次幂中 x^(q-1)y^(q-1) 的系数 A_k(T)。这是 Newton 多边形唯一
内整点 (1,1) 对应的 1×1 矩阵项。这里把族的参数 T 保留为变量。

模 q 时，A_k(T) 在 T = 0 处的 n 阶 Taylor 多项式等于单位
binom(q-1,N) 乘上原题固定长度的 F(T)。先截取参数多项式，再代入
任意 λ ∈ ℤ/qℤ。这样也明确了 λ 的提升选择。

第一层的整个矩阵项在 λ 的值就是模 p 的点数迹。直接把原点数迹同余
提升到模 p² 甚至在光滑纤维上也会失败，最后一项给出反例。
-/

namespace OMA.S_mo_248097_c2

open Polynomial Finset

/-- 保持原题的截断上限。分母 2 和 m! 在所用的各层都是单位。 -/
noncomputable def truncF (p : ℕ) {q : ℕ} (lam : ZMod q) : ZMod q :=
  ∑ m ∈ range ((p - 1) / 2 + 1),
    ((∏ i ∈ range m, ((2 : ZMod q)⁻¹ + i)) * (m.factorial : ZMod q)⁻¹) ^ 2 * lam ^ m

/-- 从内到外的变量依次为 T、x、y。取 (xy)^(q-1) 的系数。 -/
noncomputable def higherHW (q : ℕ) : ℤ[X] :=
  (((X ^ 2 - C (X * (X - 1) * (X - C (X : ℤ[X])))) ^ (q - 1)).coeff
    (q - 1)).coeff (q - 1)

/-- 按 x 坐标逐纤维计数，另加唯一的无穷远点。 -/
def traceA (p : ℕ) [NeZero p] (lam : ZMod p) : ℤ :=
  (p : ℤ) + 1 - (1 + ∑ x : ZMod p,
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x * (x - 1) * (x - lam)).card : ℤ))

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ k : ℕ, 0 < k →
      IsUnit (((p ^ k - 1).choose ((p ^ k - 1) / 2)) : ZMod (p ^ k)) ∧
      ∀ lam : ZMod (p ^ k),
      (∑ m ∈ range ((p - 1) / 2 + 1),
        ((higherHW (p ^ k)).coeff m : ZMod (p ^ k)) * lam ^ m) =
          ((p ^ k - 1).choose ((p ^ k - 1) / 2) : ZMod (p ^ k)) * truncF p lam) ∧
    (∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ lam : ZMod p,
      (traceA p lam : ZMod p) = (higherHW p).eval₂ (Int.castRingHom (ZMod p)) lam ∧
      (traceA p lam : ZMod p) = (-1) ^ ((p - 1) / 2) * truncF p lam) ∧
    (traceA 5 2 : ZMod 25) ≠ (-1) ^ ((5 - 1) / 2) * truncF 5 (2 : ZMod 25) := by
  sorry

end OMA.S_mo_248097_c2
