-- corrects: mo-100776
import Mathlib

/-!
MathOverflow 100776, https://mathoverflow.net/questions/100776

二元多项式 f 的外层变量为 z，内层变量为时间。q 可为任意简单闭曲线，
包括沿任意正半径的圆周绕行一圈。Regular 要求沿途次数不降且各根互异，
其中每个时刻的根与 Fin n 的双射无需随时间连续。

相邻采样间按最近邻匹配，步长充分小时即可沿连续轨迹追踪根。
一圈后的置换给出 monodromy。其循环数（包括不动点）等于闭辫的连通分支数。

对于 Lipschitz 参数化（包括通常的圆周参数化），StepOK 只用到多项式系数、
起点的根、步长、模长上界 R 和速度上界 L。逐次二分直至每步都满足判据。
定理证明充分细分后判据必成立，且每个满足判据的步长都能正确匹配。

最后一项回答原帖补充问题。只要沿时间曲线的各系数连续变形，次数保持不变
且根始终互异，变形前后的零点集就同胚。
-/

namespace OMA.S_mo_100776_c2

open scoped unitInterval
open Polynomial

noncomputable def fiberPoly (f : Polynomial (Polynomial ℂ)) (t : ℂ) : Polynomial ℂ :=
  f.map (evalRingHom t)

abbrev Braid (f : Polynomial (Polynomial ℂ)) (q : I → ℂ) :=
  {p : ℂ × ℂ // p.1 ∈ Set.range q ∧ (fiberPoly f p.1).eval p.2 = 0}

def Regular (f : Polynomial (Polynomial ℂ)) (q : I → ℂ) (n : ℕ) : Prop :=
  ∀ t, fiberPoly f (q t) ≠ 0 ∧ (fiberPoly f (q t)).natDegree = n ∧
    Nonempty (Fin n ≃ {z : ℂ // (fiberPoly f (q t)).eval z = 0})

noncomputable def coeffBound (p : Polynomial ℂ) (R : ℝ) : ℝ :=
  ∑ k ∈ p.support, ‖p.coeff k‖ * ((k : ℝ) * R ^ k)

noncomputable def timeBound (f : Polynomial (Polynomial ℂ)) (R M : ℝ) : ℝ :=
  ∑ i ∈ f.support, coeffBound (f.coeff i) R * M ^ i

/-- 以各根为中心的半径 ε 圆盘互不相交，各圆周上多项式值的变化量小于初始模长的下界。 -/
def StepOK (f : Polynomial (Polynomial ℂ)) (q : I → ℂ) (R L : ℝ) (s t : I) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ z, (fiberPoly f (q s)).eval z = 0 →
    (∀ w, (fiberPoly f (q s)).eval w = 0 → z ≠ w → ε + ε < dist z w) ∧
    timeBound f R (‖z‖ + ε) * (L * dist s t) <
      ‖(fiberPoly f (q s)).leadingCoeff‖ * ε ^ f.natDegree

theorem main :
    ∀ (f : Polynomial (Polynomial ℂ)) (q : I → ℂ),
    Continuous q → q 0 = q 1 →
    (∀ s t, q s = q t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) →
    Regular f q f.natDegree →
    (∃ (r : I → Fin f.natDegree → ℂ) (perm : Equiv.Perm (Fin f.natDegree)),
      (∀ i, Continuous fun t => r t i) ∧
      (∀ t, Function.Injective (r t) ∧
        ∀ z, (fiberPoly f (q t)).eval z = 0 ↔ ∃ i, r t i = z) ∧
      (∀ i, r 1 i = r 0 (perm i)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ →
        ∀ i j, i ≠ j → dist (r s i) (r t i) < dist (r s i) (r t j)) ∧
      (∀ R L : ℝ, 1 ≤ R → 0 ≤ L → (∀ s, ‖q s‖ ≤ R) →
        (∀ s t, dist (q s) (q t) ≤ L * dist s t) →
        (∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → StepOK f q R L s t) ∧
        (∀ s t, StepOK f q R L s t →
          ∀ i j, i ≠ j → dist (r s i) (r t i) < dist (r s i) (r t j))) ∧
      Nat.card (ConnectedComponents (Braid f q)) =
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid perm))) ∧
    (∀ F : I → Polynomial (Polynomial ℂ), F 0 = f →
      (∀ k : ℕ, Continuous fun x : I × I => ((F x.1).coeff k).eval (q x.2)) →
      (∀ u, Regular (F u) q f.natDegree) →
      Nonempty (Braid f q ≃ₜ Braid (F 1) q)) := by
  sorry

end OMA.S_mo_100776_c2
