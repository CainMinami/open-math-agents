-- corrects: mo-487286
import Mathlib

/-!
# 三阶偏微分方程组的一个代数特解

原题 https://mathoverflow.net/questions/487286 。沿用原命题在原点附近求经典解的范围。
取原帖的小 h 展开来确定分支。它的 x 一次项要求根号前用减号，且
h² 的系数为 -x/(4(1-x))，故小 x 展开中的偶次项也应取负号。
这里保留原帖列出的两组展开的全部阶数，并给出特解的代数参数式。
-/

open Asymptotics
open scoped Topology

namespace OMA.S_mo_487286_c2

noncomputable def dx (P : ℝ → ℝ → ℝ) (h x : ℝ) : ℝ := deriv (P h) x
noncomputable def dh (P : ℝ → ℝ → ℝ) (h x : ℝ) : ℝ := deriv (fun t => P t x) h

noncomputable def smallH (h x : ℝ) : ℝ :=
  -(h/2)^2*x/(1-x) - (h/2)^4*x/(1-x)^4 -
  2*(h/2)^6*(1+x)*x/(1-x)^7 -
  (h/2)^8*x*(5+14*x+5*x^2)/(1-x)^10

noncomputable def smallX (h x : ℝ) : ℝ :=
  let s := Real.sqrt (1-h^2)
  (s-1)/2*x - h^2*x^2/(4*s^2) - h^2*x^3/(4*s^5) -
  h^2*(1+h^2)*x^4/(4*s^8) - h^2*(4*h^4+13*h^2+4)*x^5/(16*s^11)

/-- 在单位圆上取靠近 (1,0) 的点 (u,v)，参数 t 在零附近。
参数式、三条方程和两个渐近展开由同一个局部经典解同时满足。 -/
theorem main : ∃ (P : ℝ → ℝ → ℝ) (r : ℝ), 0 < r ∧ r < 1 ∧
    (∀ h x : ℝ, |h| < r → |x| < r →
      (∃ u v t : ℝ, 1/2 < u ∧ |t| < 1/2 ∧ u^2 + v^2 = 1 ∧
        h = (1-t)*v ∧ x = t*u ∧ P h x = ((h-v)^2 + 2*x*(u-1))/4) ∧
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ => P p.1 p.2) (h,x) ∧
      let A := x * dx (dx (dx P)) h x
      let B := h * dh (dh (dh P)) h x
      let C := x^3 * dx (dx (dx P)) h x + 3*x^2*h * dx (dx (dh P)) h x +
        3*x*h^2 * dx (dh (dh P)) h x + h^3 * dh (dh (dh P)) h x
      A = C ∧ A = B ∧ B = C) ∧
    (∀ x : ℝ, |x| < r → (fun h => P h x - smallH h x) =O[𝓝[≠] (0 : ℝ)] (fun h => h^10)) ∧
    (∀ h : ℝ, |h| < r → (fun x => P h x - smallX h x) =O[𝓝[≠] (0 : ℝ)] (fun x => x^6)) := by sorry

end OMA.S_mo_487286_c2
