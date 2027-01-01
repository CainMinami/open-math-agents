-- corrects: mo-279514
import Mathlib

/-!
# 非零参数下的仿射曲面是否都可缩？

MathOverflow 279514 (https://mathoverflow.net/questions/279514) 的拓扑问题。
原式中两项的分子之差含有公因子 z。先在多项式环中约去它，
故曲面包含 z = 0 上的直线 2x - 3y = 1。
这里使用复数通常拓扑诱导的子空间拓扑。

这族曲面也可用原帖所引 Zaidenberg 讲义中的构造描述。
取 hₐ(u,v) = (u+1)² - (v+1)³ + auv，则 F a x y z + 1 是
hₐ(xz,yz)/z 约分所得的多项式。曲面是这一 hyperbolic modification
在 1 处的纤维。参见 https://arxiv.org/abs/math/9801075 §4.3，定义 4.4。
-/

namespace OMA.S_mo_279514_c2

def F (a x y z : ℂ) : ℂ :=
  2*x - 3*y + z*(x^2 - 3*y^2) - z^2*y^3 + a*x*y*z - 1

def surface (a : ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | F a p.1 p.2.1 p.2.2 = 0}

theorem main : ∀ a : ℂ, a ≠ 0 → ContractibleSpace ↥(surface a) := by
  sorry

end OMA.S_mo_279514_c2
