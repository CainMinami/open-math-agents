-- corrects: mo-202519
import Mathlib

/-!
MathOverflow 202519, https://mathoverflow.net/questions/202519

取一对紧集，记录在哪些欧氏空间中可实现稳定相交。即存在一对连续映射，
在对两者分别作充分小的一致扰动后，两幅像仍然相交。紧源空间上紧开拓扑
就是一致收敛拓扑，因此这是由两个紧集的拓扑决定的量。第二个紧集取单点
时，这一条件表示第一个紧集上存在具有稳定值的映射。

例如在实直线上，两单点无法稳定相交，而区间与单点可以。下述不变性适用于
任意紧集对，包括与分支集相交的紧集，无需假设其像仍为嵌入或彼此不交。
-/

namespace OMA.S_mo_202519_c2

def stableIntersections (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Set ℕ :=
  {k | interior {p : C(X, Fin k → ℝ) × C(Y, Fin k → ℝ) |
    ∃ x y, p.1 x = p.2 y} ≠ ∅}

theorem main :
    ∀ (n : ℕ) (Ω : Set (Fin n → ℝ)), IsOpen Ω → IsConnected Ω →
      ∀ f : Ω → (Fin n → ℝ), Continuous f → IsOpenMap f →
        (∀ y, IsDiscrete (f ⁻¹' {y})) →
        ∀ A B : Set Ω, IsCompact A → IsCompact B →
          stableIntersections A B = stableIntersections (f '' A) (f '' B) := by sorry

end OMA.S_mo_202519_c2
