-- corrects: mo-307750
import Mathlib

/-!
https://mathoverflow.net/questions/307750

用有限线性规划逐点求解。题中的空间偏导按环境空间上的经典延拓理解，
方程与终值只施加在线段上，唯一性也只要求线段上的函数值唯一。
不指定法向导数，不增添端点边界条件。

固定连续伪度量 ρ 作为各分量的先验连续性界，M 控制原点值。
在任意稠密采样序列的前 n 项上，引入函数值和偏导数作为独立未知量。
沿坐标轴的一阶差分误差由 ρ 在相应小线段上的最大值控制。
例如当各分量均为 L-Lipschitz 时，可取 ρ(p,q) = L dist(p,q)，误差上界为 L |h|²。
对给定查询点，分别最小化、最大化其函数值即可得区间。
定理给出存在性的有限可行性判据，并证明在原帖的唯一性前提下区间收缩到真值。
给定界若不合适，某个有限阶段就可能不可行。定理不假定已知收敛速率。
-/

namespace OMA.S_mo_307750_c2

noncomputable section
open Set Filter
open scoped Topology

abbrev Point := ℝ × ℝ × ℝ
abbrev Jet := Fin 8 → Point → ℝ
abbrev Coeff := Fin 6 → MvPolynomial (Fin 2) ℝ
abbrev Strip (T : ℝ) := Icc (0 : ℝ) T × Icc (0 : ℝ) 1
abbrev Sample (T : ℝ) := (Point × ℝ) × Strip T

def loc {T : ℝ} (z : Strip T) : Point := (z.1, z.2, 1 - (z.2 : ℝ))
def terminal {T : ℝ} (z : Strip T) : Point := (T, z.2, 1 - (z.2 : ℝ))

/-- 分量依次为 u, t, x, y, xx, xy, yx, yy，其中后七项表示相应偏导数。 -/
def parent (i : Fin 7) : Fin 8 := ![0, 0, 0, 2, 2, 3, 3] i

def axis (i : Fin 7) : Point :=
  ![(1,0,0), (0,1,0), (0,0,1), (0,1,0), (0,0,1), (0,1,0), (0,0,1)] i

def along (p : Point) (i : Fin 7) (h : ℝ) := p + h • axis i

def coeffAt (a : MvPolynomial (Fin 2) ℝ) (x : ℝ) :=
  MvPolynomial.eval (fun i => if i = 0 then x else 1 - x) a

def residual (A : Coeff) (J : Jet) (p : Point) : ℝ :=
  J 1 p + coeffAt (A 0) p.2.1 * J 4 p + coeffAt (A 1) p.2.1 * J 5 p +
  coeffAt (A 2) p.2.1 * J 7 p + coeffAt (A 3) p.2.1 * J 2 p +
  coeffAt (A 4) p.2.1 * J 3 p + coeffAt (A 5) p.2.1 * J 0 p

def Solves (T : ℝ) (A : Coeff) (J : Jet) : Prop :=
  (∀ k, Continuous (J k)) ∧
  (∀ p i r, HasDerivAt (fun s => J (parent i) (along p i s))
    (J i.succ (along p i r)) r) ∧
  ∀ z : Strip T, residual A J (loc z) = 0 ∧ J 0 (terminal z) = 1

abbrev Gauge := C(Point × Point, ℝ)

def Valid (ρ : Gauge) : Prop :=
  (∀ p, ρ (p,p) = 0) ∧ (∀ p q, ρ (p,q) = ρ (q,p)) ∧
  ∀ p q r, ρ (p,r) ≤ ρ (p,q) + ρ (q,r)

def variation (ρ : Gauge) (i : Fin 7) : C((Point × ℝ) × Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun w => ρ (w.1.1, along w.1.1 i (w.2.val * w.1.2)), by unfold along; fun_prop⟩

def errorBound (ρ : Gauge) (i : Fin 7) (s : Point × ℝ) : ℝ :=
  ‖(variation ρ i).curry s‖

def Test {T : ℝ} (A : Coeff) (ρ : Gauge) (J : Jet) (w : Sample T) : Prop :=
  residual A J (loc w.2) = 0 ∧ J 0 (terminal w.2) = 1 ∧
  ∀ i : Fin 7, |J (parent i) (along w.1.1 i w.1.2) - J (parent i) w.1.1 -
    w.1.2 * J i.succ w.1.1| ≤ |w.1.2| * errorBound ρ i w.1

def stencil {T : ℝ} (w : Sample T) : Finset Point := by
  classical
  exact insert (loc w.2) (insert (terminal w.2) (insert w.1.1
    (Finset.univ.image (fun i => along w.1.1 i w.1.2))))

def nodes {T : ℝ} (g : ℕ → Sample T) (z : Strip T) (n : ℕ) : Finset Point := by
  classical
  exact insert 0 (insert (loc z) ((Finset.range n).biUnion fun j => stencil (g j)))

/-- J 仅在 nodes 的有限个点上被读取。 -/
def Fits {T : ℝ} (A : Coeff) (g : ℕ → Sample T) (z : Strip T)
    (ρ : Gauge) (M : ℝ) (n : ℕ) (J : Jet) : Prop :=
  (∀ k, |J k 0| ≤ M) ∧
  (∀ k, ∀ p ∈ nodes g z n, ∀ q ∈ nodes g z n, |J k p - J k q| ≤ ρ (p,q)) ∧
  ∀ j < n, Test A ρ J (g j)

def values {T : ℝ} (A : Coeff) (g : ℕ → Sample T) (z : Strip T)
    (ρ : Gauge) (M : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ J, Fits A g z ρ M n J ∧ J 0 (loc z) = x}

theorem main : ∀ (T : ℝ), 0 < T → ∀ (A : Coeff) (g : ℕ → Sample T), DenseRange g →
    ∀ z : Strip T,
    ((∃ J, Solves T A J) ↔
      ∃ ρ M, Valid ρ ∧ ∀ n, ∃ J, Fits A g z ρ M n J) ∧
    (∀ U, Solves T A U →
      (∀ V, Solves T A V → ∀ w : Strip T, V 0 (loc w) = U 0 (loc w)) →
      ∀ ρ M, Valid ρ → (∀ n, ∃ J, Fits A g z ρ M n J) →
      (∀ n, IsCompact (values A g z ρ M n) ∧ U 0 (loc z) ∈ values A g z ρ M n) ∧
      Tendsto (fun n => sInf (values A g z ρ M n)) atTop (𝓝 (U 0 (loc z))) ∧
      Tendsto (fun n => sSup (values A g z ρ M n)) atTop (𝓝 (U 0 (loc z)))) := by sorry

end
end OMA.S_mo_307750_c2
