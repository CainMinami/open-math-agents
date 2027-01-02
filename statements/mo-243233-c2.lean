-- corrects: mo-243233
import Mathlib

namespace OMA.S_mo_243233_c2

/-!
[MathOverflow 243233](https://mathoverflow.net/questions/243233)

给出任意有限维的一组充分条件，并分别处理原题三个含零阶项的例子。
边值均逐点满足，唯一性指在闭域上相等。

二阶方程采用二次多项式接触测试。测试函数加常数不影响局部极值。
写 A(a) = σ(a) σ(a)ᵀ，其中 σ(a,i) 为第 i 列。对 L(y) + H(y,y)，
二阶迹项的一半为 ∑ᵢ H(σᵢ,σᵢ)。在上接触处要求下确界非负，
在下接触处用任意正误差表达下确界非正。这与 C² 测试等价，
因为 Taylor 多项式加减 ε 倍的距离平方可从两侧控制 C² 测试函数，
而控制集紧且系数连续，迹项的扰动随 ε 一致趋于零。

在紧椭球 Q(x,x) ≤ R 上给定仿射边值 c + l(x) 和正常数源项 f。
要求有一个无漂移控制，其 Q 加权迹为 T > 0。对每个控制，
l 在漂移上的取值非负，且沿漂移的 Q(x,x) 方向导数加加权迹不超过 T。
特别地，所有漂移为零时，只需最大加权迹为正，扩散矩阵允许退化。
此时解为 c + l(x) + (f/T)(R - Q(x,x))。

一阶例子采用可微测试函数。由 -inf_{|b|≤1} b p = |p| 写出后两个算子。
比较原理适用于任意 H(p) + u，证明只比较相同斜率下的 H 值。
-/

open Set

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Lin (n : ℕ) := Space n →L[ℝ] ℝ
abbrev Bil (n : ℕ) := Space n →L[ℝ] Lin n
abbrev Control := Icc (-1 : ℝ) 1

variable {n m : ℕ}

noncomputable def quad (L : Lin n) (H : Bil n) (x : Space n) :=
  L x + H x x

noncomputable def genOp (b : Control → Space n) (σ : Control → Fin m → Space n)
    (L : Lin n) (H : Bil n) (x : Space n) (a : Control) :=
  L (b a) + H x (b a) + H (b a) x + ∑ i, H (σ a i) (σ a i)

def Dirichlet (Q : Bil n) (R : ℝ) (b : Control → Space n)
    (σ : Control → Fin m → Space n) (f g u : Space n → ℝ) : Prop :=
  ContinuousOn u {x | Q x x ≤ R} ∧ (∀ x, Q x x = R → u x = g x) ∧
  ∀ x, Q x x < R → ∀ (L : Lin n) (H : Bil n),
    (IsLocalMax (fun y => u y - quad L H y) x →
      ∀ a, 0 ≤ genOp b σ L H x a + f x) ∧
    (IsLocalMin (fun y => u y - quad L H y) x →
      ∀ ε : ℝ, 0 < ε → ∃ a, genOp b σ L H x a + f x < ε)

def Sub (H u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc (-1) 1) ∧ ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ (φ : ℝ → ℝ) (p : ℝ),
    HasDerivAt φ p x → IsLocalMax (fun y => u y - φ y) x → H p + u x ≤ 0

def Super (H u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc (-1) 1) ∧ ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ (φ : ℝ → ℝ) (p : ℝ),
    HasDerivAt φ p x → IsLocalMin (fun y => u y - φ y) x → 0 ≤ H p + u x

def Strong (H u : ℝ → ℝ) : Prop :=
  Sub H u ∧ Super H u ∧ u (-1) = 0 ∧ u 1 = 0

noncomputable def profile (x : ℝ) : ℝ := 1 - Real.exp (|x| - 1)

theorem main :
    (∀ (d r : ℕ) (Q : Bil d) (R c f T : ℝ) (l : Lin d)
      (b : Control → Space d) (σ : Control → Fin r → Space d),
      0 < R → IsCompact {x | Q x x ≤ R} → 0 < f → 0 < T →
      Continuous b → Continuous σ →
      (∃ a, b a = 0 ∧ (∑ i, Q (σ a i) (σ a i)) = T) →
      (∀ a, 0 ≤ l (b a)) →
      (∀ x, Q x x < R → ∀ a,
        Q x (b a) + Q (b a) x + (∑ i, Q (σ a i) (σ a i)) ≤ T) →
      ∃ u, Dirichlet Q R b σ (fun _ => f) (fun x => c + l x) u ∧
        ∀ v, Dirichlet Q R b σ (fun _ => f) (fun x => c + l x) v →
          EqOn v u {x | Q x x ≤ R}) ∧
    (∀ H u v, Sub H u → Super H v → u (-1) ≤ v (-1) → u 1 ≤ v 1 →
      ∀ x ∈ Icc (-1 : ℝ) 1, u x ≤ v x) ∧
    (¬ ∃ u, Strong (fun p => -p - 1) u) ∧
    (Strong (fun p => |p| - 1) profile ∧
      ∀ u, Strong (fun p => |p| - 1) u → EqOn u profile (Icc (-1) 1)) ∧
    (¬ ∃ u, Strong (fun p => |p| + 1) u) := by sorry

end OMA.S_mo_243233_c2
