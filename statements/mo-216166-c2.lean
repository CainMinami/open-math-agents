-- corrects: mo-216166
import Mathlib

/-!
MathOverflow 216166, https://mathoverflow.net/questions/216166

给出原题所问的旗簇例子 T*ℙⁿ 的全局全纯向量场 Lie 代数的单图描述。

用标准仿射图的粘合表示余切丛。齐次坐标 (Z,P) 满足 Z ≠ 0、P·Z = 0，
按 (Z,P) ∼ (λZ,λ⁻¹P) 取商。在图 i 取 Zᵢ = 1，把 i 交换到首位，
其余坐标为 (q,p)，于是 Pᵢ = -p·q，典范一形式 P·dZ = p·dq。
换图时 P·Z = 0 保证此一形式不变。none 表示首位，some a 表示其余各位。
H0 直接按全纯截面的坐标定义，要求所有图对上的切映射相容。
ContDiff ℂ ∞ 表示各阶复可微，允许任意全纯场，无纤维多项式限制。

模型只输入首图上的一个场。对每张图，把向量场从首图推过去，在缺失的
超平面上用横向穿孔极限恢复。只需检查所得函数的全纯性，无须另验两两粘合。
定理证明此时极限确实存在，恢复运算保持复线性组合与 Lie 括号。对于 n ≥ 1，
还给出将矩映射分量的任意整函数乘以纤维 Euler 场得到的无限维子代数。
-/

namespace OMA.S_mo_216166_c2

open Filter
open scoped ContDiff Topology
noncomputable section

abbrev Ix (n : ℕ) := Option (Fin n)
abbrev Cell (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)
abbrev LocalField (n : ℕ) := Cell n → Cell n
abbrev Family (n : ℕ) := Ix n → LocalField n

variable {n : ℕ}

def perm (i : Ix n) := Equiv.swap none i

def Z (i : Ix n) (x : Cell n) (k : Ix n) : ℂ :=
  Option.elim (perm i k) 1 x.1

def P (i : Ix n) (x : Cell n) (k : Ix n) : ℂ :=
  Option.elim (perm i k) (-(∑ a, x.1 a * x.2 a)) x.2

def trans (i j : Ix n) (x : Cell n) : Cell n :=
  (fun a => Z i x (perm j (some a)) / Z i x j,
   fun a => Z i x j * P i x (perm j (some a)))

def H0 (V : Family n) : Prop :=
  (∀ i, ContDiff ℂ ∞ (V i)) ∧
  ∀ i j x, Z i x j ≠ 0 →
    fderiv ℂ (trans i j) x (V i x) = V j (trans i j x)

def bracket (V W : Family n) : Family n :=
  fun i => VectorField.lieBracket ℂ (V i) (W i)

def push (f : LocalField n) (i : Ix n) (x : Cell n) : Cell n :=
  let y := trans i none x
  fderiv ℂ (trans none i) y (f y)

def shift (x : Cell n) (t : ℂ) : Cell n := (fun a => x.1 a + t, x.2)

def recover (f : LocalField n) (i : Ix n) (x : Cell n) : Cell n :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun t => push f i (shift x t))

def regular (f : LocalField n) : Prop :=
  ContDiff ℂ ∞ f ∧ ∀ i, ContDiff ℂ ∞ (recover f i)

def radial (a : Fin n) (h : ℂ → ℂ) : Family n :=
  fun i x => h (Z i x none * P i x (some a)) • ((0, x.2) : Cell n)

theorem main :
    ∀ n : ℕ,
    (∀ V : Family n, H0 V → regular (V none) ∧ recover (V none) = V) ∧
    (∀ f : LocalField n, regular f →
      H0 (recover f) ∧ recover f none = f ∧
      ∀ i x, Tendsto (fun t => push f i (shift x t)) (𝓝[≠] (0 : ℂ))
        (𝓝 (recover f i x))) ∧
    (∀ (c : ℂ) (V W : Family n), H0 V → H0 W →
      H0 (c • V + W) ∧ recover (c • V none + W none) = c • V + W) ∧
    (∀ V W : Family n, H0 V → H0 W →
      H0 (bracket V W) ∧
      recover (VectorField.lieBracket ℂ (V none) (W none)) = bracket V W) ∧
    (∀ a : Fin n,
      (∀ h : ℂ → ℂ, Differentiable ℂ h → H0 (radial a h)) ∧
      Set.InjOn (radial a) {h | Differentiable ℂ h} ∧
      ∀ h g : ℂ → ℂ, Differentiable ℂ h → Differentiable ℂ g →
        bracket (radial a h) (radial a g) =
          radial a (fun t => t * (h t * deriv g t - g t * deriv h t))) := by sorry

end
end OMA.S_mo_216166_c2
