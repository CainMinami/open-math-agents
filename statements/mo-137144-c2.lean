-- corrects: mo-137144
import Mathlib

namespace OMA.S_mo_137144_c2

open MvPolynomial
open scoped TensorProduct
noncomputable section

/-!
MathOverflow 137144. 采用 Serre 的完整 mod 2 上同调表示作为坐标
（见 Hatcher, Algebraic Topology, Chapter 5, §5.1, Serre’s theorem 及 Pontryagin Ring Structure）。
X 0 = x，X 1 = y 为两个基本类。对 n ≥ 1，
X (n+1) = yₙ = Sq^(2^(n-1)) ... Sq² Sq¹ y，次数为 2^n + 1。
由 Künneth 公式及域上的对偶性，同调为此多项式环的分次对偶。
每个次数仅涉及有限个变量，所以按次数有界恰好给出直和。

扭曲映射拉回 y 时多出 x ⊗ x。由自然性、可加性及 Cartan 公式，
在 yₙ 上多出 x^(2^n) ⊗ x + x ⊗ x^(2^n)，因为作用于 x^(2^k)
的正 Steenrod 平方仅顶次非零。下面从这个完整余乘法计算环。
Serre 的计算和上述拓扑坐标识别是模型的依据，不在此重新证明。
-/

abbrev F := ZMod 2
abbrev P := MvPolynomial ℕ F
abbrev D := P →ₗ[F] F
abbrev T := P ⊗[F] P
abbrev Cop := P →ₐ[F] T

def wt : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ n + 1

/-- 齐次同调类只在对应的上同调次数上取值。 -/
def inDegree (a : ℕ) (f : D) : Prop :=
  ∀ n : ℕ, n ≠ a → ∀ p : P, IsWeightedHomogeneous wt p n → f p = 0

def finiteDegree (f : D) : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, b < n → ∀ p : P, IsWeightedHomogeneous wt p n → f p = 0

def prim (p : P) : T := p ⊗ₜ[F] 1 + 1 ⊗ₜ[F] p

def twistedX : ℕ → T
  | 0 => prim (X 0)
  | 1 => prim (X 1) + X 0 ⊗ₜ[F] X 0
  | n + 2 => prim (X (n+2)) +
      ((X 0 ^ (2^(n+1))) ⊗ₜ[F] X 0 + X 0 ⊗ₜ[F] (X 0 ^ (2^(n+1))))

def twisted : Cop := aeval twistedX
def ordinary : Cop := aeval (fun i => prim (X i))

/-- 分解后的模型仅在 x,y 两个变量之间有扭曲，所有高阶变量均为本原元。 -/
def splitX (i : ℕ) : T :=
  if i = 1 then prim (X 1) + X 0 ⊗ₜ[F] X 0 else prim (X i)

def splitCop : Cop := aeval splitX

def changeX : ℕ → P
  | 0 => X 0
  | 1 => X 1
  | n + 2 => X (n+2) + X 0 ^ (2^(n+1) + 1)

def changeVars : P →ₐ[F] P := aeval changeX
def coord (f : D) : D := f.comp changeVars.toLinearMap

def pairing (f g : D) : T →ₗ[F] F :=
  (LinearMap.mul' F F).comp (TensorProduct.map f g)

def conv (δ : Cop) (f g : D) : D := (pairing f g).comp δ.toLinearMap
def unitD : D := (aeval (fun _ : ℕ => (0 : F)) : P →ₐ[F] F).toLinearMap

/-- 每个因子可分到左侧、右侧，或将 y 拆成两侧各一个 x。其余拆分贡献零。 -/
def side (i : ℕ) (j : Fin 3) : P × P :=
  if j = 0 then (X i, 1) else if j = 1 then (1, X i)
  else if i = 1 then (X 0, X 0) else (0, 0)

/-- 完整的扭曲 Pontryagin 环。在换元后的单项式基上，对所有因子分配求和
即可计算任意乘积。另给出平方的代入公式及与通常乘法的非同构性。 -/
theorem main :
    finiteDegree unitD ∧ finiteDegree 0 ∧
    (∀ f g, finiteDegree f → finiteDegree g → finiteDegree (f + g)) ∧
    (∀ f g, finiteDegree f → finiteDegree g → finiteDegree (conv twisted f g)) ∧
    (∀ a b f g, inDegree a f → inDegree b g → inDegree (a+b) (conv twisted f g)) ∧
    (∀ f g, conv twisted f g = conv twisted g f) ∧
    (∀ f g h, conv twisted (conv twisted f g) h = conv twisted f (conv twisted g h)) ∧
    (∀ f, conv twisted unitD f = f) ∧
    (∀ f g h, conv twisted (f + g) h = conv twisted f h + conv twisted g h) ∧
    (∀ f, coord (coord f) = f) ∧ (∀ f, finiteDegree f → finiteDegree (coord f)) ∧
    (∀ a f, inDegree a f → inDegree a (coord f)) ∧
    (∀ f g, coord (f + g) = coord f + coord g) ∧ coord unitD = unitD ∧
    (∀ f g, coord (conv twisted f g) = conv splitCop (coord f) (coord g)) ∧
    (∀ (f g : D) (m : ℕ) (v : Fin m → ℕ),
      coord (conv twisted f g) (∏ i, X (v i)) =
        ∑ a : Fin m → Fin 3, coord f (∏ i, (side (v i) (a i)).1) *
          coord g (∏ i, (side (v i) (a i)).2)) ∧
    (∀ f g : D, (∀ (m : ℕ) (v : Fin m → ℕ),
      coord f (∏ i, X (v i)) = coord g (∏ i, X (v i))) → f = g) ∧
    (∀ (f : D) (p : P), conv twisted f f p =
      f (aeval (fun i : ℕ => if i = 1 then (X 0 : P) else 0) p)) ∧
    (¬ ∃ ψ : D → D,
      (∀ f g, finiteDegree f → finiteDegree g →
        ψ (conv twisted f g) = conv ordinary (ψ f) (ψ g)) ∧
      (∀ f g, finiteDegree f → finiteDegree g → ψ f = ψ g → f = g)) := by sorry

end
end OMA.S_mo_137144_c2
