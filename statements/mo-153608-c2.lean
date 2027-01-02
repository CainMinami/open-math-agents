-- corrects: mo-153608
import Mathlib

/-!
# End E 上的形式伴随
https://mathoverflow.net/questions/153608

在任意局部酉标架内工作。形式伴随可用支撑紧含于标架邻域内的测试形式刻画，
因而无需全局平凡化、紧流形或边界条件。A 是该邻域上所有光滑复微分形式的
代数，乘法是外积。以下列出标量微分形式演算所用的结构与公理。
C 为复共轭，P 为总次数的奇偶算子，S 为复线性 Hodge 星，d 为 ∂。
I 积分最高次分量，仅在紧支撑形式上使用，允许线性延拓到其余形式。
localize 表达截断函数的局部性：若与每个紧支撑光滑函数的乘积均为零，
则形式为零。结合正定性可推出测试配对的非退化性。

a 是 D'' 的 (0,1) 联络矩阵。酉性给出 D' 的矩阵为负共轭转置，
可积性为 (0,2) 曲率消失。End E 的右作用已将一次形式换到左侧，
故分次交换子的次数符号恰好抵消。内积采用第一变量共轭线性的约定。
结论对任意 β 成立，包含原题的酉情形。最后一式在任意截面 u 上
给出所求恒等式，右端只用 E 上的伴随、β、外积和 Hodge 星。
-/

namespace OMA.S_mo_153608_c2

noncomputable section

structure Calculus (A : Type) [Ring A] [Algebra ℂ A] where
  n : ℕ
  forms : ℤ → ℤ → Submodule ℂ A
  test : Submodule ℂ A
  C : A →+* A
  P : A →+* A
  S : A ≃ₗ[ℂ] A
  d : A →ₗ[ℂ] A
  I : A →ₗ[ℂ] ℂ
  bounds : ∀ p q, p < 0 ∨ q < 0 ∨ (n : ℤ) < p ∨ (n : ℤ) < q → forms p q = ⊥
  unit_deg : (1 : A) ∈ forms 0 0
  wedge : ∀ {p q r s x y}, x ∈ forms p q → y ∈ forms r s → x * y ∈ forms (p+r) (q+s)
  conj_deg : ∀ {p q x}, x ∈ forms p q → C x ∈ forms q p
  star_deg : ∀ {p q x}, x ∈ forms p q → S x ∈ forms (n-q) (n-p)
  d_deg : ∀ {p q x}, x ∈ forms p q → d x ∈ forms (p+1) q
  parity : ∀ {p q x}, x ∈ forms p q → P x = (-1 : ℂ) ^ (p+q).toNat • x
  central : ∀ {f}, f ∈ forms 0 0 → ∀ x, f * x = x * f
  odd_mul : ∀ {a}, a ∈ forms 1 0 → ∀ x, a * x = P x * a
  conj_conj : ∀ x, C (C x) = x
  conj_smul : ∀ (z : ℂ) x, C (z • x) = star z • C x
  parity_sq : ∀ x, P (P x) = x
  star_sq : ∀ x, S (S x) = P x
  star_scalar : ∀ {f}, f ∈ forms 0 0 → ∀ x, S (x * f) = S x * f
  d_sq : ∀ x, d (d x) = 0
  deriv : ∀ x y, d (x * y) = d x * y + P x * d y
  conj_test : ∀ {x}, x ∈ test → C x ∈ test
  test_mul : ∀ {x}, x ∈ test → ∀ y, x * y ∈ test
  d_test : ∀ {x}, x ∈ test → d x ∈ test
  stokes : ∀ {x}, x ∈ test → I (d x) = 0
  top_even : ∀ x, I (P x) = I x
  hermitian : ∀ {x}, x ∈ test → ∀ y, I (C x * S y) = star (I (C y * S x))
  positive : ∀ {x}, x ∈ test → x ≠ 0 → 0 < (I (C x * S x)).re
  localize : ∀ y, (∀ f, f ∈ forms 0 0 → f ∈ test → y * f = 0) → y = 0

variable {A : Type} [Ring A] [Algebra ℂ A] (F : Calculus A) {r : ℕ}

abbrev Vec (r : ℕ) (A : Type) := Fin r → A
abbrev Mat (r : ℕ) (A : Type) := Fin r → Fin r → A

def col (b : Mat r A) (j : Fin r) : Vec r A := fun i => b i j
def act (b : Mat r A) (u : Vec r A) : Vec r A := fun i => ∑ j, b i j * u j

def db (x : A) : A := F.C (F.d (F.C x))

def Integrable (a : Mat r A) : Prop :=
  ∀ i j, db F (a i j) + (∑ k, a i k * a k j) = 0

def Dbar (a : Mat r A) (v : Vec r A) : Vec r A :=
  fun i => db F (v i) + ∑ k, a i k * v k

def DbarEnd (a b : Mat r A) : Mat r A :=
  fun i j => Dbar F a (col b j) i - ∑ k, a k j * b i k

def Dprime (a : Mat r A) (v : Vec r A) : Vec r A :=
  fun i => F.d (v i) - ∑ k, F.C (a k i) * v k

def DprimeEnd (a b : Mat r A) : Mat r A :=
  fun i j => Dprime F a (col b j) i + ∑ k, F.C (a j k) * b i k

def innerE (v w : Vec r A) : ℂ := ∑ i, F.I (F.C (v i) * F.S (w i))

def innerEnd (b c : Mat r A) : ℂ := ∑ j, innerE F (col b j) (col c j)

def Formal {V : Type} (test : V → Prop) (ip : V → V → ℂ) (D T : V → V) : Prop :=
  ∀ x, test x → ∀ y, ip (D x) y = ip x (T y)

def starE (v : Vec r A) : Vec r A := fun i => F.S (v i)
def unstarE (v : Vec r A) : Vec r A := fun i => F.S.symm (v i)
def starEnd (b : Mat r A) : Mat r A := fun i j => F.S (b i j)

theorem main :
    ∀ {A : Type} [Ring A] [Algebra ℂ A] (F : Calculus A) {r : ℕ} (a : Mat r A),
    (∀ i j, a i j ∈ F.forms 0 1) → Integrable F a →
    ∃ (T : Vec r A → Vec r A) (B : Mat r A → Mat r A),
      (∀ L, Formal (fun v => ∀ i, v i ∈ F.test) (innerE F) (Dbar F a) L ↔ L = T) ∧
      (∀ L, Formal (fun b => ∀ i j, b i j ∈ F.test) (innerEnd F) (DbarEnd F a) L ↔ L = B) ∧
      (∀ v, T v = -starE F (Dprime F a (starE F v))) ∧
      (∀ b, B b = -starEnd F (DprimeEnd F a (starEnd F b))) ∧
      ∀ (p q : ℕ) (β : Mat r A), (∀ i j, β i j ∈ F.forms p q) →
        (∀ i j, B β i j ∈ F.forms p ((q : ℤ) - 1)) ∧
        ∀ u : Vec r A, (∀ i, u i ∈ F.forms 0 0) → ∀ i,
          act (B β) u i = T (act β u) i -
            ∑ k, F.S (F.S.symm (T (unstarE F u) k) * F.S (β i k)) := by sorry

end

end OMA.S_mo_153608_c2
