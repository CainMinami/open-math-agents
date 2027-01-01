-- corrects: mo-450292
import Mathlib

/-!
# MO 450292　光滑加法群概形的形变复形

取原题所问的光滑例子 G = 𝔾ₐ。采用 Illusie, Complexe cotangent II, VII
的群概形神经与伴随余 Lie 复形描述。直接计算各次上链和微分，
并用前三个微分判定自同构、提升及障碍。
神经第 n 层是仿射 n 空间，坐标环为自由多项式代数，故余切复形可取
零次的自由微分模。群乘法的面映射给出 d(X+Y) = dX+dY。
单位截面上的余 Lie 复形为 R·dX[0]，伴随作用平凡。对系数理想 I=(s)
取 Hom 后，正次数 bar 复形的第 n 项是 I[X₁,…,Xₙ]，形变次数为 n-1。

任意平坦仿射提升中，取模幂零参数后的坐标的任一原像仍是坐标。
用点函子给出坐标描述。对所有交换 R-代数自然，故这里的运算都是概形态射。
考虑仿射直线上的群律，允许单位及逆元随之变化，不要求群律交换。
F 是低一阶群律的任意多项式代表，先不要求它在 R 上结合。t 幂零，
s ∈ (t) 且 ts = 0，包括 R=k[ε]/(ε^(m+1)), t=ε, s=ε^m 的每一步 m≥1。
提升的同构在模 s 后为恒等。更换代表使结合子改变一个余边界。
最后在特征二给出有非零三次障碍的具体一阶形变。
-/

namespace OMA.S_mo_450292_c2

open Polynomial
open scoped KaehlerDifferential

structure Test (R : Type) [CommRing R] where
  carrier : Type
  [ring : CommRing carrier]
  base : R →+* carrier


variable {R : Type} [CommRing R]

instance (A : Test R) : CommRing A.carrier := A.ring
instance : CoeSort (Test R) Type := ⟨Test.carrier⟩

abbrev Unary (R : Type) [CommRing R] := (A : Test R) → A → A
abbrev Binary (R : Type) [CommRing R] := (A : Test R) → A → A → A
abbrev Ternary (R : Type) [CommRing R] := (A : Test R) → A → A → A → A

/-- 平坦仿射提升的坐标引理。两个条件分别表明 x 给出的坐标映射
在模 t 后满射和单射，结论是整个多项式代数同构。 -/
def FlatCoordinates (R : Type) [CommRing R] : Prop :=
  ∀ (t : R), IsNilpotent t →
  ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Flat R B] (x : B),
    (∀ b : B, ∃ (p : R[X]) (y : B), b = aeval x p + t • y) →
    (∀ p : R[X], (∃ b : B, aeval x p = t • b) → ∃ q : R[X], p = t • q) →
    Function.Bijective (aeval x : R[X] →ₐ[R] B)

/-- 任意层的余切复形及群乘法面上的微分。 -/
def NerveForms (R : Type) [CommRing R] : Prop :=
  ∀ n : ℕ, ∃ e : Ω[MvPolynomial (Fin n) R⁄R] ≃ₗ[MvPolynomial (Fin n) R]
      (Fin n →₀ MvPolynomial (Fin n) R),
    (∀ i, e (KaehlerDifferential.D R _ (MvPolynomial.X i)) = Finsupp.single i 1) ∧
    (∀ i j, e (KaehlerDifferential.D R _ (MvPolynomial.X i + MvPolynomial.X j)) =
      Finsupp.single i 1 + Finsupp.single j 1)

/-- 在零截面取值的微分模对偶，以 I 为系数。 -/
def CoLie (s : R) : Prop :=
  ∀ (A : Test R) (a : A), A.base s ∣ a ↔
    ∃! l : Ω[R[X]⁄R] →+ A,
      (∀ p : R[X], ∀ w, l (p • w) = A.base (p.eval 0) * l w) ∧
      (∀ w, A.base s ∣ l w) ∧ l (KaehlerDifferential.D R R[X] X) = a

def PolynomialCoefficients (s : R) : Prop :=
  ∀ (n : ℕ) (c : (A : Test R) → (Fin n → A) → A),
    ((∀ (A B : Test R) (f : A →+* B), f.comp A.base = B.base →
       ∀ x, f (c A x) = c B (f ∘ x)) ∧ (∀ A x, A.base s ∣ c A x)) ↔
    ∃ p : MvPolynomial (Fin n) R,
      ∀ A x, c A x = A.base s * MvPolynomial.eval₂ A.base x p

def C1 (s : R) (u : Unary R) : Prop :=
  (∀ (A B : Test R) (f : A →+* B), f.comp A.base = B.base →
    ∀ x, f (u A x) = u B (f x)) ∧ ∀ A x, A.base s ∣ u A x

def Natural (F : Binary R) : Prop :=
  ∀ (A B : Test R) (f : A →+* B), f.comp A.base = B.base →
    ∀ x y, f (F A x y) = F B (f x) (f y)

def C2 (s : R) (c : Binary R) : Prop :=
  Natural c ∧ ∀ A x y, A.base s ∣ c A x y

def C3 (s : R) (b : Ternary R) : Prop :=
  (∀ (A B : Test R) (f : A →+* B), f.comp A.base = B.base →
    ∀ x y z, f (b A x y z) = b B (f x) (f y) (f z)) ∧
  ∀ A x y z, A.base s ∣ b A x y z

def d1 (u : Unary R) : Binary R := fun A x y => u A (x+y) - u A x - u A y

def d2 (c : Binary R) : Ternary R := fun A x y z =>
  c A x y + c A (x+y) z - c A y z - c A x (y+z)

def d3 (b : Ternary R) (A : Test R) (x y z w : A) : A :=
  b A y z w - b A (x+y) z w + b A x (y+z) w - b A x y (z+w) + b A x y z

def BarComplex (s : R) : Prop :=
  (∀ u, C1 s u → C2 s (d1 u) ∧ d2 (d1 u) = 0) ∧
  (∀ c, C2 s c → C3 s (d2 c) ∧ d3 (d2 c) = 0)

abbrev Family (R : Type) [CommRing R] (n : ℕ) :=
  (A : Test R) → (Fin n → A) → A

def Regular (s : R) {n : ℕ} (c : Family R n) : Prop :=
  (∀ (A B : Test R) (f : A →+* B), f.comp A.base = B.base →
    ∀ x, f (c A x) = c B (f ∘ x)) ∧ ∀ A x, A.base s ∣ c A x

/-- 在神经各层，将单位截面的余切模对偶化，再取自然截面。
    用 R[X] 上的半线性表达式写出沿零截面的拉回。 -/
def DualSections (s : R) {n : ℕ} (c : Family R n) : Prop :=
  ∃! l : (A : Test R) → (Fin n → A) → Ω[R[X]⁄R] →+ A,
    (∀ A x (p : R[X]) w, l A x (p • w) = A.base (p.eval 0) * l A x w) ∧
    (∀ A x w, A.base s ∣ l A x w) ∧
    (∀ (A B : Test R) (f : A →+* B), f.comp A.base = B.base →
      ∀ x w, f (l A x w) = l B (f ∘ x) w) ∧
    ∀ A x, l A x (KaehlerDifferential.D R R[X] X) = c A x

/-- 非齐次 bar 微分。最后一个 contractNth 丢弃末项。 -/
def bar {n : ℕ} (c : Family R n) : Family R (n+1) := fun A x =>
  c A (fun i => x i.succ) + ∑ j : Fin (n+1),
    (-1 : ℤ)^((j : ℕ)+1) • c A (Fin.contractNth j (· + ·) x)

def CotangentModel (s : R) : Prop :=
  (∀ n : ℕ, ∀ c : Family R n, (Regular s c ↔ DualSections s c) ∧
    (Regular s c → Regular s (bar c)) ∧ bar (bar c) = 0) ∧
  (∀ (u : Unary R) (A : Test R) (x y : A),
    bar (n := 1) (fun B v => u B (v 0)) A ![x,y] = -d1 u A x y) ∧
  (∀ (c : Binary R) (A : Test R) (x y z : A),
    bar (n := 2) (fun B v => c B (v 0) (v 1)) A ![x,y,z] = -d2 c A x y z) ∧
  (∀ (b : Ternary R) (A : Test R) (x y z w : A),
    bar (n := 3) (fun B v => b B (v 0) (v 1) (v 2)) A ![x,y,z,w] = d3 b A x y z w)

def ga (R : Type) [CommRing R] : Binary R := fun _ x y => x + y

def defect (F : Binary R) : Ternary R := fun A x y z =>
  F A (F A x y) z - F A x (F A y z)

def GroupLaw (F : Binary R) : Prop :=
  Natural F ∧ ∀ A,
    (∀ x y z, F A (F A x y) z = F A x (F A y z)) ∧
    ∃ e : A, (∀ x, F A e x = x ∧ F A x e = x) ∧
      ∀ x, ∃ y, F A x y = e ∧ F A y x = e

def Lifts (s : R) (F G : Binary R) : Prop := C2 s (G - F) ∧ GroupLaw G

def Intertwines (G H : Binary R) (u : Unary R) : Prop :=
  ∀ A, Function.Bijective (fun x => x + u A x) ∧
    ∀ x y, G A x y + u A (G A x y) = H A (x + u A x) (y + u A y)

/-- H³ 中的障碍，非空时以 H² 为主齐性空间，同构由 1-上链描述。
取 G=H 时给出 H¹。符号选取使坐标变换为 id+u。 -/
def Classification (t s : R) : Prop :=
  ∀ F : Binary R, C2 t (F - ga R) → C3 s (defect F) →
    d3 (defect F) = 0 ∧
    (∀ c, C2 s c → defect (F + c) = defect F + d2 c) ∧
    ((∃ G, Lifts s F G) ↔ ∃ c, C2 s c ∧ defect F = d2 c) ∧
    (∀ G, Lifts s F G → ∀ H, Lifts s F H ↔ C2 s (H - G) ∧ d2 (H - G) = 0) ∧
    (∀ G H, Lifts s F G → Lifts s F H → ∀ u, C1 s u →
       (Intertwines G H u ↔ H - G = d1 u))

def exampleLaw (t : R) : Binary R := fun A x y => x + y + A.base t * x^2 * y

/-- 特征二中 x²y 给出模 t² 的群律，且不存在任何模 t³ 的群律提升。 -/
def Obstructed (t : R) : Prop :=
  C2 t (exampleLaw t - ga R) ∧ C3 (t^2) (defect (exampleLaw t)) ∧
  d3 (defect (exampleLaw t)) = 0 ∧
  (¬ ∃ c, C2 (t^2) c ∧ defect (exampleLaw t) = d2 c) ∧
  (¬ ∃ G, Lifts (t^2) (exampleLaw t) G)

theorem main :
    (∀ (R : Type) [CommRing R], FlatCoordinates R ∧ NerveForms R ∧
      ∀ s : R, CoLie s ∧ PolynomialCoefficients s ∧ CotangentModel s ∧ BarComplex s ∧
        ∀ t : R, IsNilpotent t → t ∣ s → t * s = 0 → Classification t s) ∧
    (∀ (R : Type) [CommRing R] (t : R), (2 : R) = 0 → t^2 = 0 → t ≠ 0 →
      Lifts t (ga R) (exampleLaw t) ∧
      ¬ ∃ u, C1 t u ∧ Intertwines (ga R) (exampleLaw t) u) ∧
    (∀ (R : Type) [CommRing R] (t : R), (2 : R) = 0 → t^3 = 0 → t^2 ≠ 0 →
      Obstructed t) ∧
    (∃ (R : Type) (_ : CommRing R) (t : R), (2 : R) = 0 ∧ t^3 = 0 ∧ t^2 ≠ 0) := by sorry

end OMA.S_mo_450292_c2
