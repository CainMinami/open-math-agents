-- corrects: mo-389501
import Mathlib

namespace OMA.S_mo_389501_c2

/-! 实数上的标准 Cayley–Dickson 塔与内部生成元判据。
https://mathoverflow.net/questions/389501
模型只打包递归构造所需的运算及简化律，不假设结合性。 -/
structure Model where
  V : Type
  [group : AddCommGroup V]
  [modR : Module ℝ V]
  e : V
  m : V → V → V
  c : V → V
  mz : ∀ x, m x 0 = 0
  zm : ∀ x, m 0 x = 0
  me : ∀ x, m x e = x
  em : ∀ x, m e x = x
  cz : c 0 = 0
  ce : c e = e

instance (B : Model) : AddCommGroup B.V := B.group
instance (B : Model) : Module ℝ B.V := B.modR

def base : Model where
  V := ℝ
  e := 1
  m := (· * ·)
  c := id
  mz := mul_zero
  zm := zero_mul
  me := mul_one
  em := one_mul
  cz := rfl
  ce := rfl

def double (B : Model) : Model where
  V := B.V × B.V
  e := (B.e, 0)
  m x y := (B.m x.1 y.1 - B.m (B.c y.2) x.2, B.m y.2 x.1 + B.m x.2 (B.c y.1))
  c x := (B.c x.1, -x.2)
  mz := by intro x; simp [B.cz, B.mz, B.zm]
  zm := by intro x; simp [B.mz, B.zm]
  me := by intro x; simp [B.cz, B.ce, B.me, B.zm]
  em := by intro x; simp [B.em, B.me, B.mz, B.zm]
  cz := by simp [B.cz]
  ce := by simp [B.ce]

def tower : ℕ → Model
  | 0 => base
  | n + 1 => double (tower n)

variable {A : Type} [NonAssocRing A] [Module ℝ A] [StarAddMonoid A]

def Represents (B : Model) (S : Set A) : Prop :=
  ∃ f : B.V →ₗ[ℝ] A, Function.Injective f ∧ Set.range f = S ∧
    f B.e = 1 ∧ (∀ x y, f (B.m x y) = f x * f y) ∧ ∀ x, f (B.c x) = star (f x)

/-- 在较小的一层上用一个新元素检验混合乘积和共轭，并要求分解唯一。 -/
def Step (T S : Set A) (u : A) : Prop :=
  (∀ z, z ∈ S ↔ ∃ a ∈ T, ∃ b ∈ T, a + b * u = z) ∧
  (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
    a + b * u = c + d * u → a = c ∧ b = d) ∧
  (∀ b ∈ T, star (b * u) = -(b * u)) ∧
  ∀ x ∈ T, ∀ y ∈ T, x * (y * u) = (y * x) * u ∧
    (x * u) * y = (x * star y) * u ∧ (x * u) * (y * u) = -(star y * x)

def CDFlag : ℕ → Set A → Prop
  | 0, S => (1 : A) ≠ 0 ∧ S = Set.range (fun r : ℝ => r • (1 : A)) ∧
      ∀ r : ℝ, star (r • (1 : A)) = r • (1 : A)
  | n + 1, S => ∃ T u, CDFlag n T ∧ Step T S u

theorem main : ∀ (R : Type) [NonAssocRing R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] [StarAddMonoid R] (n : ℕ),
    Represents (tower n) (Set.univ : Set R) ↔ CDFlag n (Set.univ : Set R) := by sorry

end OMA.S_mo_389501_c2
