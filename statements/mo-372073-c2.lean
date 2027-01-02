-- corrects: mo-372073
import Mathlib

/-!
MathOverflow 372073. Global homogeneous presentations over ℂ.
Y has coordinates ([s*x:s*y:s*z:t],[x:y:z]). The rank-one condition
is parametrized by the unique proportionality factor s for fixed
representatives, including s = 0. The blow-up has coordinates
([t:r*a:r*b],[a:b]), parametrizing t₁*b = t₂*a in the same way.
Changing the two projective representatives scales the base by u and
the plane (resp. space) vector by u*v. Thus r (resp. s) scales by v.
We use the reduced branch divisor, not the discriminant with lengths.
-/
namespace OMA.S_mo_372073_c2

structure Y (n : ℕ) where
  x : ℂ
  y : ℂ
  z : ℂ
  s : ℂ
  t : ℂ
  base : x ≠ 0 ∨ y ≠ 0
  fibre : s ≠ 0 ∨ t ≠ 0
  fermat : z^n = x^n + y^n

structure Blowup where
  a : ℂ
  b : ℂ
  r : ℂ
  t : ℂ
  base : a ≠ 0 ∨ b ≠ 0
  fibre : r ≠ 0 ∨ t ≠ 0

def SameY {n : ℕ} (p q : Y n) : Prop :=
  ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ q.x = u*p.x ∧ q.y = u*p.y ∧
    q.z = u*p.z ∧ q.s = v*p.s ∧ q.t = (u*v)*p.t

def SameB (p q : Blowup) : Prop :=
  ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ q.a = u*p.a ∧ q.b = u*p.b ∧
    q.r = v*p.r ∧ q.t = (u*v)*p.t

def rho {n : ℕ} (p : Y n) : Blowup :=
  ⟨p.x^n, p.y^n, p.s^n, p.t^n,
    p.base.imp (fun h => pow_ne_zero n h) (fun h => pow_ne_zero n h),
    p.fibre.imp (fun h => pow_ne_zero n h) (fun h => pow_ne_zero n h)⟩

/-- The three independent μₙ factors, i.e. (ℤ/n)³ over ℂ. -/
def act {n : ℕ} (g h k : {w : ℂ // w^n = 1}) (p : Y n) : Y n :=
  ⟨g.val*p.x, h.val*p.y, k.val*p.z, p.s, p.t, by
    have unit : ∀ w : {w : ℂ // w^n = 1}, n ≠ 0 → w.val ≠ 0 := by
      intro w hn hw
      simpa [hw, zero_pow hn] using w.property
    have hn : n ≠ 0 := by
      intro e
      simpa [e] using p.fermat
    exact p.base.imp (mul_ne_zero (unit g hn)) (mul_ne_zero (unit h hn)),
    p.fibre, by simp only [mul_pow, g.property, h.property, k.property, one_mul, p.fermat]⟩

noncomputable def dPower (n : ℕ) (x dx : ℂ) : ℂ :=
  deriv (fun ε : ℂ => (x + ε*dx)^n) 0

/-- A tangent vector to the Fermat equation whose image is an infinitesimal
rescaling in the target but which is not a rescaling in the source. -/
def Ramified {n : ℕ} (p : Y n) : Prop :=
  ∃ i j k l m : ℂ,
    dPower n p.z k = dPower n p.x i + dPower n p.y j ∧
    (∃ u v : ℂ, dPower n p.x i = u*(rho p).a ∧ dPower n p.y j = u*(rho p).b ∧
      dPower n p.s l = v*(rho p).r ∧ dPower n p.t m = (u+v)*(rho p).t) ∧
    ¬ ∃ u v : ℂ, i = u*p.x ∧ j = u*p.y ∧ k = u*p.z ∧
      l = v*p.s ∧ m = (u+v)*p.t

def branch (n : ℕ) : Set Blowup :=
  {q | ∃ p : Y n, SameB (rho p) q ∧ Ramified p}

def l₁ : Set Blowup := {q | q.a = 0}
def l₂ : Set Blowup := {q | q.b = 0}
def l₃ : Set Blowup := {q | q.a + q.b = 0}
def l₄ : Set Blowup := {q | q.t = 0}
def E : Set Blowup := {q | q.r = 0}

/-- Coefficient of a prime curve C in the reduced divisor supported on D. -/
noncomputable def coeff (D C : Set Blowup) : ℕ := by
  classical
  exact if C ⊆ D then 1 else 0

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ x y z A B C t : ℂ, z^n = x^n + y^n → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      ((A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ t ≠ 0) ∧
        A*y = B*x ∧ A*z = C*x ∧ B*z = C*y ↔
        (x ≠ 0 ∨ y ≠ 0) ∧ ∃! s : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
          A = s*x ∧ B = s*y ∧ C = s*z)) ∧
    (∀ a b t U V : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      ((t ≠ 0 ∨ U ≠ 0 ∨ V ≠ 0) ∧ U*b = V*a ↔
        ∃! r : ℂ, (r ≠ 0 ∨ t ≠ 0) ∧ U = r*a ∧ V = r*b)) ∧
    (∀ p : Y n, let q := rho p
      (q.t, q.r*q.a, q.r*q.b, q.a, q.b) =
        (p.t^n, (p.s*p.x)^n, (p.s*p.y)^n, p.x^n, p.y^n)) ∧
    (∀ p q : Y n, SameY p q → SameB (rho p) (rho q)) ∧
    Function.Surjective (rho (n := n)) ∧
    (∀ p q : Y n, SameB (rho p) (rho q) ↔
      ∃ g h k, SameY (act g h k p) q) ∧
    branch n = l₁ ∪ l₂ ∪ l₃ ∪ l₄ ∪ E ∧
    (∀ C ∈ [l₁, l₂, l₃, l₄, E], coeff (branch n) C = 1 ∧
      ∃ q ∈ C, ∀ D ∈ [l₁, l₂, l₃, l₄, E], q ∈ D → D = C) := by sorry

end OMA.S_mo_372073_c2
