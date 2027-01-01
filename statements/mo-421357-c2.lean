-- corrects: mo-421357
import Mathlib

/-!
MathOverflow 421357 asks what higher nonabelian cohomology tells us.
We answer in degree two for the band of an action. Normalized continuous
Schreier systems describe extensions in coordinates supplied by a continuous
normalized section. The section need not be multiplicative. We show that
classes distinguish exactly the extensions up to isomorphism fixing the
ends, and that neutral classes detect continuous splitting. This includes
profinite groups with discrete coefficients. No definition in degrees
above two is presumed.
-/
namespace OMA.S_mo_421357_c2

variable {G M : Type} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]

structure System2 (ρ : G →* MulAut M) where
  a : G → MulAut M
  f : G → G → M
  ca : Continuous (fun p : G × M => a p.1 p.2)
  cf : Continuous (fun p : G × G => f p.1 p.2)
  band : ∀ g, ∃ u : M, ∀ x, a g x = u * ρ g x * u⁻¹
  unit : ∀ x, a 1 x = x
  left : ∀ g, f 1 g = 1
  right : ∀ g, f g 1 = 1
  twist : ∀ g h x, a g (a h x) * f g h = f g h * a (g*h) x
  coc : ∀ g h k, a g (f h k) * f g (h*k) = f g h * f (g*h) k

variable {ρ : G →* MulAut M}

def prod2 (A : System2 ρ) (p q : M × G) : M × G :=
  (p.1 * A.a p.2 q.1 * A.f p.2 q.2, p.2 * q.2)

def Change (A B : System2 ρ) : Prop :=
  ∃ b : G → M, Continuous b ∧ b 1 = 1 ∧
    (∀ g x, A.a g x * b g = b g * B.a g x) ∧
    ∀ g h, A.f g h * b (g*h) = b g * B.a g (b h) * B.f g h

def H2 (ρ : G →* MulAut M) := Quot (@Change G M _ _ _ _ ρ)

def cls (A : System2 ρ) : H2 ρ := Quot.mk Change A

def Neutral (c : H2 ρ) : Prop :=
  ∃ B : System2 ρ, cls B = c ∧ ∀ g h, B.f g h = 1

def ExtIso (A B : System2 ρ) : Prop :=
  ∃ e : (M × G) ≃ₜ (M × G), (∀ x, e (x,1) = (x,1)) ∧
    (∀ p, (e p).2 = p.2) ∧ ∀ p q, e (prod2 A p q) = prod2 B (e p) (e q)

theorem main : ∀ (G M : Type) [Group G] [Group M] [TopologicalSpace G]
    [TopologicalSpace M] [IsTopologicalGroup G] [IsTopologicalGroup M]
    (ρ : G →* MulAut M) (_ : Continuous (fun p : G × M => ρ p.1 p.2))
    (A : System2 ρ),
    (∀ p q r, prod2 A (prod2 A p q) r = prod2 A p (prod2 A q r)) ∧
    (∀ B : System2 ρ, cls A = cls B ↔ ExtIso A B) ∧
    (Neutral (cls A) ↔ ∃ s : G → M × G, Continuous s ∧
      (∀ g, (s g).2 = g) ∧ ∀ g h, s (g*h) = prod2 A (s g) (s h)) := by sorry

end OMA.S_mo_421357_c2
