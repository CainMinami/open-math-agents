-- corrects: mo-449195
import Mathlib

/-!
# Twisted permutations as a restriction of the Heisenberg brace braiding

Roland Bacher, https://mathoverflow.net/questions/449195

We answer the occurrence question by giving a concrete host independent of the
involution. Take a power of the strictly upper triangular 3 by 3 matrix algebra
over F₂, in coordinates (12,23,13). Its circle group is the unitriangular
group via X ↦ 1 + X. The standard left brace solution sends (x,y) to
(u, λᵤ⁻¹ x), where λₓ y = -x + x ∘ y and u = λₓ y.
Here each λ is its own inverse. We include the brace laws and this inverse
property explicitly. One embedding works simultaneously in every tensor
position and every length, including for involutions with fixed points.
-/

namespace OMA.S_mo_449195_c2

abbrev H (I : Type) := I → ZMod 2 × ZMod 2 × ZMod 2

def circle {I : Type} (x y : H I) : H I :=
  fun i => ((x i).1 + (y i).1, (x i).2.1 + (y i).2.1,
    (x i).2.2 + (y i).2.2 + (x i).1 * (y i).2.1)

def lam {I : Type} (x y : H I) : H I := -x + circle x y

def braid {I : Type} (x y : H I) : H I × H I :=
  (lam x y, lam (lam x y) x)

def tau {E : Type} [DecidableEq E] (bar : E → E) (a b : E) : E × E :=
  if a = b then (a,b) else if b = bar a then (b,a) else (bar b,bar a)

def adjacent {A : Type} (r : A → A → A × A) {n : ℕ} (p q : Fin n)
    (x : Fin n → A) (j : Fin n) : A :=
  if j = p then (r (x p) (x q)).1 else if j = q then (r (x p) (x q)).2 else x j

theorem main : ∀ (E : Type) [DecidableEq E] (bar : E → E), Function.Involutive bar →
    (∀ x y z : H E, circle (circle x y) z = circle x (circle y z)) ∧
    (∀ x : H E, circle 0 x = x ∧ circle x 0 = x ∧
      ∃ y, circle x y = 0 ∧ circle y x = 0) ∧
    (∀ x y z : H E, circle x (y + z) + x = circle x y + circle x z) ∧
    (∀ x y : H E, lam x (lam x y) = y) ∧
    ∃ f : E ↪ H E, ∀ (n : ℕ) (p q : Fin n), q.val = p.val + 1 →
      ∀ x : Fin n → E, f ∘ adjacent (tau bar) p q x = adjacent braid p q (f ∘ x) := by
  sorry

end OMA.S_mo_449195_c2
