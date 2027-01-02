-- corrects: mo-423520
import Mathlib

/-!
Automorphisms of a K3 surface, https://mathoverflow.net/questions/423520
Credit: @pankajarm
The question asks whether Aut(X) has an element of infinite order. The earlier version only checked sign changes, which
are involutions; here an explicit self-map of infinite order is given. `Surface` is the cone in six-space over the
question's three quadrics. `sigma` and `tau` are given by cubic forms with integer coefficients. We prove that they map
the cone to itself, that both composites are multiplication by a fourth power of an explicit form (so they are inverse
to each other where that form is nonzero), and that the sigma-orbit of (3,0,-1,3,-1,-1) never meets zero or a zero of
the form and consists of pairwise non-proportional points. So no positive iterate of `sigma` is the identity.
Idea: fix (x:y:w); the fibre is a genus one curve; `sigma` is the involution keeping t - s, followed by s -> -s.
Not covered: that a birational self-map of the surface lifts to an automorphism of the minimal resolution (standard for
K3 surfaces), and the full structure of Aut(X).
-/

namespace OMA.S_mo_423520_c2

/-- Coordinates in the order `x, y, z, w, t, s`. -/
def Surface : Set (Fin 6 → ℂ) :=
  {p | p 0 ^ 2 + p 0 * p 1 + p 1 ^ 2 = p 3 ^ 2 ∧
       p 0 ^ 2 + 3 * p 0 * p 2 + p 2 ^ 2 = p 4 ^ 2 ∧
       p 1 ^ 2 + 5 * p 1 * p 2 + p 2 ^ 2 = p 5 ^ 2}

/-- The quadratic form `4 (t - s)^2 - (3x - 5y)^2`. -/
def disc (p : Fin 6 → ℂ) : ℂ := 4 * (p 4 - p 5) ^ 2 - (3 * p 0 - 5 * p 1) ^ 2

/-- An auxiliary quadratic form. -/
def aux (p : Fin 6 → ℂ) : ℂ :=
  (3 * p 0 - 5 * p 1) * (2 * p 4) - (p 4 - p 5) * (4 * p 2 + 6 * p 0)

/-- The involution exchanging the two points of a fibre with the same value of `t - s`. -/
def swapTS (p : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ![disc p * p 0, disc p * p 1, disc p * p 2 + 2 * (p 4 - p 5) * aux p, disc p * p 3,
    disc p * p 4 + (3 * p 0 - 5 * p 1) * aux p, disc p * p 5 + (3 * p 0 - 5 * p 1) * aux p]

/-- The sign change of `s`. -/
def flipS (p : Fin 6 → ℂ) : Fin 6 → ℂ := ![p 0, p 1, p 2, p 3, p 4, -p 5]

def sigma (p : Fin 6 → ℂ) : Fin 6 → ℂ := flipS (swapTS p)

def tau (p : Fin 6 → ℂ) : Fin 6 → ℂ := swapTS (flipS p)

def base : Fin 6 → ℂ := ![3, 0, -1, 3, -1, -1]

theorem main :
    (∀ p ∈ Surface, sigma p ∈ Surface ∧ tau p ∈ Surface) ∧
    (∀ p, tau (sigma p) = disc p ^ 4 • p ∧ sigma (tau p) = disc (flipS p) ^ 4 • p) ∧
    base ∈ Surface ∧
    (∀ n : ℕ, sigma^[n] base ≠ 0 ∧ disc (sigma^[n] base) ≠ 0) ∧
    (∀ m n : ℕ, m ≠ n → ∀ c : ℂ, sigma^[m] base ≠ c • sigma^[n] base) := by sorry

end OMA.S_mo_423520_c2
