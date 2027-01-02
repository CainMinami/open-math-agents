-- corrects: mo-466818
import Mathlib

/-!
# Kazhdan isolation and first cohomology
MathOverflow 466818, question by user135743, with the locally finite example
suggested by YCor. Groups here carry the discrete topology.

A scalar first-order deformation of the trivial character has the form
1 + t f(g) modulo t², hence f(gh) = f(g) + f(h). Fell neighborhoods instead
test approximate invariance on finite sets, allowing the representation to vary.
The theorem constructs a cohomological obstruction from failure of isolation
and separates it from scalar infinitesimal deformations on a concrete group.
The infinite dihedral group also refutes the proposed equivalence for a
single representation: a reflection moves every unit vector by two while
translations support a nonprincipal cocycle.
-/

namespace OMA.S_mo_466818_c2

/-- Complex unitary representation. The group laws give the inverse isometry. -/
structure Rep (G : Type) [Group G] where
  H : Type
  [ng : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  act : G → H → H
  ident : ∀ x, act 1 x = x
  comp : ∀ g h x, act (g * h) x = act g (act h x)
  add : ∀ g x y, act g (x + y) = act g x + act g y
  scalar : ∀ g (c : ℂ) x, act g (c • x) = c • act g x
  iso : ∀ g x, ‖act g x‖ = ‖x‖

variable {G : Type} [Group G]

instance repNorm (R : Rep G) : NormedAddCommGroup R.H := R.ng
instance repInner (R : Rep G) : InnerProductSpace ℂ R.H := R.ip
instance repComplete (R : Rep G) : CompleteSpace R.H := R.complete

def NoFixed (R : Rep G) : Prop :=
  ∀ x, (∀ g, R.act g x = x) → x = 0

/-- Kazhdan pair criterion for isolation of the trivial representation. -/
def PropertyT (G : Type) [Group G] : Prop :=
  ∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧ ∀ R : Rep G, NoFixed R →
    ∀ x : R.H, ‖x‖ = 1 → ∃ g ∈ K, ε ≤ ‖R.act g x - x‖

/-- Vanishing of ordinary (unreduced) H¹, in cocycle coordinates. -/
def H1Zero (R : Rep G) : Prop :=
  ∀ b : G → R.H, (∀ g h, b (g * h) = R.act g (b h) + b g) →
    ∃ x : R.H, ∀ g, b g = R.act g x - x

/-- For trivial coefficients every coboundary is zero. -/
def TrivialH1Zero (G : Type) [Group G] : Prop :=
  ∀ f : G → ℂ, (∀ g h, f (g * h) = f g + f h) → ∀ g, f g = 0

abbrev ExampleGroup := Multiplicative (ℕ →₀ ZMod 2)

theorem main :
    (∀ (Γ : Type) [Group Γ] [Countable Γ], ¬ PropertyT Γ →
      ∃ R : Rep Γ, NoFixed R ∧ ¬ H1Zero R) ∧
    (TrivialH1Zero ExampleGroup ∧ ¬ PropertyT ExampleGroup ∧
      ∃ R : Rep ExampleGroup, NoFixed R ∧ ¬ H1Zero R) ∧
    (∃ R : Rep (DihedralGroup 0), NoFixed R ∧
      (∃ K : Finset (DihedralGroup 0), ∃ ε : ℝ, 0 < ε ∧
        ∀ x : R.H, ‖x‖ = 1 → ∃ g ∈ K, ε ≤ ‖R.act g x - x‖) ∧
      ¬ H1Zero R) := by
  sorry

end OMA.S_mo_466818_c2
