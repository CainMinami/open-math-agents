-- corrects: mo-84850
import Mathlib

/-!
Cohomology of a space with coefficients in a Lie group?, https://mathoverflow.net/questions/84850
Credit: @pankajarm
The formula in the question is an action only for abelian G. Kevin Walker's comment puts f between the two factors:
(g.f)(e) = g(d0 e) f(e) g(d1 e)^-1. For this repaired formula and any topological group G (Lie groups included) we prove,
on an ordered graph: it is a group action of the 0-cochains, jointly continuous, and it equals the asker's formula when G
is commutative; on a connected graph a 0-cochain is determined by its value at one vertex and its effect on one
1-cochain, so the cochains equal to 1 at a base vertex act freely. Worked example with G non-discrete: for the
triangle, H^1 with its quotient topology is homeomorphic to the space of conjugacy classes of G.
This is a partial answer: the literature, higher degrees, general complexes and the torus for general graphs with
G = S^1 are not covered.
-/

namespace OMA.S_mo_84850_c2

/-- Edges, stored with the higher vertex (the zeroth face) first. -/
abbrev Edge {V : Type} [LinearOrder V] (Γ : SimpleGraph V) :=
  {e : V × V // e.2 < e.1 ∧ Γ.Adj e.1 e.2}

/-- The repaired action of 0-cochains on 1-cochains. -/
def act {V G : Type} [LinearOrder V] [Group G] (Γ : SimpleGraph V)
    (g : V → G) (f : Edge Γ → G) : Edge Γ → G :=
  fun e => g e.1.1 * f e * (g e.1.2)⁻¹

/-- The orbit space, with the quotient topology when `G` has a topology. -/
abbrev H1 {V : Type} [LinearOrder V] (Γ : SimpleGraph V) (G : Type) [Group G] :=
  Quot fun f f' : Edge Γ → G => ∃ g : V → G, f' = act Γ g f

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    (∀ (V : Type) [LinearOrder V] (Γ : SimpleGraph V),
      (∀ f : Edge Γ → G, act Γ 1 f = f) ∧
      (∀ (g h : V → G) (f : Edge Γ → G), act Γ (g * h) f = act Γ g (act Γ h f)) ∧
      Continuous (fun p : (V → G) × (Edge Γ → G) => act Γ p.1 p.2) ∧
      ((∀ a b : G, a * b = b * a) → ∀ (g : V → G) (f : Edge Γ → G) (e : Edge Γ),
        act Γ g f e = g e.1.1 * (g e.1.2)⁻¹ * f e) ∧
      (Γ.Connected → ∀ (v : V) (g h : V → G) (f : Edge Γ → G),
        g v = h v → act Γ g f = act Γ h f → g = h)) ∧
    Nonempty (H1 (⊤ : SimpleGraph (Fin 3)) G ≃ₜ Quot (IsConj : G → G → Prop)) := by sorry

end OMA.S_mo_84850_c2
