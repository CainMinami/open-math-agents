-- corrects: mo-379035
import Mathlib

/-!
Rational cohomology of p-adic analytic groups, https://mathoverflow.net/questions/379035
Credit: @pankajarm
We work in the cochain complex of the question: continuous G-equivariant maps G^(k+1) → M with the
alternating sum of the faces as differential. Two cases of Lazard's comparison
H^*(G; ℚ_p) ≅ H^*(T_e G; ℚ_p) are proved directly there, with no derived functors.
(1) Dimension 0: for a finite discrete group G and any representation M over ℚ_p, every cocycle of
degree k+1 is the coboundary of an equivariant cochain, so all positive cohomology vanishes, as it
does for the zero Lie algebra.
(2) Degree 1 for G = ℤ_p^d, every prime p and every d: the 1-cocycles with values in ℚ_p are exactly
the maps (g, h) ↦ L(h - g) for a unique linear form L on the tangent space ℚ_p^d, and coboundaries
of degree 1 are zero; so H^1(G; ℚ_p) is the dual of the (abelian) Lie algebra, its H^1.
This is a partial answer: higher degrees for ℤ_p^d and non-abelian groups of positive dimension
are not treated. New against the previous edition, which has degree one for one group over ℤ_3.
The proofs are the standard averaging and density arguments.
-/

namespace OMA.S_mo_379035_c2

/-- f is G-equivariant for left translation on G^n and the representation ρ on M. -/
def Equivariant {p : ℕ} [Fact p.Prime] {G M : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module ℚ_[p] M] [TopologicalSpace M] (ρ : Representation ℚ_[p] G M) {n : ℕ}
    (f : C(Fin n → G, M)) : Prop :=
  ∀ (s : G) (g : Fin n → G), f (fun i => s * g i) = ρ s (f g)

/-- The differential of homogeneous cochains. -/
def d {G M : Type} [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M] {k : ℕ}
    (f : C(Fin (k + 1) → G, M)) (g : Fin (k + 2) → G) : M :=
  ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • f (fun j => g (i.succAbove j))

/-- The group ℤ_p^n, written multiplicatively. -/
abbrev Zp (p : ℕ) [Fact p.Prime] (n : ℕ) := Multiplicative (Fin n → ℤ_[p])

/-- The difference h - g of two points of ℤ_p^n, in the tangent space ℚ_p^n. -/
noncomputable def diff {p : ℕ} [Fact p.Prime] {n : ℕ} (g h : Zp p n) : Fin n → ℚ_[p] :=
  fun i => ((h.toAdd i : ℤ_[p]) : ℚ_[p]) - ((g.toAdd i : ℤ_[p]) : ℚ_[p])

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ (G M : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      [AddCommGroup M] [Module ℚ_[p] M] [TopologicalSpace M] (ρ : Representation ℚ_[p] G M)
      (k : ℕ) (f : C(Fin (k + 2) → G, M)), Equivariant ρ f → (∀ g, d f g = 0) →
      ∃ b : C(Fin (k + 1) → G, M), Equivariant ρ b ∧ ∀ g, d b g = f g) ∧
    (∀ n : ℕ,
      (∀ f : C(Fin 2 → Zp p n, ℚ_[p]),
        (Equivariant (1 : Representation ℚ_[p] (Zp p n) ℚ_[p]) f ∧ ∀ g, d f g = 0) ↔
        ∃ L : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p], ∀ g, f g = L (diff (g 0) (g 1))) ∧
      (∀ L L' : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p],
        (∀ g h : Zp p n, L (diff g h) = L' (diff g h)) → L = L') ∧
      (∀ b : C(Fin 1 → Zp p n, ℚ_[p]),
        Equivariant (1 : Representation ℚ_[p] (Zp p n) ℚ_[p]) b → ∀ g, d b g = 0)) := by sorry

end OMA.S_mo_379035_c2
