-- corrects: arxiv-2302.03539
import Mathlib

/-!
Conformal measure rigidity for representations via self-joinings, https://arxiv.org/abs/2302.03539
Credit: @Harry-Jing

WHAT THE SOURCE ASKS. Dongryul M. Kim and Hee Oh (abstract): for a Zariski dense discrete subgroup `Γ` of a connected
simple real algebraic group `G₁` and a discrete faithful representation `ρ : Γ → G₂` with a boundary map `f` defined on
the limit set, `we ask whether the extendability of ρ to G₁ can be detected by the property that f pushes forward some
Γ-conformal measure class [ν_Γ] to a ρ(Γ)-conformal measure class`. They answer yes in two settings: `Γ` of divergence
type in a group of real rank one (their Theorem 1.2), and `ρ` arising from an Anosov representation (their Theorem 1.5).

WHAT THIS EDITION STATES, AND WHICH KIND IT IS: A PARTIAL ANSWER. It is their Theorem 1.2, both directions, for
`G₁ = G₂ = PSL₂(ℝ)`: let `Γ` be any Zariski dense discrete subgroup of `PSL₂(ℝ)` of divergence type, `ρ : Γ → PSL₂(ℝ)`
any discrete faithful Zariski dense representation with a boundary map `f`, and `ν` the `Γ`-conformal measure on the
limit set whose dimension is the critical exponent of `Γ`. Then the class of `f_* ν` is a `ρ(Γ)`-conformal measure class
if and only if `ρ` extends to a Lie group isomorphism `PSL₂(ℝ) → PSL₂(ℝ)`. No other restriction is made: `Γ` need not
be a lattice, nor finitely generated, and the dimension of the conformal measure in the class of `f_* ν` is arbitrary.

WHOSE RESULT. Theorem 1.2 of Kim and Oh, https://arxiv.org/abs/2302.03539. As they recall, when both symmetric spaces are
the real hyperbolic space it is due to Sullivan (equal critical exponents) and to Tukia (in general).

WHAT IS NOT COVERED. Theorem 1.2 for the other pairs of groups (`G₁` any group of rank one; `G₂` of rank one, or of higher
rank with `f` a continuous extension of `ρ`), Theorem 1.5 on Anosov representations, and the question for groups `Γ`
that are neither of divergence type nor Anosov.

WHAT WAS WRONG BEFORE. The earlier statement was the bookkeeping lemma that measures on the graph of an equivariant map
correspond to measures on its first factor (Proposition 4.5); it never mentioned the extendability of `ρ`.

CONVENTIONS. `G` is `PSL₂(ℝ)` with its quotient topology. Its Furstenberg boundary is the projective line
`OnePoint ℝ = ℝ ∪ {∞}` with the Moebius action of Mathlib and its Borel sets. An element of `G` is handled through the
matrices `A` in `SL₂(ℝ)` that represent it: a condition is required for each representative, and `A` and `-A` give the
same condition. The base point is `o = i` in the upper half-plane. The Lie algebra of the diagonal group is identified
with `ℝ` by `diag (t/2, -t/2) ↦ t`, so a linear form is `t ↦ s * t` for a real number `s`, the dimension. For `Γ` of
divergence type the conformal measure of dimension equal to the critical exponent on the limit set is unique (Sullivan);
the statement is made for every such measure, so uniqueness is not used. The boundary map is a function on the whole
projective line of which only the values on the limit set are constrained. A Lie group isomorphism is an isomorphism of
topological groups (the two notions agree, because continuous homomorphisms of Lie groups are smooth).
-/

namespace OMA.S_arxiv_2302_03539_c2

open Matrix MeasureTheory
open scoped MatrixGroups ENNReal

/-- The connected simple real algebraic group `PSL₂(ℝ)`, with the quotient topology of `SL₂(ℝ)`. -/
abbrev G : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

/-- The element of `PSL₂(ℝ)` represented by a matrix of `SL₂(ℝ)`. -/
def toG : SL(2, ℝ) →* G := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

/-- The Furstenberg boundary of `PSL₂(ℝ)`: the real projective line `ℝ ∪ {∞}`, with its usual (circle) topology. -/
abbrev Bd : Type := OnePoint ℝ

/-- The Borel sigma-algebra of the boundary. -/
instance instMeasurableSpaceBd : MeasurableSpace Bd := borel Bd

/-- The sigma-algebra of the boundary is the Borel one. -/
instance instBorelSpaceBd : BorelSpace Bd := ⟨rfl⟩

/-- The Moebius action of a matrix of `SL₂(ℝ)` on the boundary. -/
noncomputable def act (A : SL(2, ℝ)) (ξ : Bd) : Bd := (A : GL (Fin 2) ℝ) • ξ

/-- A vector of `ℝ²` spanning the line `ξ`: `(1, 0)` for `∞` and `(x, 1)` for a real number `x`. -/
def vec (ξ : Bd) : Fin 2 → ℝ := ξ.elim ![1, 0] (fun x : ℝ => ![x, 1])

/-- The square of the Euclidean norm of a vector of `ℝ²`. -/
def normSq (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- The Iwasawa cocycle `H(A, ξ)`: if `ξ` is the class of the rotation `k`, it is the number `t` such that
`A k = k' * diag (exp (t/2), exp (-t/2)) * n` with `k'` a rotation and `n` unipotent upper triangular; comparing the
first columns, `exp (t/2)` is the factor by which `A` stretches the line `ξ`. -/
noncomputable def iwasawa (A : SL(2, ℝ)) (ξ : Bd) : ℝ :=
  Real.log (normSq ((A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ vec ξ) / normSq (vec ξ))

/-- The Busemann function `β_ξ(o, A o)`, which by definition is `H(1, ξ) - H(A⁻¹, ξ)`. -/
noncomputable def busemann (A : SL(2, ℝ)) (ξ : Bd) : ℝ := iwasawa 1 ξ - iwasawa A⁻¹ ξ

/-- `ν` is a `Δ`-conformal measure of dimension `s`, that is, with linear form `t ↦ s * t`: a Borel probability measure
on the boundary such that `d(g_* ν)/dν (ξ) = exp (s * β_ξ(o, g o))` for every `g` in `Δ`. -/
def IsConformalOfDim (Δ : Subgroup G) (s : ℝ) (ν : Measure Bd) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ A : SL(2, ℝ), toG A ∈ Δ →
    ν.map (act A) = ν.withDensity (fun ξ => ENNReal.ofReal (Real.exp (s * busemann A ξ)))

/-- `ν` is a `Δ`-conformal measure, for some linear form `t ↦ s * t`. -/
def IsConformal (Δ : Subgroup G) (ν : Measure Bd) : Prop := ∃ s : ℝ, IsConformalOfDim Δ s ν

/-- The class of `m` is a `Δ`-conformal measure class: `m` is equivalent (mutually absolutely continuous) to some
`Δ`-conformal measure. -/
def IsConformalClass (Δ : Subgroup G) (m : Measure Bd) : Prop :=
  ∃ ν : Measure Bd, IsConformal Δ ν ∧ m ≪ ν ∧ ν ≪ m

/-- The limit set of `Δ`: the boundary points that are accumulation points, in the Riemann sphere `ℂ ∪ {∞}`, of the
orbit of `i` in the upper half-plane (a boundary point never lies in the orbit, so closure and accumulation agree). -/
def limitSet (Δ : Subgroup G) : Set Bd :=
  {ξ | OnePoint.map (fun x : ℝ => (x : ℂ)) ξ ∈
    closure {z : OnePoint ℂ | ∃ A : SL(2, ℝ), toG A ∈ Δ ∧ z = (((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ))}}

/-- `Δ` is Zariski dense in `PSL₂(ℝ)`: every polynomial in the four matrix entries that vanishes on all matrices
representing elements of `Δ` vanishes on all of `SL₂(ℝ)`. -/
def IsZariskiDense (Δ : Subgroup G) : Prop :=
  ∀ p : MvPolynomial (Fin 2 × Fin 2) ℝ,
    (∀ A : SL(2, ℝ), toG A ∈ Δ → MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0) →
      ∀ A : SL(2, ℝ), MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0

/-- The hyperbolic distance `d(o, g o)` with `o = i`; the two matrices representing `g` move `i` to the same point, so
the representative `g.out` used here does not matter. -/
noncomputable def orbitDist (g : G) : ℝ :=
  dist UpperHalfPlane.I ((Quotient.out g : SL(2, ℝ)) • UpperHalfPlane.I)

/-- The critical exponent of `Δ`: the infimum of the `s ≥ 0` for which the Poincare series
`∑ exp (-s * d(o, g o))`, over `g` in `Δ`, converges. -/
noncomputable def criticalExponent (Δ : Subgroup G) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable (fun g : Δ => Real.exp (-s * orbitDist g))}

/-- `Δ` is of divergence type: its Poincare series diverges at the critical exponent. -/
def IsDivergenceType (Δ : Subgroup G) : Prop :=
  ¬ Summable (fun g : Δ => Real.exp (-criticalExponent Δ * orbitDist g))

/-- `f` is a boundary map of `ρ`: on the limit set of `Γ` it is continuous, injective and `ρ`-equivariant. (The limit
set is compact, so `f` is then a topological embedding of the limit set.) -/
def IsBoundaryMap (Γ : Subgroup G) (ρ : Γ →* G) (f : Bd → Bd) : Prop :=
  ContinuousOn f (limitSet Γ) ∧ Set.InjOn f (limitSet Γ) ∧
    ∀ (A B : SL(2, ℝ)) (hA : toG A ∈ Γ), toG B = ρ ⟨toG A, hA⟩ →
      ∀ ξ ∈ limitSet Γ, f (act A ξ) = act B (f ξ)

/-- Theorem 1.2 of Kim and Oh for `G₁ = G₂ = PSL₂(ℝ)`: for a Zariski dense discrete subgroup `Γ` of divergence type, a
discrete faithful Zariski dense representation `ρ` with boundary map `f`, and the `Γ`-conformal measure `ν` on the limit
set of dimension the critical exponent of `Γ`, the class of `f_* ν` is a `ρ(Γ)`-conformal measure class if and only if
`ρ` extends to an isomorphism of Lie groups (equivalently, of topological groups) `PSL₂(ℝ) → PSL₂(ℝ)`. -/
theorem main : ∀ (Γ : Subgroup G), DiscreteTopology Γ → IsZariskiDense Γ → IsDivergenceType Γ →
    ∀ (ρ : Γ →* G), Function.Injective ρ → DiscreteTopology ρ.range → IsZariskiDense ρ.range →
    ∀ (f : Bd → Bd), IsBoundaryMap Γ ρ f →
    ∀ (ν : Measure Bd), IsConformalOfDim Γ (criticalExponent Γ) ν → ν (limitSet Γ)ᶜ = 0 →
      (IsConformalClass ρ.range (ν.map f) ↔ ∃ Φ : G ≃ₜ* G, ∀ γ : Γ, Φ (γ : G) = ρ γ) := by sorry

end OMA.S_arxiv_2302_03539_c2
