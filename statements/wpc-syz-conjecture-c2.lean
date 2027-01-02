-- corrects: wpc-syz-conjecture
import Mathlib

/-!
Strominger–Yau–Zaslow (SYZ) conjecture, https://en.wikipedia.org/wiki/SYZ_conjecture
Credit: @Harry-Jing

What the source asks. Every Calabi–Yau manifold `X` (of complex dimension 3) should have a mirror Calabi–Yau manifold
`Y` with continuous surjections `f : X → B` and `g : Y → B` onto one compact topological manifold `B` of half the
dimension, such that over a dense open `B_reg` both maps are fibrations by special Lagrangian tori and the two fibres
over each point of `B_reg` are dual tori; the other fibres are singular special Lagrangians. The source adds: the case
`B_reg = B` is the semi-flat case, and there the conjecture can be shown to hold for example for Abelian varieties.

What this edition states. It is a PARTIAL answer: exactly that case which the source singles out as settled, Abelian
varieties, in every complex dimension `n` (`n = 3` is the dimension of the source). For every polarised Abelian variety
`X = ℂⁿ / Λ` with its flat Calabi–Yau structure there is a flat Calabi–Yau torus `Y`, a compact `n`-manifold `B` and
continuous surjections `X → B`, `Y → B` which are locally trivial fibrations with fibre the torus `Tⁿ`, all of whose
fibres are smooth special Lagrangian submanifolds (of one and the same phase), the fibres over each `b : B` being dual
flat tori.

Whose result. Standard; the source states it without proof. It is the semi-flat (T-duality) picture of Strominger, Yau
and Zaslow, https://arxiv.org/abs/hep-th/9606040, applied to Abelian varieties; for mirror symmetry of Abelian
varieties see Golyshev, Lunts and Orlov, https://arxiv.org/abs/math/9812003, and Kontsevich and Soibelman,
https://arxiv.org/abs/math/0011041.

What the earlier statement got wrong. Its holomorphic volume form was an arbitrary function of `n` tangent vectors
(neither multilinear nor alternating), so its disproof said nothing about Calabi–Yau manifolds. Here the volume form is
a complex multilinear alternating `n`-form of unit length for the Kähler metric, and the Kähler form is a constant (so
closed) positive `(1,1)`-form.

What is NOT covered. The conjecture for other Calabi–Yau manifolds, which stays open; singular fibres (`B_reg ≠ B`);
elliptic K3 surfaces, the other example named by the source; flat Kähler classes that are not proportional to a
polarisation; any relation between the complex and symplectic structures of `X` and `Y` beyond the duality of the
fibres (the statement in the source does not ask for one either).

Conventions. The universal cover of the torus is `ℂⁿ`, and tensors on the torus are given by their lifts to `ℂⁿ`; on a
complex torus every holomorphic `n`-form and every Ricci-flat Kähler form is translation invariant, so constant tensors
give all its Calabi–Yau structures. The Riemannian metric is `g(v, w) = ω(v, i w)`. The norm of `EuclideanSpace ℂ (Fin n)`
is used only for its topology and smooth structure. Two flat tori `L / Γ` and `M / Γ'` are dual when an isometry
`L ≃ M` carries the dual lattice `{u | g(u, v) ∈ ℤ for all v ∈ Γ}` onto `Γ'`; since the metric identifies `L` with its
dual space, this is `M / Γ' = Hom(L, ℝ) / Hom(Γ, ℤ)`, the Jacobian torus of `L / Γ`, which is the duality in the source.
-/

namespace OMA.S_wpc_syz_conjecture_c2

open scoped ContDiff

/-- Complex `n`-space, the universal cover of an `n`-dimensional complex torus. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- Real `n`-space, the model of the base and of the fibres. -/
abbrev En (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A complex torus `ℂⁿ / Λ` with a flat Calabi–Yau structure: a lattice `Λ` of full rank, a constant Kähler form
`omega` (real bilinear, alternating, invariant under multiplication by `i`, positive) and a constant holomorphic volume
form `Omega` (complex multilinear and alternating), normalised to have absolute value `1` on unitary frames. -/
structure CalabiYauTorus (n : ℕ) where
  /-- The lattice `Λ`. -/
  lattice : Submodule ℤ (Cn n)
  /-- `Λ` is discrete. -/
  discrete : DiscreteTopology lattice
  /-- `Λ` spans `ℂⁿ` over `ℝ`. -/
  spans : Submodule.span ℝ (lattice : Set (Cn n)) = ⊤
  /-- The Kähler form. -/
  omega : Cn n →ₗ[ℝ] Cn n →ₗ[ℝ] ℝ
  /-- The Kähler form is alternating. -/
  omega_self : ∀ v, omega v v = 0
  /-- The Kähler form is of type `(1,1)`. -/
  omega_I : ∀ v w, omega (Complex.I • v) (Complex.I • w) = omega v w
  /-- The Kähler form is positive. -/
  omega_pos : ∀ v, v ≠ 0 → 0 < omega v (Complex.I • v)
  /-- The holomorphic volume form. -/
  Omega : (Cn n) [⋀^Fin n]→ₗ[ℂ] ℂ
  /-- The holomorphic volume form has length one: it has absolute value `1` on every unitary frame. -/
  Omega_unit : ∀ e : Fin n → Cn n,
    (∀ j k, omega (e j) (e k) = 0 ∧ omega (e j) (Complex.I • e k) = if j = k then 1 else 0) → ‖Omega e‖ = 1

namespace CalabiYauTorus

variable {n : ℕ}

/-- The underlying space `ℂⁿ / Λ`, with the quotient topology. -/
abbrev Space (X : CalabiYauTorus n) : Type := Cn n ⧸ X.lattice.toAddSubgroup

/-- The covering map `ℂⁿ → ℂⁿ / Λ`. -/
def proj (X : CalabiYauTorus n) (v : Cn n) : X.Space := QuotientAddGroup.mk v

/-- The flat Riemannian metric `g(v, w) = ω(v, i w)` of the Kähler form. -/
noncomputable def metric (X : CalabiYauTorus n) (v w : Cn n) : ℝ := X.omega v (Complex.I • w)

/-- The Kähler form is a positive multiple of a polarisation: a positive multiple of an integral form on the lattice
(the Riemann bilinear relations). So the complex torus is an Abelian variety, and the Kähler class lies on the ray of
an ample class. -/
def IsPolarised (X : CalabiYauTorus n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v ∈ X.lattice, ∀ w ∈ X.lattice, ∃ m : ℤ, X.omega v w = c * m

/-- `S` is a closed embedded special Lagrangian submanifold of `ℂⁿ / Λ`, of real dimension `n` and phase `θ`: near each
of its points `x`, lifted to `ℂⁿ`, it has a smooth embedded parametrisation `φ` by an open subset `U` of `ℝⁿ` whose
differential is injective, pulls the Kähler form back to zero (Lagrangian) and pulls `Im (exp (-iθ) Ω)` back to zero
(special). -/
def IsSpecialLagrangian (X : CalabiYauTorus n) (θ : ℝ) (S : Set X.Space) : Prop :=
  IsClosed S ∧ ∀ x : Cn n, X.proj x ∈ S →
    ∃ (U : Set (En n)) (W : Set (Cn n)) (φ : En n → Cn n),
      IsOpen U ∧ 0 ∈ U ∧ IsOpen W ∧ φ 0 = x ∧ ContDiffOn ℝ ∞ φ U ∧ Topology.IsEmbedding (U.domRestrict φ) ∧
      φ '' U = W ∩ X.proj ⁻¹' S ∧
      ∀ t ∈ U, Function.Injective (fderiv ℝ φ t) ∧
        (∀ u v : En n, X.omega (fderiv ℝ φ t u) (fderiv ℝ φ t v) = 0) ∧
        ∀ u : Fin n → En n,
          (Complex.exp (-(θ * Complex.I)) * X.Omega (fun i => fderiv ℝ φ t (u i))).im = 0

/-- `f` is a fibration of `ℂⁿ / Λ` by special Lagrangian tori: a continuous surjection, locally trivial with fibre the
torus `Tⁿ = (ℝ/ℤ)ⁿ`, all of whose fibres are special Lagrangian submanifolds of one common phase. -/
def IsSpecialLagrangianTorusFibration (X : CalabiYauTorus n) {B : Type} [TopologicalSpace B]
    (f : X.Space → B) : Prop :=
  Continuous f ∧ Function.Surjective f ∧
    (∀ b : B, ∃ e : Bundle.Trivialization (UnitAddTorus (Fin n)) f, b ∈ e.baseSet) ∧
    ∃ θ : ℝ, ∀ b : B, X.IsSpecialLagrangian θ (f ⁻¹' {b})

/-- `S` and `T` are dual flat tori: `S` is a translate of `L / (L ∩ Λ)` for a real subspace `L` spanned by its lattice
vectors, `T` is a translate of `M / (M ∩ Λ')`, and an isometry `ι : L ≃ M` carries the dual lattice of `L ∩ Λ`, that is
`{u ∈ L | g(u, v) ∈ ℤ for all v ∈ L ∩ Λ}`, onto `M ∩ Λ'`. -/
def AreDualTori (X Y : CalabiYauTorus n) (S : Set X.Space) (T : Set Y.Space) : Prop :=
  ∃ (L M : Submodule ℝ (Cn n)) (x y : Cn n) (ι : L ≃ₗ[ℝ] M),
    S = X.proj '' {z | z - x ∈ L} ∧ T = Y.proj '' {z | z - y ∈ M} ∧
    Submodule.span ℝ ((L : Set (Cn n)) ∩ (X.lattice : Set (Cn n))) = L ∧
    (∀ u v : L, Y.metric (ι u) (ι v) = X.metric u v) ∧
    ∀ u : L, (ι u : Cn n) ∈ Y.lattice ↔
      ∀ v : L, (v : Cn n) ∈ X.lattice → ∃ m : ℤ, X.metric u v = m

/-- `X` and `Y` satisfy the conclusion of the SYZ conjecture with `B_reg = B`: there are a compact topological manifold
`B` of dimension `n` and special Lagrangian torus fibrations of `X` and of `Y` over `B` whose fibres over each point
of `B` are dual tori. -/
def IsSYZMirrorPair (X Y : CalabiYauTorus n) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (En n) B) (f : X.Space → B) (g : Y.Space → B),
    CompactSpace B ∧ T2Space B ∧
    X.IsSpecialLagrangianTorusFibration f ∧ Y.IsSpecialLagrangianTorusFibration g ∧
    ∀ b : B, AreDualTori X Y (f ⁻¹' {b}) (g ⁻¹' {b})

end CalabiYauTorus

/-- The SYZ conjecture holds for Abelian varieties, without singular fibres: every polarised Abelian variety with its
flat Calabi–Yau structure has a mirror Calabi–Yau torus such that the two carry special Lagrangian torus fibrations
over one compact `n`-manifold, with dual fibres over every point. -/
theorem main : ∀ (n : ℕ) (X : CalabiYauTorus n), X.IsPolarised →
    ∃ Y : CalabiYauTorus n, CalabiYauTorus.IsSYZMirrorPair X Y := by sorry

end OMA.S_wpc_syz_conjecture_c2
