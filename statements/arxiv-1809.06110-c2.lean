-- corrects: arxiv-1809.06110
import Mathlib

/-!
Compactness of molecular reaction paths in quantum mechanics, https://arxiv.org/abs/1809.06110
Credit: @Harry-Jing

The source (I. Anapolitanos and M. Lewin) conjectures (Conjecture 1.2) that for a neutral molecule
the mountain pass problem between two local minima of the N-electron ground state energy, as a
function of the positions of the nuclei, always has a min-maxing sequence of paths along which the
nuclei stay in a bounded region. It proves cases of this conjecture for a molecule made of two rigid
sub-molecules which can be rotated and translated with respect to each other.

This edition is a PARTIAL answer. It states the first case of Theorem 1.4 (Some first cases) of the
source, a result of M. Lewin (A mountain pass for reacting molecules, Ann. Henri Poincare 5 (2004),
Theorem 4) whose proof the source sketches: for two rigid molecules, if the mountain pass level `c`
is different from the dissociation energy `e_∞`, the minimum over `N₁ + N₂ = N` of the sums of the
ground state energies of the two separated molecules, then there is a min-maxing sequence of paths
along which the distance between the two molecules stays bounded.

NOT covered: the level `c = e_∞` (the other case of Theorem 1.4, where `e_∞` is attained by a
non-neutral distribution of the electrons, and the theorems of the source on multipoles and van der
Waals forces); the existence of a critical point at the level `c`; and the conjecture for a molecule
whose nuclei all move independently, which the source leaves open.

The earlier statement was an auxiliary fact on 3 x 3 matrices (Lemma 4.6), with no molecule, no
energy and no path in it.

Conventions. Units are those of the source (electron mass 1/2, charge 1). The ground state energy is
the bottom of the spectrum of the N-body Schroedinger operator, written as the infimum of its
quadratic form over normalized antisymmetric smooth compactly supported wave functions with spin (a
core of the operator). It takes values in the extended reals because, as in the source, it is `+∞`
when two nuclei coincide. The maximum along a path is written as a supremum. The number `N` of
electrons is arbitrary; the neutral case of the source is `N = ∑ z₁ + ∑ z₂`. Lengths `L > 0` and
rotations `U, V` in `SO(3)` are the variables, and the direction `e₁` is the first basis vector.
The hypotheses on the two local minima and on the barrier are those of the source; the source uses
them to make the problem meaningful, and the conclusion in this case does not depend on them.
-/

namespace OMA.S_arxiv_1809_06110_c2

open scoped BigOperators ContDiff Topology

/-- The physical space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Functions of the positions and the spins (two values each) of electrons labelled by `ι`. -/
abbrev Wave (ι : Type) := (ι → Space) → (ι → Bool) → ℂ

/-- The Coulomb energy of electrons (charge `-1`) at `x` and nuclei of charges `z` at `y`:
electron-nucleus attraction, electron-electron repulsion and nucleus-nucleus repulsion. The factor
`1/2` compensates for counting each pair twice. -/
noncomputable def coulomb {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (y : κ → Space) (z : κ → ℕ) (x : ι → Space) : ℝ :=
  -(∑ i, ∑ m, (z m : ℝ) / ‖x i - y m‖)
    + (1 / 2) * ∑ i, ∑ j, (if i = j then 0 else 1 / ‖x i - x j‖)
    + (1 / 2) * ∑ m, ∑ l, (if m = l then 0 else (z m : ℝ) * (z l : ℝ) / ‖y m - y l‖)

/-- The kinetic energy density `∑ |∂ψ/∂x_{i,k}|²`, over all electrons `i` and coordinates `k`. -/
noncomputable def kinetic {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : Wave ι) (x : ι → Space) (s : ι → Bool) : ℝ :=
  ∑ i, ∑ k : Fin 3,
    ‖fderiv ℝ (fun x' => ψ x' s) x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2

/-- The quadratic form `⟨ψ, H ψ⟩` of the Schroedinger operator `H = ∑ -Δ_{x_i} + coulomb`. -/
noncomputable def energy {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (y : κ → Space) (z : κ → ℕ) (ψ : Wave ι) : ℝ :=
  ∑ s, ∫ x, (kinetic ψ x s + coulomb y z x * ‖ψ x s‖ ^ 2)

/-- Normalized fermionic test functions: smooth, compactly supported, antisymmetric under the
simultaneous permutations of positions and spins, and of norm one in `L²`. -/
structure IsState {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : Wave ι) : Prop where
  /-- smoothness in the positions -/
  smooth : ∀ s, ContDiff ℝ ∞ (fun x => ψ x s)
  /-- compact support in the positions -/
  compact : ∀ s, HasCompactSupport (fun x => ψ x s)
  /-- the Pauli principle -/
  antisymm : ∀ (π : Equiv.Perm ι) x s,
    ψ (x ∘ π) (s ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ x s
  /-- normalization -/
  normalized : ∑ s, ∫ x, ‖ψ x s‖ ^ 2 = 1

open Classical in
/-- The ground state energy `E_N(Y, Z)` of `N` electrons and nuclei at `y` with charges `z`,
equal to `+∞` when two nuclei coincide. -/
noncomputable def groundEnergy {κ : Type} [Fintype κ] [DecidableEq κ]
    (N : ℕ) (y : κ → Space) (z : κ → ℕ) : EReal :=
  if Function.Injective y then
    ⨅ ψ : {ψ : Wave (Fin N) // IsState ψ}, ((energy y z ψ.1 : ℝ) : EReal)
  else ⊤

/-- The rotation group `SO(3)`. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The action of a rotation on a point of space. -/
noncomputable def rot (U : SO3) (v : Space) : Space :=
  WithLp.toLp 2 (U.1.mulVec v.ofLp)

/-- The relative placements `τ = (L, U, V)` of the two rigid molecules, with `L > 0`. -/
abbrev Placement := Set.Ioi (0 : ℝ) × SO3 × SO3

/-- The positions `(U Y₁, V Y₂ + L e₁)` of all the nuclei. -/
noncomputable def nuclei {M₁ M₂ : ℕ} (y₁ : Fin M₁ → Space) (y₂ : Fin M₂ → Space)
    (τ : Placement) : Fin M₁ ⊕ Fin M₂ → Space :=
  Sum.elim (fun m => rot τ.2.1 (y₁ m))
    (fun m => rot τ.2.2 (y₂ m) + EuclideanSpace.single 0 (τ.1 : ℝ))

/-- The energy `ℰ(τ)` of the placement `τ`. -/
noncomputable def placementEnergy {M₁ M₂ : ℕ} (N : ℕ) (y₁ : Fin M₁ → Space) (z₁ : Fin M₁ → ℕ)
    (y₂ : Fin M₂ → Space) (z₂ : Fin M₂ → ℕ) (τ : Placement) : EReal :=
  groundEnergy N (nuclei y₁ y₂ τ) (Sum.elim z₁ z₂)

/-- The mountain pass level: the infimum over the continuous paths from `τ₀` to `τ₁` of the
largest energy along the path. -/
noncomputable def passLevel {M₁ M₂ : ℕ} (N : ℕ) (y₁ : Fin M₁ → Space) (z₁ : Fin M₁ → ℕ)
    (y₂ : Fin M₂ → Space) (z₂ : Fin M₂ → ℕ) (τ₀ τ₁ : Placement) : EReal :=
  ⨅ γ : Path τ₀ τ₁, ⨆ t, placementEnergy N y₁ z₁ y₂ z₂ (γ t)

/-- The dissociation energy `e_∞`: the minimum, over the ways `N = N₁ + N₂` of distributing the
electrons, of the sum of the ground state energies of the two separate molecules. -/
noncomputable def dissociationEnergy {M₁ M₂ : ℕ} (N : ℕ) (y₁ : Fin M₁ → Space) (z₁ : Fin M₁ → ℕ)
    (y₂ : Fin M₂ → Space) (z₂ : Fin M₂ → ℕ) : EReal :=
  ⨅ p : {p : ℕ × ℕ // p.1 + p.2 = N}, groundEnergy p.1.1 y₁ z₁ + groundEnergy p.1.2 y₂ z₂

/-- Two rigid molecules with (distinct) nuclei `y₁`, `y₂`, and two local minima `τ₀`, `τ₁` of the
energy separated by a barrier. If the mountain pass level differs from the dissociation energy,
then some min-maxing sequence of paths keeps the distance of the two molecules bounded. -/
theorem main : ∀ {M₁ M₂ : ℕ} (N : ℕ) (y₁ : Fin M₁ → Space) (z₁ : Fin M₁ → ℕ)
    (y₂ : Fin M₂ → Space) (z₂ : Fin M₂ → ℕ)
    (_ : Function.Injective y₁) (_ : Function.Injective y₂) (τ₀ τ₁ : Placement)
    (_ : IsLocalMin (placementEnergy N y₁ z₁ y₂ z₂) τ₀)
    (_ : IsLocalMin (placementEnergy N y₁ z₁ y₂ z₂) τ₁)
    (_ : max (placementEnergy N y₁ z₁ y₂ z₂ τ₀) (placementEnergy N y₁ z₁ y₂ z₂ τ₁)
      < passLevel N y₁ z₁ y₂ z₂ τ₀ τ₁)
    (_ : passLevel N y₁ z₁ y₂ z₂ τ₀ τ₁ ≠ dissociationEnergy N y₁ z₁ y₂ z₂),
    ∃ (γ : ℕ → Path τ₀ τ₁) (C : ℝ),
      Filter.Tendsto (fun n => ⨆ t, placementEnergy N y₁ z₁ y₂ z₂ (γ n t)) Filter.atTop
        (𝓝 (passLevel N y₁ z₁ y₂ z₂ τ₀ τ₁)) ∧
      ∀ n t, ((γ n t).1 : ℝ) ≤ C := by sorry

end OMA.S_arxiv_1809_06110_c2
