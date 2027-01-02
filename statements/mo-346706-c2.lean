-- corrects: mo-346706
import Mathlib

/-!
MathOverflow 346706. The author explicitly allows the equivalent formulation
on the three-torus (comments of Nov 23, 2019). Use a finite regular CW
decomposition, with its face order, without a convexity or simplicity condition.
Averages are over cells, not over symmetry classes.

We give two tools. The orbit formula works directly on the regular decomposition.
For the Euler constraint we also give the local combinatorial manifold data
explicitly. These are thinness and spherical mod-two cellular homology of
volume boundaries and vertex figures. In particular the global Euler equality
and the double counting formulas are conclusions of the proof, not input data.
-/

namespace OMA.S_mo_346706_c2

noncomputable section
open Finset

abbrev Torus := Fin 3 → AddCircle (1 : ℝ)

variable {P : Type} [PartialOrder P] [Fintype P]

/-- Open strata of a regular cellulation. The closed ball maps embed, and
the boundary consists of the strata strictly below the given cell. -/
structure Tiling (P : Type) [PartialOrder P] [Fintype P] where
  dim : P → ℕ
  stratum : P → Set Torus
  cover : ∀ t : Torus, ∃! x, t ∈ stratum x
  ranks : ∀ x, dim x ≤ 3
  strict : StrictMono dim
  regular : ∀ x, ∃ φ : (Fin (dim x) → ℝ) → Torus,
    ContinuousOn φ (Metric.closedBall 0 1) ∧ Set.InjOn φ (Metric.closedBall 0 1) ∧
    φ '' Metric.ball 0 1 = stratum x ∧
    φ '' Metric.sphere 0 1 = ⋃ y ∈ {z | z < x}, stratum y
  faceOrder : ∀ x y, x ≤ y ↔ stratum x ⊆ closure (stratum y)
  /-- Purity, with each comparable pair lying on a maximal flag. -/
  extend : ∀ x y, x ≤ y → ∃ a : Fin 4 → P, Monotone a ∧
    (∀ i, dim (a i) = i.val) ∧ x ∈ Set.range a ∧ y ∈ Set.range a

def level (T : Tiling P) (i : Fin 4) : Finset P := univ.filter fun x => T.dim x = i.val

open Classical in
def incid (X Y : Finset P) : Finset (P × P) := (X ×ˢ Y).filter fun z => z.1 ≤ z.2

open Classical in
def above (Y : Finset P) (x : P) := Y.filter fun y => x ≤ y
open Classical in
def below (X : Finset P) (y : P) := X.filter fun x => x ≤ y

/-- The two orientations of a cell-uniform incidence average. -/
def upMean (X Y : Finset P) : ℚ := (∑ x ∈ X, ((above Y x).card : ℚ)) / X.card
def downMean (X Y : Finset P) : ℚ := (∑ y ∈ Y, ((below X y).card : ℚ)) / Y.card

abbrev Flag (T : Tiling P) :=
  {a : Fin 4 → P // Monotone a ∧ ∀ i, T.dim (a i) = i.val}

/-- An orbit labelling for a group of flag permutations respecting the
cell projections. This includes the action induced by geometric symmetries. -/
structure Orbits (T : Tiling P) (I : Type) where
  group : Subgroup (Equiv.Perm (Flag T))
  respects : ∀ g ∈ group, ∀ a b : Flag T, ∀ i : Fin 4,
    (g a).val i = (g b).val i ↔ a.val i = b.val i
  label : Flag T → I
  same : ∀ a b, label a = label b ↔ ∃ g ∈ group, g a = b
  rep : I → Flag T
  rightInv : Function.RightInverse rep label

open Classical in
def orbitSize {T : Tiling P} {I : Type} (O : Orbits T I) (k : I) : ℚ :=
  (univ.filter fun a => O.label a = k).card

open Classical in
/-- Reciprocal number of completions of a subflag. Taking i = j
specifies just one cell. -/
def weight {T : Tiling P} (a : Flag T) (i j : Fin 4) : ℚ :=
  1 / ((univ.filter fun b : Flag T =>
    (b.val i, b.val j) = (a.val i, a.val j)).card : ℚ)

def mass {T : Tiling P} {I : Type} [Fintype I] (O : Orbits T I) (i j : Fin 4) : ℚ :=
  ∑ k : I, orbitSize O k * weight (O.rep k) i j

/-- Linear test using only local data at an individual flag and the proposed
four means. No orbit sizes are needed to apply the sign test. -/
def score {T : Tiling P} (d p q r α β γ η : ℚ) (a : Flag T) : ℚ :=
  α * (weight a 0 1 - d * weight a 0 0) +
  β * (weight a 1 2 - p * weight a 2 2) +
  γ * (weight a 1 2 - q * weight a 1 1) +
  η * (weight a 2 3 - r * weight a 3 3)

/-- A nonempty zero-sphere, expressed by unique flag adjacency. -/
def Thin (S : Finset P) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∃! y, y ∈ S ∧ y ≠ x

abbrev K := ZMod 2

open Classical in
/-- Cellular coboundary with coefficients in the two-element field. -/
def delta (X Y : Finset P) : (↥X → K) →ₗ[K] (↥Y → K) :=
  (Matrix.of fun (y : ↥Y) (x : ↥X) => if x.val ≤ y.val then (1 : K) else 0).mulVecLin

/-- Augment the cellular cochains on a two-sphere by constants at the
left and evaluation on the sum of all faces at the right. -/
def SphereChains (X Y Z : Finset P) : Prop :=
  let u := (Matrix.of fun (_ : ↥X) (_ : Unit) => (1 : K)).mulVecLin
  let w := (Matrix.of fun (_ : Unit) (_ : ↥Z) => (1 : K)).mulVecLin
  Function.Injective u ∧ LinearMap.range u = LinearMap.ker (delta X Y) ∧
    LinearMap.range (delta X Y) = LinearMap.ker (delta Y Z) ∧
    LinearMap.range (delta Y Z) = LinearMap.ker w ∧ Function.Surjective w

/-- Local data for the combinatorial closed 3-manifold model.
The four thinness tests correspond to replacing one rank of a flag.
The two cochain tests are on the two-dimensional links, not on the torus. -/
def LocalManifold (V E F C : Finset P) : Prop :=
  (∀ e ∈ E, Thin (below V e)) ∧
  (∀ f ∈ F, Thin (above C f)) ∧
  (∀ v ∈ V, ∀ f ∈ F, v ≤ f → Thin (below (above E v) f)) ∧
  (∀ e ∈ E, ∀ c ∈ C, e ≤ c → Thin (below (above F e) c)) ∧
  (∀ v ∈ V, SphereChains (above E v) (above F v) (above C v)) ∧
  (∀ c ∈ C, SphereChains (below V c) (below E c) (below F c))

/-- Reconstruction for any finite number of flag orbits. Even when orbit sizes
are unknown, a proposed quadruple is impossible if some linear test takes a
strict sign on one representative and never takes the opposite sign.
The final constraint eliminates the orbit data using the local manifold model. -/
theorem main : ∀ (P : Type) [PartialOrder P] [Fintype P] (T : Tiling P)
    (I : Type) [Fintype I] (O : Orbits T I),
    let V := level T 0
    let E := level T 1
    let F := level T 2
    let C := level T 3
    let d := upMean V E
    let p := downMean E F
    let q := upMean E F
    let r := downMean F C
    (d = mass O 0 1 / mass O 0 0 ∧ p = mass O 1 2 / mass O 2 2 ∧
     q = mass O 1 2 / mass O 1 1 ∧ r = mass O 2 3 / mass O 3 3) ∧
    (∀ α β γ η : ℚ, let s := fun k => score d p q r α β γ η (O.rep k)
      (∀ k, s k = 0) ∨ ((∃ k, s k < 0) ∧ (∃ k, 0 < s k))) ∧
    (LocalManifold V E F C →
      (V.card : ℤ) - E.card + F.card - C.card = 0 ∧
      2 * p * r = d * (p * r - q * r + 2 * q)) := by
  sorry

end
end OMA.S_mo_346706_c2
