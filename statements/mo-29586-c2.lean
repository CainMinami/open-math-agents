-- corrects: mo-29586
import Mathlib

/-!
MathOverflow 29586. A U(1) connection, magnetic cuts and heat diffusion.

We use the weighted magnetic Laplacian with degree mass. A phase-labelled
indicator tests a cut: its energy counts the outgoing boundary once and
adds the internal mismatch of the phases, counting unoriented edges once.
The same cost is the initial rate of loss of the real part of the
degree-weighted overlap of the evolving heat with its initial labels.
Minimizing the mismatch over labels gives a quadratic frustration cost.

For the continuous counterpart use a disjoint union of unit Riemannian
intervals with coupled boundary conditions (a metric graph, generally
not smooth at junctions). In parallel frames the connection is trivial
inside each interval; its transport appears in the endpoint values.
The nonresonant normalized eigenmodes lift to heat solutions with
weighted Kirchhoff flux. The two orientations describe the same section.
-/

namespace OMA.S_mo_29586_c2

noncomputable section
open scoped ComplexConjugate

structure Network (V : Type) where
  w : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  symm : ∀ i j, w i j = w j i
  phase : V → V → ℂ
  unit : ∀ i j, ‖phase i j‖ = 1
  rev : ∀ i j, phase j i = conj (phase i j)

variable {V : Type} [Fintype V]

def mass (G : Network V) (i : V) : ℝ := ∑ j, G.w i j

def lap (G : Network V) (f : V → ℂ) (i : V) : ℂ :=
  ∑ j, (G.w i j : ℂ) * (f i - G.phase i j * f j)

def label (S : Finset V) (p : V → ℂ) : V → ℂ := (↑S : Set V).indicator p

def boundary [DecidableEq V] (G : Network V) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, G.w i j

def mismatch (G : Network V) (S : Finset V) (p : V → ℂ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, G.w i j * ‖p i - G.phase i j * p j‖ ^ 2

def GraphHeat (G : Network V) (u : ℝ → V → ℂ) : Prop :=
  ∀ t i, DifferentiableAt ℝ (fun s => u s i) t ∧
    (mass G i : ℂ) * deriv (fun s => u s i) t = -lap G (u t) i

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Network V),
    (∀ f g : V → ℂ, ∑ i, conj (f i) * lap G g i = ∑ i, conj (lap G f i) * g i) ∧
    (∀ (S : Finset V) (p : V → ℂ), (∀ i, ‖p i‖ = 1) →
      (∑ i, conj (label S p i) * lap G (label S p) i).re =
        boundary G S + mismatch G S p / 2 ∧
      ∀ u : ℝ → V → ℂ, GraphHeat G u → u 0 = label S p →
        HasDerivAt (fun t => (∑ i, conj (label S p i) * ((mass G i : ℂ) * u t i)).re)
          (-(boundary G S + mismatch G S p / 2)) 0) ∧
    (∀ (k : ℝ) (f : V → ℂ), Real.sin k ≠ 0 → f ≠ 0 →
      (∀ i, lap G f i = ((1 - Real.cos k) * mass G i : ℝ) * (f i : ℂ)) →
      ∃ (u : ℝ → V → ℂ) (h : ℝ → V → V → ℝ → ℂ),
        u 0 = f ∧
        GraphHeat G u ∧
        (∀ t i j, h t i j 0 = (Real.exp (-k^2 * t) : ℂ) * f i ∧
          h t i j 1 = (Real.exp (-k^2 * t) : ℂ) * G.phase i j * f j) ∧
        (∀ t i j x, h t i j x = G.phase i j * h t j i (1 - x)) ∧
        (∀ t i, ∑ j, (G.w i j : ℂ) * deriv (h t i j) 0 = 0) ∧
        (∀ t i j x, DifferentiableAt ℝ (fun s => h s i j x) t ∧
          ContDiff ℝ 2 (h t i j) ∧
          deriv (fun s => h s i j x) t = deriv (deriv (h t i j)) x)) := by
  sorry

end
end OMA.S_mo_29586_c2
