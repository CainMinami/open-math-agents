-- corrects: arxiv-2003.13632
import Mathlib

/-!
SLE scaling limits for a Laplacian random growth model, https://arxiv.org/abs/2003.13632
Credit: @Harry-Jing

What the source asks. Higgs proves that the ALE(0, eta) growth model with eta < -2 and slit particles
converges to SLE_4, and conjectures (Section 5, Alternative particle shapes) that for a kappa-stable family
of particles from an explicit class of convex shapes touching the disc only at 1 the limit is SLE_kappa, and
that the values obtained in this way are those with kappa at least 4. Here a family indexed by the
capacity c is kappa-stable when (base angle)^2 / c tends to kappa as c decreases to 0; this kappa is the
parameter of the conjectured limit, the variance per unit capacity of a walk with steps of size base angle.

What this edition states: a PARTIAL ANSWER, namely the lower end of the range of kappa in the conjecture. It is
the last Proposition of Section 5 of the paper (given there with a proof idea only): for kappa < 4 there is no
kappa-stable family in the class. Together with the fact, used in the same place of the paper, that the slit particles
(1, 1 + d(c)] of the main theorem form a 4-stable family, it says that kappa = 4 is the smallest value that
any admissible particle shape can give, and that the slits attain it. The result is due to F. Higgs,
https://arxiv.org/abs/2003.13632, Section 5.

NOT covered: the convergence of the random clusters or of their driving functions to SLE_kappa, which is the
conjecture itself and stays open, and the existence of kappa-stable families for the values kappa > 4.

What the earlier statement got wrong: it gave only the small-capacity asymptotics of the base angle and of the
length of the slit, and said nothing about other particle shapes or about the possible values of kappa.

Conventions. The exterior disc is taken in the complex plane, the point at infinity being replaced by the
normalisation f(z) = exp(c) z + O(1). The conformal map of a particle is the one given by the Riemann mapping
theorem, continuously extended to the unit circle (the extension exists because the boundary of the image is
locally connected). The map and the base angle enter through their defining properties; classically both exist
and are unique for every particle of the class, so asking for them in the definition of a stable family is no
restriction. This general existence is not proved here; for the slits it is part of the theorem. As in Definition 2 of the paper the base angle beta is the number in (0, pi) for which the
part of the circle that is sent to the particle (with its contact point 1) is the arc of the angles between
-beta and beta, and the two ends of the arc are sent to 1. The limit kappa lies in [0, infinity].
-/

namespace OMA.S_arxiv_2003_13632_c2

open Filter Topology
open scoped ENNReal ComplexConjugate

/-- The exterior of the closed unit disc in the complex plane. -/
def exterior : Set ℂ := {z | 1 < ‖z‖}

/-- The class of admissible particles of Section 5 of the paper: subsets `P` of the exterior disc such that
(i) the union of `P` and the closed unit disc is closed and bounded, (ii) `P` is symmetric under complex
conjugation, (iii) the closure of `P` meets the closed unit disc exactly in the point `1`, (iv) `P` is convex. -/
structure IsParticle (P : Set ℂ) : Prop where
  subset_exterior : P ⊆ exterior
  isCompact_union : IsCompact (P ∪ Metric.closedBall 0 1)
  conj_mem : ∀ z ∈ P, conj z ∈ P
  closure_inter : closure P ∩ Metric.closedBall 0 1 = {1}
  convex : Convex ℝ P

/-- `f` is the conformal map which attaches the particle `P` of logarithmic capacity `c` to the disc: a
holomorphic bijection from the exterior disc onto the exterior disc minus `P`, with `f z = exp c * z + O(1)` near
infinity, extended continuously to the unit circle. -/
structure IsAttachingMap (P : Set ℂ) (c : ℝ) (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f exterior
  bijOn : Set.BijOn f exterior (exterior \ P)
  continuousOn : ContinuousOn f {z | 1 ≤ ‖z‖}
  isBigO : (fun z : ℂ => f z - (Real.exp c : ℂ) * z) =O[Bornology.cobounded ℂ] (fun _ => (1 : ℝ))

/-- `β` is the base angle of the particle `P` with attaching map `f`: `0 < β < π`, both `exp (i β)` and
`exp (- i β)` are sent to the contact point `1`, and the part of the unit circle which `f` sends to the particle
(together with its contact point) is the arc of the angles between `-β` and `β`. -/
structure IsBaseAngle (P : Set ℂ) (f : ℂ → ℂ) (β : ℝ) : Prop where
  pos : 0 < β
  lt_pi : β < Real.pi
  map_pos : f (Complex.exp ((β : ℂ) * Complex.I)) = 1
  map_neg : f (Complex.exp (((-β : ℝ) : ℂ) * Complex.I)) = 1
  preimage : ∀ θ : ℝ, -Real.pi ≤ θ → θ ≤ Real.pi →
    (f (Complex.exp ((θ : ℂ) * Complex.I)) ∈ closure P ↔ |θ| ≤ β)

/-- A family of particles `P c`, indexed by their capacities `c > 0`, is `κ`-stable, for `κ` in `[0, ∞]`, if
`β (P c) ^ 2 / c` tends to `κ` as `c` decreases to `0`. -/
def IsStable (P : ℝ → Set ℂ) (κ : ℝ≥0∞) : Prop :=
  ∃ (f : ℝ → ℂ → ℂ) (β : ℝ → ℝ),
    (∀ c : ℝ, 0 < c → IsParticle (P c) ∧ IsAttachingMap (P c) c (f c) ∧ IsBaseAngle (P c) (f c) (β c)) ∧
    Tendsto (fun c : ℝ => ENNReal.ofReal (β c ^ 2 / c)) (𝓝[>] 0) (𝓝 κ)

/-- The slit particle `(1, 1 + d]` on the real axis. -/
def slit (d : ℝ) : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Set.Ioc 1 (1 + d)

/-- The length `d` of the slit of capacity `c`: the positive solution of `4 * exp c = (d + 2) ^ 2 / (d + 1)`. -/
noncomputable def slitLength (c : ℝ) : ℝ :=
  2 * (Real.exp c - 1) + 2 * Real.sqrt (Real.exp c * (Real.exp c - 1))

/-- The slit particles are a `4`-stable family of admissible particles, and no family of admissible particles is
`κ`-stable with `κ < 4`. -/
theorem main :
    IsStable (fun c => slit (slitLength c)) 4 ∧
      ∀ (P : ℝ → Set ℂ) (κ : ℝ≥0∞), κ < 4 → ¬ IsStable P κ := by sorry

end OMA.S_arxiv_2003_13632_c2
