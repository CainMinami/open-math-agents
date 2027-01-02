-- corrects: arxiv-1902.09642
import Mathlib

/-!
Symmetries for Julia sets of rational maps, https://arxiv.org/abs/1902.09642
(Gustavo Rodrigues Ferreira).
Question: "characterize the pairs of rational maps f, g of the Riemann sphere with J(f) = J(g)".
Partial answer: `main` proves the classical sufficient condition. (1) Every iterate has the same
Julia set: J(f^[m]) = J(f) for m ≥ 1. (2) If f and g have a common iterate, f^[m] = g^[n] with
m, n ≥ 1, then J(f) = J(g). This is a standard fact of complex dynamics, not a result of the paper.
Open / not covered: the converse, i.e. which other pairs share a Julia set (the rational case).
Model: as in the parent, the sphere is `OnePoint ℂ` with its compact uniform structure, and J(f) is
the complement of the set of points with a neighbourhood on which the iterates are equicontinuous.
Parent: stated only the closedness of the symmetry group (Lemma 2.1), not the question.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1902_09642_c2

abbrev Sphere := OnePoint ℂ

def IsRationalMap (R : Sphere → Sphere) : Prop :=
  Continuous R ∧ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ IsCoprime p q ∧
    ∀ z : ℂ, R (z : Sphere) =
      if q.eval z = 0 then OnePoint.infty else ((p.eval z / q.eval z : ℂ) : Sphere)

noncomputable def julia (R : Sphere → Sphere) : Set Sphere :=
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  {z | ∃ U : Set Sphere, IsOpen U ∧ z ∈ U ∧
    EquicontinuousOn (fun n : ℕ => R^[n]) U}ᶜ

theorem main :
    (∀ (f : Sphere → Sphere) (m : ℕ), IsRationalMap f → 0 < m → julia (f^[m]) = julia f) ∧
    (∀ (f g : Sphere → Sphere) (m n : ℕ), IsRationalMap f → IsRationalMap g → 0 < m → 0 < n →
      f^[m] = g^[n] → julia f = julia g) := by sorry

end OMA.S_arxiv_1902_09642_c2
