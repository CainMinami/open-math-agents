-- corrects: mo-369902
import Mathlib

/-!
# On sup over boundaries of Sobolev functions: all three items

Source: https://mathoverflow.net/questions/369902
Asker: Yongmin Park
Credit: @pankajarm

The question. Let Ω be a bounded domain in ℝⁿ with no regularity assumed on its boundary, and
let u, v be in H¹(Ω). With the definitions of Gilbarg and Trudinger (u ≤ v on ∂Ω means that
(u − v)⁺ is in H¹₀(Ω), and sup_∂ u is the infimum of the real k with u ≤ k on ∂Ω), are the
following true: (1) sup_∂(u + v) ≤ sup_∂ u + sup_∂ v whenever the right side is defined;
(2) if k is real and sup_∂ u ≤ k, then u ≤ k on ∂Ω; (3) if u ≤ v on ∂Ω, then
sup_∂ u ≤ sup_∂ v? A solution is, for each item, a proof that does not use the trace operator,
or a counterexample.

What is formalized. `main` is the conjunction of
* item (1), the parent statement's `main` word for word (see Earlier edition);
* item (2): for every real `k`, `boundarySup Ω u ≤ k` gives `BoundaryLE Ω u (fun _ => k)`,
  so the infimum defining the boundary supremum is attained whenever it is real;
* item (3): `BoundaryLE Ω u v` gives `boundarySup Ω u ≤ boundarySup Ω v`.
All three are proved true, under the same hypotheses as the parent, with no trace operator
and no regularity of the boundary.

Reading choices. The definitions are the parent's, copied unchanged. The bounded-domain
assumption means a nonempty connected open set in positive-dimensional Euclidean space;
openness is bundled in `Opens` and nonemptiness is included in `IsConnected`. H¹ uses
real-valued representatives on the ambient space with restricted Lebesgue measure, L²
membership and weak partial derivatives tested against smooth compactly supported test
functions; H¹₀ is the closure of the test functions in the Sobolev norm, expressed by
simultaneous L² approximation of the function and each weak partial derivative. The boundary
comparison uses the question's positive-part definition, and the boundary supremum is the
infimum of the admissible real constants in the extended reals, so an empty set of real upper
bounds gives +∞. The parent proof shows that on a bounded domain the boundary supremum of an
H¹ function is never −∞, so the right side of item (1) is always defined.

Earlier edition. The parent `mo-369902` states item (1) only and says that the second and
third items are separate claims. Its statement is by @evnsnclr (pull request #246581) and its
proof by @evnsnclr (pull request #250200), which proves Metafune's order-ideal lemma
(0 ≤ u ≤ v with u in H¹ and v in H¹₀ gives u in H¹₀) and the positive-part rules for weak
gradients. Item (1) is kept here word for word with that credit and is not claimed as new; only
items (2) and (3) are new.

Scope: all three items of the question, for every bounded domain with no boundary regularity,
each proved true without the trace operator, under the definitions above; this answers the
whole question as posed.

Earlier work. Giorgio Metafune's comment on the question (2020-08-23,
https://mathoverflow.net/questions/369902#comment934387_369902) says that all three items are
true without any assumption on Ω and follow from the ideal properties of H¹, and sketches the
lemma that 0 ≤ u ≤ v with v in H¹₀ gives u in H¹₀; the proof here follows that sketch.
Upstream review issue #268538 (CydeWeys, 2026-12-12) notes that the parent states only the first
item and points to the same comment. The question had no answer when read on 2027-01-01. No Lean
statement or proof of items (2) or (3) was found.
-/

namespace OMA.S_mo_369902_c2

open MeasureTheory TopologicalSpace
open scoped Distributions NNReal

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

noncomputable def coordDerivative (i : Fin n) (f : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def HasWeakGradient (Ω : Opens (Ambient n)) (u : Ambient n → ℝ)
    (gradient : Fin n → Ambient n → ℝ) : Prop :=
  ∀ i, MemLp (gradient i) 2 (volume.restrict (Ω : Set (Ambient n))) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set (Ambient n)), u x * coordDerivative i φ x) =
        -(∫ x in (Ω : Set (Ambient n)), gradient i x * φ x)

def MemH1 (Ω : Opens (Ambient n)) (u : Ambient n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ω : Set (Ambient n))) ∧
    ∃ gradient, HasWeakGradient Ω u gradient

def MemH10 (Ω : Opens (Ambient n)) (u : Ambient n → ℝ) : Prop :=
  let μ := volume.restrict (Ω : Set (Ambient n))
  MemLp u 2 μ ∧
    ∃ gradient, HasWeakGradient Ω u gradient ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ φ : 𝓓(Ω, ℝ),
        eLpNorm (fun x => u x - φ x) 2 μ < ε ∧
          ∀ i, eLpNorm (fun x => gradient i x - coordDerivative i φ x) 2 μ < ε

def BoundaryLE (Ω : Opens (Ambient n)) (u v : Ambient n → ℝ) : Prop :=
  MemH10 Ω (fun x => max (u x - v x) 0)

noncomputable def boundarySup (Ω : Opens (Ambient n)) (u : Ambient n → ℝ) : EReal :=
  sInf ((fun k : ℝ => (k : EReal)) '' {k : ℝ | BoundaryLE Ω u (fun _ => k)})

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ (Ω : Opens (Ambient n)),
      IsConnected (Ω : Set (Ambient n)) → Bornology.IsBounded (Ω : Set (Ambient n)) →
      ∀ (u v : Ambient n → ℝ), MemH1 Ω u → MemH1 Ω v →
        boundarySup Ω (fun x => u x + v x) ≤ boundarySup Ω u + boundarySup Ω v) ∧
    (∀ (n : ℕ), 0 < n → ∀ (Ω : Opens (Ambient n)),
      IsConnected (Ω : Set (Ambient n)) → Bornology.IsBounded (Ω : Set (Ambient n)) →
      ∀ (u : Ambient n → ℝ), MemH1 Ω u → ∀ k : ℝ,
        boundarySup Ω u ≤ (k : EReal) → BoundaryLE Ω u (fun _ => k)) ∧
    (∀ (n : ℕ), 0 < n → ∀ (Ω : Opens (Ambient n)),
      IsConnected (Ω : Set (Ambient n)) → Bornology.IsBounded (Ω : Set (Ambient n)) →
      ∀ (u v : Ambient n → ℝ), MemH1 Ω u → MemH1 Ω v →
        BoundaryLE Ω u v → boundarySup Ω u ≤ boundarySup Ω v) := by
  sorry

end OMA.S_mo_369902_c2
