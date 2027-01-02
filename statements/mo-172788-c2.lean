-- corrects: mo-172788
import Mathlib

/-!
# A Koopman operator that preserves Poisson brackets comes from a symplectic map; a measure preserving shear does not preserve them

Source: https://mathoverflow.net/questions/172788
Credit: @pankajarm

The site's problem text for `mo-172788` reads:

  What distinguishes the Koopman operators of symplectomorphisms among the Koopman operators of
  general measure preserving maps of a symplectic manifold? (The source calls this a vague
  question: is there anything at all particular about them?)
  The Koopman operator of a measure preserving map phi : M -> M is U_phi f = f o phi.
  A symplectomorphism is a diffeomorphism phi with phi^* omega = omega; it preserves the
  Liouville measure.
  What counts as a solution: a property of the operators U_phi (spectral, algebraic or other)
  that holds for all symplectomorphisms but not for all measure preserving maps, with proof.

The merged parent statement works in a home-made structure whose axioms nearly contain the
claim (community review issue 182323). This edition works in the standard local model of every
symplectic manifold (Darboux): phase space `E n = (Fin n ⊕ Fin n → ℝ)`, with coordinates
`q i = z (inl i)` and `p i = z (inr i)`, the form `omega u v = ∑ i, (u_q i * v_p i - u_p i * v_q i)`
and the Poisson bracket `{f, g} = ∑ i, (∂f/∂q_i ∂g/∂p_i - ∂f/∂p_i ∂g/∂q_i)` defined with
`fderiv`. The algebraic property is: `U_phi` preserves Poisson brackets,
`{U_phi f, U_phi g} = U_phi {f, g}` for all differentiable `f, g`.

`main` states:
1. (converse direction) for every differentiable map `phi` of `E n`, if its Koopman operator
   preserves Poisson brackets of all differentiable functions, then `phi` is symplectic (its
   derivative preserves `omega` at every point);
2. for `n = 2` the linear shear `(q_0, q_1, p_0, p_1) ↦ (q_0 + q_1, q_1, p_0, p_1)` is measure
   preserving (determinant 1, orientation preserving) but its Koopman operator does not preserve
   Poisson brackets. So the property is not shared by all measure preserving maps, and not even
   by all volume and orientation preserving linear maps.

Scope: main proves only the converse direction (bracket preserving Koopman operator implies
symplectic, for differentiable maps) and the shear counterexample (measure preserving but not
bracket preserving). The forward direction (a symplectic map's Koopman operator preserves Poisson
brackets) and the linear Liouville part (linear symplectic maps preserve Lebesgue measure) are
credited to the public Lean in makai891124-prog/das-self-evolving-orchestrator (see Earlier work),
are not claimed, and are not in main; the proof file keeps them only as credited helper lemmas.
Main works on the standard phase space `ℝ^(2n)` (the Darboux local model) and for differentiable
maps and functions; it does NOT treat global symplectic manifolds, Koopman operators on `L²`
(spectral questions), or non-differentiable measure preserving maps (whose Koopman operators need
not even preserve differentiable functions).

Earlier work:
- The bracket property is classical (Poisson brackets are invariant under canonical
  transformations; e.g. V. I. Arnold, Mathematical Methods of Classical Mechanics, chapter on
  symplectic manifolds and Poisson brackets, and the Koopman-von Neumann literature). On MathOverflow 172788 (asked by alvarezpaiva,
  2014-06-27) the answer of 2014-07-30 states exactly that the Koopman operator is bracket
  preserving for the canonical Poisson bracket. Comments by André Henriques (2014-06-27).
- Earlier public Lean (found by code search, not compiled here): the forward direction
  "symplectic implies bracket preserving" and the linear Liouville fact (linear symplectic maps
  preserve Lebesgue measure) are proved on Hilbert phase spaces `X × X` in the PhyslibAlpha files
  of the GitHub repository makai891124-prog/das-self-evolving-orchestrator
  (`ClassicalMechanics/HamiltonianMechanics/SymplecticCanonicalTransformations.lean`:
  `poissonBracket_pullback_of_hasFDerivAt_symplectic`, `symplecticPhaseCLE_measurePreserving`).
  Both are credited to that repository, are not claimed here, and are not in main. Bracket
  invariance under Hamiltonian flows over the complex numbers is in S. Armstrong and
  Z. Komargodski's KAM-dev (`KAM/Canonical/Symplectic.lean`, `canonical_bracket`). We did not
  find the converse (item 1 of main) or the shear counterexample (item 2) in Lean.
- Linear algebra from Mathlib (`Matrix.J`, `Matrix.symplecticGroup`, `SymplecticGroup.mem_iff'`,
  `SymplecticGroup.det_eq_one`). We claim only this Lean 4 formulation and proof.
- Parent statement `mo-172788` on main; community review issue 182323 (Hermessz, 2026-12-02).
-/

namespace OMA.S_mo_172788_c2

open MeasureTheory

/-- Phase space `ℝ^(2n)`: `z (Sum.inl i)` is `q_i`, `z (Sum.inr i)` is `p_i`. -/
abbrev E (n : ℕ) := Fin n ⊕ Fin n → ℝ

/-- The basis vector of coordinate `k`. -/
def e {n : ℕ} (k : Fin n ⊕ Fin n) : E n := Pi.single k 1

/-- The standard symplectic form `∑ dq_i ∧ dp_i`. -/
def omega {n : ℕ} (u v : E n) : ℝ :=
  ∑ i, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

/-- The canonical Poisson bracket `{f, g} = ∑ (∂f/∂q_i ∂g/∂p_i - ∂f/∂p_i ∂g/∂q_i)`. -/
noncomputable def poissonBracket {n : ℕ} (f g : E n → ℝ) (z : E n) : ℝ :=
  ∑ i, (fderiv ℝ f z (e (Sum.inl i)) * fderiv ℝ g z (e (Sum.inr i)) -
    fderiv ℝ f z (e (Sum.inr i)) * fderiv ℝ g z (e (Sum.inl i)))

/-- `φ` is symplectic: its derivative preserves `omega` at every point. -/
def IsSymplectic {n : ℕ} (φ : E n → E n) : Prop :=
  ∀ z u v, omega (fderiv ℝ φ z u) (fderiv ℝ φ z v) = omega u v

/-- The Koopman operator `U_φ f = f ∘ φ` preserves Poisson brackets of differentiable
functions. -/
def KoopmanPreservesBracket {n : ℕ} (φ : E n → E n) : Prop :=
  ∀ f g : E n → ℝ, Differentiable ℝ f → Differentiable ℝ g →
    ∀ z, poissonBracket (f ∘ φ) (g ∘ φ) z = poissonBracket f g (φ z)

/-- The shear `(q_0, q_1, p_0, p_1) ↦ (q_0 + q_1, q_1, p_0, p_1)` on `E 2`. -/
def shear : E 2 → E 2 := fun z =>
  Function.update z (Sum.inl 0) (z (Sum.inl 0) + z (Sum.inl 1))

theorem main :
    (∀ (n : ℕ) (φ : E n → E n), Differentiable ℝ φ →
      KoopmanPreservesBracket φ → IsSymplectic φ) ∧
    (MeasurePreserving shear volume volume ∧ ¬ KoopmanPreservesBracket shear) := by
  sorry

end OMA.S_mo_172788_c2
