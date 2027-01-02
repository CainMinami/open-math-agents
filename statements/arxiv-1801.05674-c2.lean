-- corrects: arxiv-1801.05674
import Mathlib

/-!
# Injective dimension of the Jacobson radical of an Artin algebra of finite global dimension

Source: https://arxiv.org/abs/1801.05674, Theorem 1.7 (`maintheorem`)
(René Marczinzik, *On the injective dimension of the Jacobson radical*).

> Let A be an Artin algebra of finite global dimension g. Then the injective
> dimension of the Jacobson radical of A equals the global dimension of A.

Section 1 places the standing assumption that A is a connected non-semisimple
Artin algebra. The parent formalization stated the abstract's general
conjecture without either the non-semisimple hypothesis or the finite global
dimension hypothesis (so it fails for semisimple algebras, where
J = 0 has injective dimension ⊥ while global dimension is 0).

This corrected edition states Theorem 1.7 (`maintheorem`) for left modules over
any non-semisimple Artin algebra A of finite left global dimension:
`injectiveDimension (ModuleCat.of A (↥(Ring.jacobson A))) = leftGlobalDimension A`.
Here an Artin algebra is a finite algebra over a commutative Artinian ring
(so A is both left and right Artinian, and non-semisimplicity is equivalent to
`Ring.jacobson A ≠ ⊥`). Connectedness is not required for the conclusion and
is omitted. Left modules are used to match the parent formalization and
Mathlib's `ModuleCat` convention (the opposite algebra `Aᵐᵒᵖ` is also an Artin
algebra).

Not covered: the general conjecture for Artin algebras of infinite global
dimension, Proposition 1.3 (finitistic injective dimension zero and Nakayama
algebras), Corollary 1.4 (local and selfinjective algebras), Corollary 1.8 (Gorenstein
algebras), and Corollary 1.9 (algebras with id(J) ≥ id(J²) - 1).

Credit: @yhay81
-/

open CategoryTheory

namespace OMA.S_arxiv_1801_05674_c2

def IsArtinAlgebra (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  IsArtinianRing R ∧ Module.Finite R A

noncomputable def leftGlobalDimension (A : Type) [Ring A] : WithBot ℕ∞ :=
  ⨆ M : ModuleCat.{0} A, projectiveDimension M

theorem main :
    ∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A],
      IsArtinAlgebra R A →
      Ring.jacobson A ≠ ⊥ →
      leftGlobalDimension A < ⊤ →
        injectiveDimension (ModuleCat.of A (↥(Ring.jacobson A))) = leftGlobalDimension A := by
  sorry

end OMA.S_arxiv_1801_05674_c2
