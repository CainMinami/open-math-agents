-- corrects: mo-323029
import Mathlib

/-!
The analogue of a difference operator in Drinfeld module theory
https://mathoverflow.net/questions/323029

We give one precise answer, using the higher-rank difference operator of
“Logarithmic-type and exponential-type hypergeometric functions for function fields”
(https://www.sciencedirect.com/science/article/abs/pii/S0022314X2100202X).
For the tangent action S(z) = a₀ z, the shift is precomposition by dilation.
Subtract the lower Frobenius terms and divide by the leading coefficient.
For the Carlitz module this reads f(Tz) - T f(z). More generally S can
itself be the generator of another Drinfeld module. The Frobenius equation
for this operator detects equivariance for the entire polynomial ring.
-/
namespace OMA.S_mo_323029_c2

open Polynomial

/-- A Drinfeld module for F[T] in generator coordinates. The characteristic
map sends T to coeff 0. The nonzero top coefficient is recorded separately
so the formal rank is retained even over finite fields. -/
structure Drinfeld (K : Type) [Field K] where
  rank : ℕ
  positive : 0 < rank
  coeff : ℕ → K
  lead : K
  nonzero : lead ≠ 0

variable (F : Type) [Field F] [Fintype F] {K : Type} [Field K] [Algebra F K]

/-- The q-power Frobenius, viewed as an F-linear operator. -/
noncomputable def tau : Module.End F K :=
  (FiniteField.frobeniusAlgHom F K).toLinearMap

/-- Evaluation of the twisted polynomial for T, with multiplication
of endomorphisms given by composition. -/
noncomputable def generator (φ : Drinfeld K) : Module.End F K :=
  (∑ i ∈ Finset.range φ.rank, φ.coeff i • (tau F ^ i : Module.End F K)) +
    φ.lead • (tau F ^ φ.rank : Module.End F K)

/-- The F[T]-action on K-points induced by the Drinfeld module. -/
noncomputable def action (φ : Drinfeld K) : F[X] →ₐ[F] Module.End F K :=
  aeval (generator F φ)

/-- The normalized difference exists uniquely as an F-linear operator.
Its Frobenius equation characterizes all F[T]-intertwiners, including
the exponential functional equation when S is the tangent action. -/
theorem main : ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    (φ : Drinfeld K) (S : Module.End F K),
    ∃! D : Module.End F (Module.End F K),
      (∀ (f : Module.End F K) (z : K),
        D f z = (f (S z) - ∑ i ∈ Finset.range φ.rank,
          φ.coeff i * (f z) ^ (Fintype.card F ^ i)) / φ.lead) ∧
      (∀ f : Module.End F K,
        (∀ z : K, D f z = (f z) ^ (Fintype.card F ^ φ.rank)) ↔
        ∀ (a : F[X]) (z : K), f (aeval S a z) = action F φ a (f z)) := by
  sorry

end OMA.S_mo_323029_c2
