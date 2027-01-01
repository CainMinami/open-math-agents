-- corrects: mo-239233
import Mathlib

/-!
Exceptional primes in the Kummer-Dedekind theorem over an arbitrary Dedekind domain
(corrected edition of mo-239233)

Source: https://mathoverflow.net/questions/239233
(Question by 352506, score 2, 0 answers, 0 comments.)

Parent issue: The parent statement `mo-239233` (by @Genbox, Codex `gpt-6.1-terra`;
proof PR #210306 by faddat, merged 2026-12-06, flagged 2026-12-13) only checks the
illustrative example `r^2 = 5`, `theta = (1 + r) / 2`, comparing `X^2 - 5` and
`X^2 - X - 1` modulo 2, without defining any finite exceptional set `S` of primes or
stating the Kummer-Dedekind criterion over a general Dedekind domain.

What is stated:
- Retains the parent `mo-239233` example verbatim.
- For any Dedekind domain `A` with fraction field `K`, any finite separable field
  extension `L / K` with integral closure `B = integralClosure A L`, and any primitive
  element `t : L` (`Algebra.adjoin K {t} = ⊤`):
  1. Clearing denominators: there exists nonzero `a : A` such that `a • t` is integral
     over `A` and still generates `L` over `K`.
  2. When `t` is integral over `A` (so `tB = ⟨t, ht⟩ : B`), let
     `d = Algebra.discr A (Algebra.adjoin.powerBasis' htB).basis : A` be the
     discriminant of the minimal polynomial `f = minpoly A tB` (equal to the trace-matrix
     determinant of `1, t, ..., t^{deg f - 1}`). Then `d ≠ 0`, and both exceptional sets
     `S2 = {I : Ideal A | I.IsMaximal ∧ Ideal.span {d} ≤ I ^ 2}` (generalizing
     `p^2 ∣ disc f`) and `S1 = {I : Ideal A | I.IsMaximal ∧ d ∈ I}` (generalizing
     `p ∣ disc f`) are finite, with `S2 ⊆ S1`.
  3. Sharp criterion (`I ∉ S2`): for every nonzero maximal ideal `I` of `A` with
     `¬ Ideal.span {d} ≤ I ^ 2`, the conductor of `A[tB]` in `B` satisfies
     `(conductor A tB).comap (algebraMap A B) ⊔ I = ⊤`, and the full Kummer-Dedekind
     theorem holds at `I`:
     - `B ⧸ I.map (algebraMap A B)` is ring-isomorphic to
       `(A ⧸ I)[X] ⧸ Ideal.span {(minpoly A tB).map (Ideal.Quotient.mk I)}`;
     - the prime factors of `I.map (algebraMap A B)` in `B` correspond bijectively (via
       an explicit map `q ↦ Ideal.span (I.map (algebraMap A B) ∪ {Q.aeval tB})` for any
       lift `Q` of `q`) to the normalized irreducible factors of
       `(minpoly A tB).map (Ideal.Quotient.mk I)` in `(A ⧸ I)[X]`, with matching
       `emultiplicity` (ramification index).
  4. Simpler criterion (`I ∉ S1`): for every nonzero maximal ideal `I` of `A` with
     `d ∉ I`, we have `d ∈ (conductor A tB).comap (algebraMap A B)` (so `I ∉ S2` and
     Kummer-Dedekind applies at `I`), and `(minpoly A tB).map (Ideal.Quotient.mk I)` is
     separable over `A ⧸ I` (so all ramification indices equal 1).

Not covered:
- Literature references discussing the PID case.
- Relating `Algebra.discr A (powerBasis' htB).basis` to `Polynomial.discr f` (they agree
  up to sign `±1`, so they generate the same ideal).

Parent formalization: @Genbox (Codex, model gpt-6.1-terra); flagged PR #210306 by faddat.
Credit: @yhay81
-/

namespace OMA.S_mo_239233_c2

open Polynomial Ideal UniqueFactorizationMonoid
open scoped Classical

/-- Parent `mo-239233` illustrative example, plus the general Kummer-Dedekind exceptional
prime criteria (`p^2 ∤ disc` and `p ∤ disc`) over an arbitrary Dedekind domain `A` in any
characteristic. -/
theorem main :
    ((∀ r : ℝ, r ^ 2 = 5 → ((1 + r) / 2) ^ 2 - ((1 + r) / 2) - 1 = 0 ∧
        2 * ((1 + r) / 2) - 1 = r) ∧
      (∀ x : ZMod 2, x ^ 2 - 5 = (x + 1) ^ 2) ∧
      ((1 : ZMod 2) ^ 2 - 5 = 0 ∧ 2 * (1 : ZMod 2) = 0) ∧
      (∀ x : ZMod 2, x ^ 2 - x - 1 ≠ 0)) ∧
    (∀ (A K L : Type) [CommRing A] [IsDedekindDomain A]
      [Field K] [Algebra A K] [IsFractionRing A K]
      [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
      [Algebra A L] [IsScalarTower A K L],
      let B := integralClosure A L
      letI : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
      letI : Module.IsTorsionFree A B :=
        ⟨fun a ha b₁ b₂ h =>
          mul_left_cancel₀ (a := algebraMap A B a) (fun h0 => by
            have ha0 : a = 0 := IsFractionRing.injective A K (a₁ := a) (a₂ := 0) <| by
              rw [map_zero]
              exact (map_eq_zero (algebraMap K L)).mp <| by
                rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L]
                simpa using congrArg (algebraMap B L) h0
            exact one_ne_zero (ha.1 (show a * (1 : A) = a * 0 by simp [ha0])))
          (by simpa [Algebra.smul_def] using h)⟩
      (∀ t : L, Algebra.adjoin K ({t} : Set L) = ⊤ →
        ∃ a : A, a ≠ 0 ∧ IsIntegral A (algebraMap A L a * t) ∧
          Algebra.adjoin K ({algebraMap A L a * t} : Set L) = ⊤) ∧
      (∀ (t : L) (ht : IsIntegral A t), Algebra.adjoin K ({t} : Set L) = ⊤ →
        let tB : B := ⟨t, ht⟩
        let htB : IsIntegral A tB :=
          (isIntegral_algebraMap_iff (Subtype.val_injective)).mp ht
        let d : A := Algebra.discr A (Algebra.adjoin.powerBasis' htB).basis
        let S2 : Set (Ideal A) := {I | I.IsMaximal ∧ Ideal.span {d} ≤ I ^ 2}
        let S1 : Set (Ideal A) := {I | I.IsMaximal ∧ d ∈ I}
        d ≠ 0 ∧ S2.Finite ∧ S1.Finite ∧ S2 ⊆ S1 ∧
        (∀ I : Ideal A, ∀ [I.IsMaximal], I ≠ ⊥ → ¬ Ideal.span {d} ≤ I ^ 2 →
          letI : Field (A ⧸ I) := Ideal.Quotient.field I
          let fbar : (A ⧸ I)[X] := (minpoly A tB).map (Ideal.Quotient.mk I)
          (conductor A tB).comap (algebraMap A B) ⊔ I = ⊤ ∧
          Nonempty (B ⧸ I.map (algebraMap A B) ≃+* (A ⧸ I)[X] ⧸ Ideal.span {fbar}) ∧
          (∃ e : {J : Ideal B | J ∈ normalizedFactors (I.map (algebraMap A B))} ≃
              {q : (A ⧸ I)[X] | q ∈ normalizedFactors fbar},
            (∀ q : {q : (A ⧸ I)[X] | q ∈ normalizedFactors fbar},
              emultiplicity (e.symm q).val (I.map (algebraMap A B)) =
                emultiplicity q.val fbar) ∧
            (∀ (q : (A ⧸ I)[X]) (hq : q ∈ normalizedFactors fbar) (Q : A[X]),
              Q.map (Ideal.Quotient.mk I) = q →
              (e.symm ⟨q, hq⟩).val =
                Ideal.span (I.map (algebraMap A B) ∪ {Polynomial.aeval tB Q})))) ∧
        (∀ I : Ideal A, ∀ [I.IsMaximal], I ≠ ⊥ → d ∉ I →
          letI : Field (A ⧸ I) := Ideal.Quotient.field I
          d ∈ (conductor A tB).comap (algebraMap A B) ∧
          ((minpoly A tB).map (Ideal.Quotient.mk I)).Separable))) := by
  sorry

end OMA.S_mo_239233_c2
