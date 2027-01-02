-- corrects: mo-333916-c2
import Mathlib

/-!
MathOverflow 333916:
https://mathoverflow.net/questions/333916

Let G be a finite group, p a prime not dividing |G|, and rho_Q : G -> GL_n(Q) an irreducible
rational representation. As the question notes, after conjugation in GL_n(Q) we may assume
rho_Q takes values in GL_n(Z), and then reduce modulo p to obtain an F_p[G]-representation.
For a cyclic group G = C_N acting on Q[X]/(Phi_N(X)), the mod-p reduction splits according
to the factorization of Phi_N(X) over F_p into pairwise non-isomorphic irreducible
F_p[G]-representations of equal dimension f = ord_N(p) and multiplicity 1.

The previous edition mo-333916-c2 only characterized individual mod-p irreducible
subrepresentations as minimal nonzero images of integral commuting endomorphisms, omitting
the mutual structure of the irreducible constituents (isomorphism classes, equal
multiplicities given by the Schur index, equal dimensions, isomorphic endomorphism fields,
and the cyclotomic-like splitting of the center of the rational endomorphism division ring).

This corrected statement establishes the full generalization for arbitrary finite groups G
and primes p not dividing |G|:
1. Every irreducible Q[G]-representation rho_Q : G ->* Mat_n(Q) is conjugate over GL_n(Q)
   to an integral representation rho_Z : G ->* Mat_n(Z).
2. Any two integral conjugates of rho_Q over GL_n(Q) have isomorphic mod-p reductions as
   F_p[G]-modules.
3. For every integral conjugate rho_Z of rho_Q via P in GL_n(Q), with rational endomorphism
   division ring D = End_{Q[G]}(V_Q), center K = Z(D), and ring of integers O_K = integralClosure Z K,
   the reduced F_p[G]-module V_p decomposes as V_p ≃ ∏_{i : Fin r} (Fin m -> S_i), where
   S_1, ..., S_r are pairwise non-isomorphic simple F_p[G]-submodules, all occurring with the
   same multiplicity m equal to the Schur index (m^2 * dim_Q K = dim_Q D), all having the same
   F_p-dimension d, and all having pairwise isomorphic finite endomorphism fields of degree f
   over F_p, with r * f = dim_Q K, n = r * m * d, (m * f) ∣ d, d * dim_Q D = f * m * n, and
   End_{F_p[G]}(V_p) ≃ ∏_{i : Fin r} Mat_m(End_{F_p[G]}(S_i)).
4. Moreover, the simple constituents S_i are canonically indexed by the prime ideals Primes_i
   of O_K lying above p: p splits unramified as p O_K = ∏_i Primes_i into r distinct maximal
   ideals, the rational action of O_K on V_Q conjugated by P is p-integral and reduces mod p
   to a ring homomorphism theta : O_K -> End_{F_p[G]}(V_p) preserving each S_i, whose
   restriction theta_res_i : O_K -> End_{F_p[G]}(S_i) is surjective with kernel Primes_i.
   Hence O_K / Primes_i ≃ End_{F_p[G]}(S_i) and O_K / p O_K ≃ ∏_i End_{F_p[G]}(S_i), so r is
   the number of primes of O_K above p and f is their common residue degree (recovering
   f = ord_N(p) and r = phi(N) / ord_N(p) for the cyclic case K = Q(zeta_N)).
-/

namespace OMA.S_mo_333916_c3

open Matrix

abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

def castMat (K : Type) [Ring K] {n : ℕ} : Mat n ℤ →+* Mat n K :=
  (Int.castRingHom K).mapMatrix

noncomputable def matRep (K : Type) [Field K] {G : Type} [Group G] {n : ℕ}
    (ρ : G →* Mat n K) : Representation K G (Fin n → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toMonoidHom.comp ρ

noncomputable def intRep (K : Type) [Field K] {G : Type} [Group G] {n : ℕ}
    (ρ : G →* Mat n ℤ) : Representation K G (Fin n → K) :=
  matRep K ((castMat K).toMonoidHom.comp ρ)

noncomputable def endMatrix (K : Type) [Field K] {G : Type} [Group G] {n : ℕ}
    (ρ : G →* Mat n K)
    (f : Module.End (MonoidAlgebra K G) (matRep K ρ).asModule) : Mat n K :=
  LinearMap.toMatrix' ((matRep K ρ).asModuleEquiv.toLinearMap.comp
    ((f.restrictScalars K).comp (matRep K ρ).asModuleEquiv.symm.toLinearMap))

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (n p : ℕ) [Fact p.Prime],
    ¬ p ∣ Fintype.card G →
    ∀ (ρQ : G →* Mat n ℚ),
    IsSimpleModule (MonoidAlgebra ℚ G) (matRep ℚ ρQ).asModule →
    (∃ (P : (Mat n ℚ)ˣ) (ρZ : G →* Mat n ℤ),
      ∀ g : G, (P : Mat n ℚ) * ρQ g * (P⁻¹ : Mat n ℚ) = castMat ℚ (ρZ g)) ∧
    (∀ (ρ₁ ρ₂ : G →* Mat n ℤ),
      (∃ P₁ : (Mat n ℚ)ˣ,
        ∀ g : G, (P₁ : Mat n ℚ) * ρQ g * (P₁⁻¹ : Mat n ℚ) = castMat ℚ (ρ₁ g)) →
      (∃ P₂ : (Mat n ℚ)ˣ,
        ∀ g : G, (P₂ : Mat n ℚ) * ρQ g * (P₂⁻¹ : Mat n ℚ) = castMat ℚ (ρ₂ g)) →
      Nonempty ((intRep (ZMod p) ρ₁).asModule ≃ₗ[MonoidAlgebra (ZMod p) G]
        (intRep (ZMod p) ρ₂).asModule)) ∧
    (∀ (ρZ : G →* Mat n ℤ) (P : (Mat n ℚ)ˣ),
      (∀ g : G, (P : Mat n ℚ) * ρQ g * (P⁻¹ : Mat n ℚ) = castMat ℚ (ρZ g)) →
      let VQ := (matRep ℚ ρQ).asModule
      let Vp := (intRep (ZMod p) ρZ).asModule
      let D := Module.End (MonoidAlgebra ℚ G) VQ
      let K := Subalgebra.center ℚ D
      let OK := integralClosure ℤ (Subring.center D)
      ∃ (r m d f : ℕ) (S : Fin r → Submodule (MonoidAlgebra (ZMod p) G) Vp)
        (Primes : Fin r → Ideal OK)
        (θ : OK →+* Module.End (MonoidAlgebra (ZMod p) G) Vp)
        (θ_res : ∀ i : Fin r, OK →+* Module.End (MonoidAlgebra (ZMod p) G) (S i)),
        0 < r ∧ 0 < m ∧ 0 < d ∧ 0 < f ∧
        (∀ i, IsSimpleModule (MonoidAlgebra (ZMod p) G) (S i)) ∧
        (∀ i j, i ≠ j → IsEmpty (S i ≃ₗ[MonoidAlgebra (ZMod p) G] S j)) ∧
        Nonempty (Vp ≃ₗ[MonoidAlgebra (ZMod p) G] ((i : Fin r) → Fin m → S i)) ∧
        (∀ i, Module.finrank (ZMod p) (S i) = d) ∧
        (∀ i, Module.finrank (ZMod p) (Module.End (MonoidAlgebra (ZMod p) G) (S i)) = f) ∧
        (∀ i, IsField (Module.End (MonoidAlgebra (ZMod p) G) (S i))) ∧
        (∀ i j, Nonempty (Module.End (MonoidAlgebra (ZMod p) G) (S i) ≃ₐ[ZMod p]
          Module.End (MonoidAlgebra (ZMod p) G) (S j))) ∧
        m ^ 2 * Module.finrank ℚ K = Module.finrank ℚ D ∧
        r * f = Module.finrank ℚ K ∧
        n = r * m * d ∧
        (m * f) ∣ d ∧
        d * Module.finrank ℚ D = f * m * n ∧
        Nonempty (Module.End (MonoidAlgebra (ZMod p) G) Vp ≃ₐ[ZMod p]
          ((i : Fin r) → Matrix (Fin m) (Fin m) (Module.End (MonoidAlgebra (ZMod p) G) (S i)))) ∧
        (∀ i, (Primes i).IsPrime ∧ (Primes i).IsMaximal ∧ (p : OK) ∈ Primes i) ∧
        Function.Injective Primes ∧
        (∀ Q : Ideal OK, Q.IsPrime → (p : OK) ∈ Q → ∃ i, Primes i = Q) ∧
        Ideal.span {(p : OK)} = ∏ i : Fin r, Primes i ∧
        (∀ x : OK, ∃ (a : ℤ) (B : Mat n ℤ), ¬ ((p : ℤ) ∣ a) ∧
          (a : ℚ) • ((P : Mat n ℚ) * endMatrix ℚ ρQ ((x : Subring.center D) : D) * (P⁻¹ : Mat n ℚ)) =
            castMat ℚ B ∧
          (a : ZMod p) • endMatrix (ZMod p) ((castMat (ZMod p)).toMonoidHom.comp ρZ) (θ x) =
            castMat (ZMod p) B) ∧
        (∀ (i : Fin r) (x : OK) (v : S i), θ x v.1 = (θ_res i x v).1) ∧
        (∀ i, Function.Surjective (θ_res i)) ∧
        (∀ i, RingHom.ker (θ_res i) = Primes i) ∧
        (∀ i, Nonempty ((OK ⧸ Primes i) ≃+* Module.End (MonoidAlgebra (ZMod p) G) (S i))) ∧
        Nonempty ((OK ⧸ Ideal.span {(p : OK)}) ≃+*
          ((i : Fin r) → Module.End (MonoidAlgebra (ZMod p) G) (S i)))) := by
  sorry

end OMA.S_mo_333916_c3
