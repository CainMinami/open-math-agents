-- corrects: mo-90518
import Mathlib

/-!
MO 90518 and the family in MO 90260. Work over k[a], writing X 5 for the
base parameter a (degree zero) and X 0 through X 4 for projective coordinates.
The kernel of the parametrization defines the schematic closure over the
line: its quotient embeds in k[s,t][a], hence is torsion-free over the PID
k[a] and flat. Take the special fiber by imposing a = 0 *after* the kernel.

The theorem also identifies this fiber with the ideal in the question.
The last clause works on the full localizations, so applies in particular
to their degree-zero subrings, the rings of the standard affine opens of
Proj. Thus no nonzero nilpotent global function can glue from these charts.
The putative local functions x₂/xᵢ already vanish individually.
-/

namespace OMA.S_mo_90518_c2
open MvPolynomial
noncomputable section
variable (k : Type) [Field k]
abbrev R := MvPolynomial (Fin 6) k
abbrev B := MvPolynomial (Fin 2) k

def term (m n : ℕ) : B k :=
  monomial (Finsupp.single 0 m + Finsupp.single 1 n) 1

def family : R k →ₐ[k] Polynomial (B k) :=
  aeval ![Polynomial.C (term k 4 0), Polynomial.C (term k 3 1),
    Polynomial.X * Polynomial.C (term k 2 2), Polynomial.C (term k 1 3),
    Polynomial.C (term k 0 4), Polynomial.X]

def projected : R k →+* B k :=
  Polynomial.constantCoeff.comp (family k).toRingHom

def fiber : Ideal (R k) :=
  RingHom.ker (family k).toRingHom ⊔ Ideal.span {X 5}

def erase : R k →ₐ[k] R k :=
  aeval fun i => if i = 2 ∨ i = 5 then 0 else X i

/-- Extend the relations in just the four surviving coordinates. -/
def quartic : Ideal (R k) :=
  Ideal.span {p | erase k p = p ∧ projected k p = 0}

def givenIdeal : Ideal (R k) :=
  quartic k ⊔ Ideal.span {X 5} ⊔
    Ideal.span (Set.range fun i : Fin 5 => (X 2 : R k) * X i.castSucc)

abbrev A := R k ⧸ fiber k
def x (i : Fin 5) : A k := Ideal.Quotient.mk (fiber k) (X i.castSucc)
abbrev Chart (i : Fin 5) := Localization.Away (x k i)

theorem main : ∀ (k : Type) [Field k],
    fiber k = givenIdeal k ∧
    x k 2 ≠ 0 ∧ x k 2 ^ 2 = 0 ∧
    (∀ i : Fin 5, ∀ p : R k,
      algebraMap (A k) (Chart k i) (Ideal.Quotient.mk (fiber k) p) = 0 ↔
        projected k p = 0 ∨ i = 2) ∧
    ∀ i : Fin 5, IsReduced (Chart k i) ∧
      algebraMap (A k) (Chart k i) (x k 2) = 0 := by sorry

end
end OMA.S_mo_90518_c2
