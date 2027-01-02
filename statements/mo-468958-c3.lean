-- corrects: mo-468958-c2
import Mathlib

/-!
# When does a sum of algebraically independent polynomials become dependent?

Source: https://mathoverflow.net/questions/468958

Let `f_0, ..., f_{m-1}, g, h ∈ F[x_0, ..., x_m]` over a field `F`, and suppose both
`{f_0, ..., f_{m-1}, g}` and `{f_0, ..., f_{m-1}, h}` are algebraically independent over `F`.
The question asks for a characterization of when `{f_0, ..., f_{m-1}, g + h}` remains
algebraically independent and whether an efficient decision algorithm exists, over general fields
including finite fields of positive characteristic.

What was missing in `mo-468958-c2`: `mo-468958-c2` only restated single-element algebraic
independence as transcendence over `F[f_i]` and proved that at most one scalar `c ∈ F` makes
`g + c • h` dependent; it gave neither an explicit criterion nor a decision procedure, and did not
analyze the characteristic-0 Jacobian characterization or the structural relationship to general
algebraic independence testing.

This statement gives a complete characterization in five parts:
1. **Effective finite-matrix rank criterion (all fields and characteristics, including finite
   fields):** With uniform degree bound `d = max 1 (max_i deg p_i)` and Perron-type relation bound
   `D = (m + 1) * d ^ m`, `{f_0, ..., f_{m-1}, g + h}` is algebraically independent over `F` if and
   only if the explicit finite monomial-evaluation matrix `monomialMatrix (Fin.snoc f (g + h))`
   over `F` has full column rank. Over any computable field (such as a finite field), this gives a
   concrete finite-dimensional linear-algebra decision procedure.
2. **Jacobian sufficiency (all characteristics):** Non-cancellation of the Jacobian determinants,
   `jacobianDet (Fin.snoc f g) + jacobianDet (Fin.snoc f h) ≠ 0`, always implies algebraic
   independence of `{f_0, ..., f_{m-1}, g + h}`.
3. **Scalar-pencil uniqueness (all fields, subsuming `mo-468958-c2`):** On the line `g + c • h`,
   at most one scalar `c ∈ F` makes `{f_0, ..., f_{m-1}, g + c • h}` algebraically dependent.
4. **Exact Jacobian cancellation characterization in characteristic 0:** When `CharZero F`,
   `{f_0, ..., f_{m-1}, g + h}` is algebraically independent if and only if
   `jacobianDet (Fin.snoc f g) + jacobianDet (Fin.snoc f h) ≠ 0`.
5. **Sum-splitting universality (all fields, including finite fields):** For every algebraically
   independent tuple `f_0, ..., f_{m-1}` and every polynomial `p ∈ F[x_0, ..., x_m]`, there exist
   `g, h` with `p = g + h` such that both `{f_0, ..., f_{m-1}, g}` and `{f_0, ..., f_{m-1}, h}` are
   algebraically independent. Thus the splitting hypothesis imposes no restriction on the last
   polynomial relative to general algebraic independence testing.
-/

namespace OMA.S_mo_468958_c3

/-- Exponent tuples in `n` variables of total degree at most `D`, represented as a finite type. -/
abbrev ExpTuple (n D : ℕ) := {α : Fin n → Fin (D + 1) // ∑ i, (α i).val ≤ D}

/-- Uniform degree bound `max 1 (max_i deg (p i))` for `n` polynomials in `n` variables. -/
noncomputable def degBound {F : Type*} [Field F] {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) F) : ℕ :=
  max 1 (Finset.univ.sup (fun i => (p i).totalDegree))

/-- Explicit Perron-type degree bound `(m + 1) * d ^ m` for a minimal algebraic dependence relation
among `m + 1` polynomials in `m + 1` variables of degree at most `d = degBound p`. -/
noncomputable def relationDegBound {F : Type*} [Field F] {m : ℕ}
    (p : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F) : ℕ :=
  (m + 1) * degBound p ^ m

/-- Finite coefficient matrix whose columns are the coefficient vectors of the monomial products
`∏ i, (p i) ^ (α i)` for exponent tuples `α` of total degree at most `relationDegBound p`, indexed
by output monomials of total degree at most `degBound p * relationDegBound p`. -/
noncomputable def monomialMatrix {F : Type*} [Field F] {m : ℕ}
    (p : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F) :
    Matrix (ExpTuple (m + 1) (degBound p * relationDegBound p))
           (ExpTuple (m + 1) (relationDegBound p)) F :=
  fun β α =>
    (∏ i, p i ^ (α.1 i).val).coeff
      (Finsupp.equivFunOnFinite.symm (fun j => (β.1 j).val))

/-- The Jacobian determinant `det (∂ p_i / ∂ x_j)` of `n` polynomials in `n` variables. -/
noncomputable def jacobianDet {F : Type*} [Field F] {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  Matrix.det (Matrix.of (fun i j : Fin n => MvPolynomial.pderiv j (p i)))

theorem main :
    (∀ (F : Type) [Field F] (m : ℕ)
        (f : Fin m → MvPolynomial (Fin (m + 1)) F)
        (g h : MvPolynomial (Fin (m + 1)) F),
      AlgebraicIndependent F (Fin.snoc f g) →
      AlgebraicIndependent F (Fin.snoc f h) →
      (AlgebraicIndependent F (Fin.snoc f (g + h)) ↔
        (monomialMatrix (Fin.snoc f (g + h))).rank =
          Fintype.card (ExpTuple (m + 1) (relationDegBound (Fin.snoc f (g + h))))) ∧
      (jacobianDet (Fin.snoc f g) + jacobianDet (Fin.snoc f h) ≠ 0 →
        AlgebraicIndependent F (Fin.snoc f (g + h))) ∧
      {c : F | ¬ AlgebraicIndependent F (Fin.snoc f (g + c • h))}.Subsingleton) ∧
    (∀ (F : Type) [Field F] [CharZero F] (m : ℕ)
        (f : Fin m → MvPolynomial (Fin (m + 1)) F)
        (g h : MvPolynomial (Fin (m + 1)) F),
      AlgebraicIndependent F (Fin.snoc f g) →
      AlgebraicIndependent F (Fin.snoc f h) →
      (AlgebraicIndependent F (Fin.snoc f (g + h)) ↔
        jacobianDet (Fin.snoc f g) + jacobianDet (Fin.snoc f h) ≠ 0)) ∧
    (∀ (F : Type) [Field F] (m : ℕ)
        (f : Fin m → MvPolynomial (Fin (m + 1)) F)
        (p : MvPolynomial (Fin (m + 1)) F),
      AlgebraicIndependent F f →
      ∃ g h : MvPolynomial (Fin (m + 1)) F,
        p = g + h ∧
        AlgebraicIndependent F (Fin.snoc f g) ∧
        AlgebraicIndependent F (Fin.snoc f h)) := by
  sorry

end OMA.S_mo_468958_c3
