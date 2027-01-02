-- corrects: mo-410046
import Mathlib

/-!
Expressing symmetric function in power-sum basis, https://mathoverflow.net/questions/410046
Credit: @Harry-Jing

The question asks for a proof of the expansion (*), for x = (x_1,...,x_m) and y = (y_1,...,y_n),
  prod_i (1 - x_i z)^(-u) * prod_j (1 - y_j z)^(-v) * prod_(i,j) (1 - (x_i + y_j) z)^(-w)
    = sum over partitions lambda, mu of
        c_(lambda,mu)(u,v,w) * s_lambda(x) * s_mu(y) / (h_lambda * h_mu) * z^(|lambda| + |mu|),
where
  c_(lambda,mu)(u,v,w) = sum over nu inside lambda, eta inside mu, |nu| = |eta|, of
        c^(nu,eta)_(lambda,mu) * d_(nu,eta)(w) * P(u,v,w,m,n),
  P = prod over cells (i,j) of lambda/nu of (u + n w + j - i)
        * prod over cells (i,j) of mu/eta of (v + m w + j - i),
with rational numbers c^(nu,eta)_(lambda,mu) and monic polynomials d_(nu,eta) in Q[w] of degree |nu|;
h_lambda is the product of the hook lengths of lambda.

Kind: this is the question itself, in full generality: the identity (*) is true. The theorem says that there are
rational constants c and monic polynomials d of degree |nu| for which (*) holds, for all m and n, all x and y and all
exponents u, v, w, as an identity of formal power series in z. The same c and d serve all m and n, which is slightly
more than the question asks. The question leaves the values of c and d open, and so does the statement.
The thread (its one posted answer is by its own account partial) contains no proof of (*); the proof given with this
edition is our own. The earlier statement was only Newton's identities between elementary symmetric polynomials and
power sums, a textbook fact that does not mention the expansion.
Not covered: no closed formula for c and d is claimed in the statement. The asker's intended route (expanding both
sides in the power sum basis) is not part of it.

Conventions.
* Partitions are Mathlib's Young diagrams; cells (i, j) are (row, column) counted from 0, so the content j - i is the
  same as with indices from 1. `diagramsIn S` is the finite set of Young diagrams all of whose cells lie in S. The
  diagrams inside lambda are `diagramsIn lambda.cells`, and every diagram with at most N cells lies in the N by N square.
* x and y take values in an arbitrary commutative Q-algebra R, and u, v, w are arbitrary elements of R. This includes
  real or complex numbers and also independent variables (R a polynomial ring).
* (1 - a z)^(-t) is the binomial series: the coefficient of z^k is t (t+1) ... (t+k-1) / k! * a^k.
* The Schur polynomial s_lambda(x_1,...,x_m) is given by the Jacobi-Trudi determinant det (h_(lambda_i - i + j)), of
  size the number of rows of lambda, in Mathlib's complete homogeneous symmetric polynomials `MvPolynomial.hsymm`,
  with h_k = 0 for k < 0.
-/

namespace OMA.S_mo_410046_c2

open Finset

/-- The finite set of all Young diagrams whose cells all lie in the finite set `S`. -/
noncomputable def diagramsIn (S : Finset (ℕ × ℕ)) : Finset YoungDiagram :=
  open Classical in
  (Finset.subtype (fun s : Finset (ℕ × ℕ) => IsLowerSet (s : Set (ℕ × ℕ))) S.powerset).map
    ⟨fun s => (⟨s.1, s.2⟩ : YoungDiagram), fun _ _ h => Subtype.ext (congrArg YoungDiagram.cells h)⟩

/-- `h_lambda`, the product over the cells of `lam` of the hook length `arm + leg + 1`. -/
def hookProd (lam : YoungDiagram) : ℕ :=
  ∏ c ∈ lam.cells, ((lam.rowLen c.1 - c.2 - 1) + (lam.colLen c.2 - c.1 - 1) + 1)

/-- The Schur polynomial `s_lam` in `m` variables, evaluated at `x`: the Jacobi-Trudi determinant
`det (h_(lam_i - i + j))`, where `lam.colLen 0` is the number of rows of `lam`. -/
noncomputable def schur {R : Type} [CommRing R] [Algebra ℚ R] {m : ℕ} (x : Fin m → R)
    (lam : YoungDiagram) : R :=
  (Matrix.of fun i j : Fin (lam.colLen 0) =>
    if (i : ℕ) ≤ lam.rowLen i + j then
      MvPolynomial.aeval x (MvPolynomial.hsymm (Fin m) ℚ (lam.rowLen i + j - i)) else 0).det

/-- The power `(1 - a z)^(-t)` as a formal power series in `z` (binomial series). -/
noncomputable def negPow {R : Type} [CommRing R] [Algebra ℚ R] (a t : R) : PowerSeries R :=
  PowerSeries.mk fun k =>
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * (ascPochhammer R k).eval t * a ^ k

/-- The product of `a + j - i` over the cells `(i, j)` of the skew diagram `lam / nu`. -/
def contentProd {R : Type} [CommRing R] (lam nu : YoungDiagram) (a : R) : R :=
  ∏ c ∈ lam.cells \ nu.cells, (a + (c.2 : R) - (c.1 : R))

/-- The coefficient `c_(lam,mu)(u,v,w)` built from the constants `c` and the polynomials `d`: the sum over
`nu` inside `lam` and `eta` inside `mu` with `|nu| = |eta|`. -/
noncomputable def coefficient {R : Type} [CommRing R] [Algebra ℚ R]
    (c : YoungDiagram → YoungDiagram → YoungDiagram → YoungDiagram → ℚ)
    (d : YoungDiagram → YoungDiagram → Polynomial ℚ) (m n : ℕ) (u v w : R)
    (lam mu : YoungDiagram) : R :=
  ∑ q ∈ (diagramsIn lam.cells ×ˢ diagramsIn mu.cells).filter (fun q => q.1.card = q.2.card),
    algebraMap ℚ R (c lam mu q.1 q.2) * Polynomial.aeval w (d q.1 q.2) *
      (contentProd lam q.1 (u + (n : R) * w) * contentProd mu q.2 (v + (m : R) * w))

/-- The expansion (*) holds, with rational constants `c` and monic polynomials `d` of degree `|nu|`. -/
theorem main :
    ∃ (c : YoungDiagram → YoungDiagram → YoungDiagram → YoungDiagram → ℚ)
      (d : YoungDiagram → YoungDiagram → Polynomial ℚ),
      (∀ nu eta : YoungDiagram, nu.card = eta.card →
        (d nu eta).Monic ∧ (d nu eta).natDegree = nu.card) ∧
      ∀ (R : Type) [CommRing R] [Algebra ℚ R] (m n : ℕ) (x : Fin m → R) (y : Fin n → R) (u v w : R),
        (∏ i, negPow (x i) u) * (∏ j, negPow (y j) v) * (∏ i, ∏ j, negPow (x i + y j) w) =
          PowerSeries.mk fun N =>
            ∑ p ∈ (diagramsIn (range N ×ˢ range N) ×ˢ diagramsIn (range N ×ˢ range N)).filter
                (fun p => p.1.card + p.2.card = N),
              coefficient c d m n u v w p.1 p.2 *
                algebraMap ℚ R (1 / ((hookProd p.1 : ℚ) * (hookProd p.2 : ℚ))) *
                (schur x p.1 * schur y p.2) := by
  sorry

end OMA.S_mo_410046_c2
