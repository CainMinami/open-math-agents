-- corrects: arxiv-2307.16794
import Mathlib

/-!
Monotone links in DAHA and EHA, https://arxiv.org/abs/2307.16794
Credit: @Harry-Jing

Source: Pavel Galashin and Thomas Lam, Monotone links in DAHA and EHA. To every monotone curve C from
(0,0) to (m,n) they attach a symmetric function F_C over ℚ(q,t). Their main conjecture (Section 1) says that
for a ℤ-convex curve C with k lattice segments the series F_C / (1-t)^(k-1) is q,t-Schur positive; for a
primitive curve (k = 1, no lattice point of C strictly inside) this says that F_C itself is Schur positive.

What is stated here: a PARTIAL answer, the specialization t = 1 of F_C, which the paper settles
(the proposition of Section 7.6, The specialization t = 1, a variant of equation (148) of Blasiak, Haiman, Morse,
Pun and Seelinger, https://arxiv.org/abs/2102.07931). For EVERY monotone curve C, convex or not, primitive or
not:
(1) F_C at t = 1 is the sum over the lattice paths P weakly below C that pass through all lattice points of C
    of q^(area(P_C) - area(P)) h_P, where P_C is the highest lattice path weakly below C;
(2) hence F_C at t = 1 is Schur positive: it is a combination of Schur functions s_λ, λ a partition of m with at
    most n parts, with coefficients in ℕ[q]. For primitive ℤ-convex C this is the case t = 1 of the conjecture.
Result (1) is the paper's; (2) is its immediate consequence through the Pieri rule.

NOT covered: the conjecture itself for general q and t (no general proof is known to us; for torus links see Kim and
Oh, https://arxiv.org/abs/2602.06338), and, for a curve with k > 1 segments, the
quotient by (1-t)^(k-1), which has no value at t = 1.

What the earlier statement got wrong: it stated the power sum expansions of e_1 and e_2 at X(1 - 1/t)
(an example in Section 2), a routine identity in which no curve, no F_C and no positivity occurs.

Conventions.
* F_C is defined here by the closed formula of the paper (Section 7.4, Shuffle algebra, after
  Blasiak et al.): F_C is the polynomial part of the q,t-symmetrization H of
  x^b / ∏ (1 - q t x_i/x_(i+1)), the product over the i for which C has no lattice point at height i; that is,
  the formal character expansion of
  x^b ∏_i (1 - q t x_i/x_(i+1))⁻¹ ∏_(i<j) (1 - q t x_i/x_j) / ((1 - q x_i/x_j)(1 - t x_i/x_j)),
  expanded in the ratios x_i/x_j, i < j, in which each monomial x^γ is replaced by the Schur function s_γ.
  The paper first defines F_C by the action of the elliptic Hall algebra and then derives this formula (with a proof
  sketch); that equality is not reproved here. The exponents b are the horizontal runs of P_C read from the bottom, so that F_C
  has degree m, as in the paper's table of small curves (Section 9) and as in its definition of h_P; the text of
  Section 7.4 numbers the steps by the columns of the rectangle instead of its rows, which would give degree n and
  contradict that table. With rows, the formula was compared by computer with all 29 entries
  of the table (curves up to 3 by 3, q and t general) and agrees.
* s_γ for an integer vector γ is the Jacobi-Trudi determinant det (h_(γ_i - i + j)), with h_a = 0 for a < 0. It is
  the Schur function for a partition γ, and in general plus or minus a Schur function, or 0; it is 0 when the
  straightened weight is not polynomial, so it includes the truncation to the polynomial part.
* A symmetric function is given by its values in N variables for all N; the coefficients in (2) do not depend on N.
* The height is n = r + 1, rows are numbered from 0, and z_l (l = 0, ..., r-1) stands for the ratio of the
  variables of rows l and l+1. The coefficient ring of F_C is ℤ[q][t]: t is the outer variable.
-/

namespace OMA.S_arxiv_2307_16794_c2

open scoped BigOperators Polynomial

/-- A monotone curve from (0,0) to (m,n): the graph of a strictly increasing continuous function
on [0,m] with value 0 at 0 and n at m. (Values outside [0,m] are never used.) -/
structure MonotoneCurve (m n : ℕ) where
  /-- the function whose graph is the curve -/
  toFun : ℝ → ℝ
  continuousOn : ContinuousOn toFun (Set.Icc 0 (m : ℝ))
  strictMonoOn : StrictMonoOn toFun (Set.Icc 0 (m : ℝ))
  map_zero : toFun 0 = 0
  map_end : toFun m = n

/-- An up-right lattice path from (0,0) to (m,n) is encoded by the abscissae `y 0 ≤ y 1 ≤ ... ≤ y (n-1) ≤ m` of its
up steps; `y j` is the abscissa of the up step from height j to height j+1. This is the encoding of the highest
lattice path `P_C` weakly below C: its j-th up step sits at the least integer x with `(x, j+1)` weakly below C. -/
noncomputable def topPath {m n : ℕ} (C : MonotoneCurve m n) (j : Fin n) : ℕ :=
  sInf {x : ℕ | x ≤ m ∧ ((j : ℕ) : ℝ) + 1 ≤ C.toFun x}

/-- The curve passes through a lattice point at height j. -/
def MeetsHeight {m n : ℕ} (C : MonotoneCurve m n) (j : ℕ) : Prop :=
  ∃ p : ℕ, p ≤ m ∧ C.toFun p = j

/-- The lattice path with up steps at the abscissae `y` passes through the lattice point (p,j): the up steps
below height j are weakly left of p, those above height j are weakly right of p. -/
def PassesThrough {n : ℕ} (y : Fin n → ℕ) (p j : ℕ) : Prop :=
  (∀ i : Fin n, (i : ℕ) < j → y i ≤ p) ∧ (∀ i : Fin n, j ≤ (i : ℕ) → p ≤ y i)

open Classical in
/-- The lattice paths from (0,0) to (m,n) that stay weakly below C and pass through every lattice point
of C. (As C is increasing, a path is weakly below C when the upper ends of its up steps are.) -/
noncomputable def pathsBelow {m n : ℕ} (C : MonotoneCurve m n) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter fun y =>
    Monotone y ∧ (∀ j : Fin n, ((j : ℕ) : ℝ) + 1 ≤ C.toFun (y j)) ∧
      ∀ p j : ℕ, p ≤ m → C.toFun p = j → PassesThrough y p j

/-- The number of unit squares of the rectangle [0,m] × [0,n] below the path. -/
def area (m : ℕ) {n : ℕ} (y : Fin n → ℕ) : ℕ := ∑ j, (m - y j)

/-- The horizontal runs of the path with up steps at `y`: `run y 0 = y 0` at height 0 and
`run y j = y j - y (j-1)` at height j, for j ≤ r. (The last run, at height r+1, is `m - y r`.) -/
def run {r : ℕ} (y : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ :=
  Fin.cases (y 0) fun i : Fin r => y i.succ - y i.castSucc

/-- The complete homogeneous symmetric polynomial h_a in N variables for an integer a, with h_a = 0 for a < 0. -/
noncomputable def hInt (N : ℕ) (R : Type) [CommRing R] (a : ℤ) : MvPolynomial (Fin N) R :=
  if 0 ≤ a then MvPolynomial.hsymm (Fin N) R a.toNat else 0

/-- The Schur function s_γ in N variables of an integer vector γ: the Jacobi-Trudi determinant. -/
noncomputable def schur (N : ℕ) (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℤ) : MvPolynomial (Fin N) R :=
  Matrix.det (Matrix.of fun i j : Fin n => hInt N R (γ i - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)))

/-- h_P for the path P with up steps at `y`: the product of h_a over all horizontal runs a of P. -/
noncomputable def hPath (N : ℕ) (R : Type) [CommRing R] (m : ℕ) {r : ℕ} (y : Fin (r + 1) → ℕ) :
    MvPolynomial (Fin N) R :=
  (∏ j, hInt N R (run (fun i => (y i : ℤ)) j)) * hInt N R ((m : ℤ) - (y (Fin.last r) : ℤ))

/-- The ratio x_i/x_j, i < j, as the monomial z_i z_(i+1) ... z_(j-1) in the ratios z_l = x_l/x_(l+1). -/
noncomputable def ratio (R : Type) [CommRing R] {r : ℕ} (i j : Fin (r + 1)) : MvPowerSeries (Fin r) R :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin r => i ≤ l.castSucc ∧ l.castSucc < j), MvPowerSeries.X l

/-- The geometric series 1/(1 - f), for a power series f without constant term. -/
noncomputable def geom {R : Type} [CommRing R] {r : ℕ} (f : MvPowerSeries (Fin r) R) : MvPowerSeries (Fin r) R :=
  MvPowerSeries.invOfUnit (1 - f) 1

open Classical in
/-- The formal series whose symmetrization is F_C, without the monomial x^b:
∏_l (1 - q t z_l)⁻¹ ∏_(i<j) (1 - q t x_i/x_j) / ((1 - q x_i/x_j) (1 - t x_i/x_j)),
where l runs over the rows such that C has no lattice point at height l+1. -/
noncomputable def series {R : Type} [CommRing R] (q t : R) {m r : ℕ} (C : MonotoneCurve m (r + 1)) :
    MvPowerSeries (Fin r) R :=
  (∏ l : Fin r, if MeetsHeight C ((l : ℕ) + 1) then 1
      else geom (MvPowerSeries.C (q * t) * MvPowerSeries.X l)) *
    ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
      ((1 - MvPowerSeries.C (q * t) * ratio R i j) *
        geom (MvPowerSeries.C q * ratio R i j) * geom (MvPowerSeries.C t * ratio R i j))

/-- The symmetric function F_C in N variables. The monomial z^k x^b, b the runs of P_C, has the exponent vector
γ = run (P_C + k) (k extended by 0 in the last row), and is replaced by the Schur function s_γ. Only finitely
many k give a nonzero s_γ, so the sum is finite. -/
noncomputable def F (N : ℕ) {R : Type} [CommRing R] (q t : R) {m r : ℕ} (C : MonotoneCurve m (r + 1)) :
    MvPolynomial (Fin N) R :=
  ∑ᶠ k : Fin r →₀ ℕ, MvPolynomial.C (MvPowerSeries.coeff k (series q t C)) *
    schur N R (run fun j =>
      (topPath C j : ℤ) + (Fin.snoc (fun l : Fin r => (k l : ℤ)) 0 : Fin (r + 1) → ℤ) j)

/-- F_C over ℤ[q][t], specialized at t = 1. -/
noncomputable def FAtOne (N : ℕ) {m r : ℕ} (C : MonotoneCurve m (r + 1)) : MvPolynomial (Fin N) ℤ[X] :=
  MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ[X]))
    (F N (Polynomial.C Polynomial.X : ℤ[X][X]) (Polynomial.X : ℤ[X][X]) C)

open Classical in
/-- The partitions of m with at most n parts, as weakly decreasing vectors of length n. -/
noncomputable def partitions (m n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter fun lam =>
    Antitone lam ∧ ∑ i, lam i = m

theorem main : ∀ (m r : ℕ), 0 < m → ∀ C : MonotoneCurve m (r + 1),
    (∀ N : ℕ, FAtOne N C =
      ∑ y ∈ pathsBelow C,
        MvPolynomial.C (Polynomial.X ^ (area m (topPath C) - area m y)) * hPath N ℤ[X] m y) ∧
    (∃ c : (Fin (r + 1) → ℕ) → Polynomial ℕ, ∀ N : ℕ, FAtOne N C =
      ∑ lam ∈ partitions m (r + 1),
        MvPolynomial.C ((c lam).map (Nat.castRingHom ℤ)) * schur N ℤ[X] fun i => (lam i : ℤ)) := by sorry

end OMA.S_arxiv_2307_16794_c2
