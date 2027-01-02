-- corrects: arxiv-1811.00248
import Mathlib

/-!
Hankel determinants for convolution powers of Catalan numbers, https://arxiv.org/abs/1811.00248
(Ying Wang, Guoce Xin).

Question: "We also conjectured a polynomial characterization of these determinants." For the Hankel
determinants H_s of the r-th convolution power of the Catalan numbers (entry (i, j) is
r / (2(i+j)+r) * binomial(2(i+j)+r, i+j)), Conjectures 9 (r = 2t+1) and 10 (r = 2t) say that, up to an
explicit sign, H_{rn+j} and H_{rn+r+1-j} are polynomials in n of degree (j-1)(r-2j), respectively that
H_{tn+j} and H_{tn+t-j+1} are polynomials in n of degree (2j-1)(t-j).

Partial answer: the two conjectures are proved for r = 2, 3, 4, for every n, with the polynomials made explicit.
(1) r = 3: (-1)^n H_{3n+1} = 1 and (-1)^n H_{3n+3} = -1 (degree 0), and moreover H_{3n+2} = 0.
(2) r = 2: H_{n+1} = 1 (degree 0).
(3) r = 4: (-1)^n H_{2n+1} = n + 1 and (-1)^n H_{2n+2} = -(n + 2) (degree 1, the case t = 2, j = 1).
The statement says this both as `represented d`, the form of the conjectures, and as closed formulas.
Nothing is proved for r >= 5. The paper itself reports the conjectures verified for all r <= 31 (Theorem 11), so
these cases are known; the small cases go back to Cigler and to Cigler and Krattenthaler.

The parent used the printed range 1 <= j <= t, in which the two claims for r = 2t contradict each other at j = t when t >= 2;
for r = 2, 3, 4 the range used here is the whole range j <= (t+1)/2 on which the printed degrees are consistent
(observed by omutist in the review comments).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1811_00248_c2

/-- Coefficient of the k-th power of x in the r-th power of the Catalan generating function. -/
def coeff (r k : ℕ) : ℚ := (r : ℚ) / (2 * k + r : ℕ) * (2 * k + r).choose k

/-- The s by s Hankel determinant of the sequence `coeff r`. -/
noncomputable def hankel (r s : ℕ) : ℚ :=
  Matrix.det (Matrix.of fun i j : Fin s => coeff r (i.val + j.val))

/-- `f` is given on all natural numbers by a polynomial of degree exactly `d`. -/
def represented (d : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ P : Polynomial ℚ, P.degree = d ∧ ∀ n : ℕ, P.eval (n : ℚ) = f n

theorem main :
    (represented 0 (fun n => (-1) ^ n * hankel 3 (3 * n + 1)) ∧
      represented 0 (fun n => (-1) ^ n * hankel 3 (3 * n + 3)) ∧
      represented 0 (fun n => hankel 2 (n + 1)) ∧
      represented 1 (fun n => (-1) ^ n * hankel 4 (2 * n + 1)) ∧
      represented 1 (fun n => (-1) ^ n * hankel 4 (2 * n + 2))) ∧
    ∀ n : ℕ,
      hankel 3 (3 * n + 1) = (-1) ^ n ∧ hankel 3 (3 * n + 2) = 0 ∧
      hankel 3 (3 * n + 3) = -(-1) ^ n ∧
      hankel 2 (n + 1) = 1 ∧
      hankel 4 (2 * n + 1) = (-1) ^ n * (n + 1) ∧
      hankel 4 (2 * n + 2) = -(-1) ^ n * (n + 2) := by sorry

end OMA.S_arxiv_1811_00248_c2
