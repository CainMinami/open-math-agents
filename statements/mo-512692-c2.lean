-- corrects: mo-512692
import Mathlib

/-!
# Enumerating genus two in a prescribed isogeny class

Source https://mathoverflow.net/questions/512692

We use the question's equivalent Weil-polynomial formulation. We present genus-two
curves by smooth double covers of the canonical line, in weighted coordinates
Y² + H(X,Z)Y = F(X,Z) of weights (1,1,3) on (X,Z,Y). A change of coordinates acts
linearly on X,Z and by uY + R(X,Z) on Y. This presentation also works in
characteristic two. The two point counts determine the coefficients of
T⁴ + a T³ + b T² + p a T + p² by the zeta function convention.

For this presentation see Howe, Enumerating hyperelliptic curves over finite
fields in quasilinear time (arXiv:2401.15255), and Cardona, Nart and Pujolàs,
Curves of genus two over fields of even characteristic (arXiv:math/0210105).
The answer here is an exhaustive finite algorithm. It uses polynomial gcds on two
charts and exact binary polynomial identities, even over small fields.
The counting formula requires neither a list of isomorphism classes nor a choice
of representatives as input.
-/

namespace OMA.S_mo_512692_c2
noncomputable section

open Polynomial

abbrev Cubic (K : Type) := Fin 4 → K
abbrev Sextic (K : Type) := Fin 7 → K
abbrev Model (K : Type) := Cubic K × Sextic K

variable {K A L : Type} [Field K] [CommRing A] [Algebra K A]

def H (h : Cubic K) (x z : A) : A :=
  let i := algebraMap K A
  i (h 0) * z^3 + i (h 1) * x * z^2 + i (h 2) * x^2 * z + i (h 3) * x^3

def F (f : Sextic K) (x z : A) : A :=
  let i := algebraMap K A
  i (f 0) * z^6 + i (f 1) * x * z^5 + i (f 2) * x^2 * z^4 +
    i (f 3) * x^3 * z^3 + i (f 4) * x^4 * z^2 + i (f 5) * x^5 * z + i (f 6) * x^6

/-- Geometric Jacobian criterion on one chart, including the derivative in Y. -/
def regularChart (h f : K[X]) : Prop :=
  ∀ x y : AlgebraicClosure K, y^2 + aeval x h * y = aeval x f →
    2*y + aeval x h ≠ 0 ∨ aeval x (derivative h) * y ≠ aeval x (derivative f)

def Smooth (M : Model K) : Prop :=
  regularChart (H M.1 (X : K[X]) 1) (F M.2 (X : K[X]) 1) ∧
  regularChart (H M.1 1 (X : K[X])) (F M.2 1 (X : K[X]))

/-- Eliminate Y before enumerating. Both coprimality tests are over K. -/
def chartTest (h f : K[X]) : Prop :=
  IsCoprime (h^2 + 4*f)
    ((derivative f)^2 + h * derivative h * derivative f - f * (derivative h)^2)

def passes (M : Model K) : Prop :=
  chartTest (H M.1 (X : K[X]) 1) (F M.2 (X : K[X]) 1) ∧
  chartTest (H M.1 1 (X : K[X])) (F M.2 1 (X : K[X]))

def identities (M N : Model K) (a b c d u : K) (r : Cubic K) (x z : A) : Prop :=
  let i := algebraMap K A
  let v := i a * x + i b * z
  let w := i c * x + i d * z
  H N.1 v w + 2 * H r x z = i u * H M.1 x z ∧
  F N.2 v w = i u ^ 2 * F M.2 x z + H r x z ^ 2 + H N.1 v w * H r x z

def Isomorphic (M N : Model K) : Prop :=
  ∃ a b c d u : K, a*d - b*c ≠ 0 ∧ u ≠ 0 ∧ ∃ r : Cubic K,
    identities M N a b c d u r (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
      (MvPolynomial.X 1)

open Classical in
def points (L : Type) [Field L] [Fintype L] [Algebra K L] (M : Model K) : ℕ :=
  let n := fun x z : L =>
    (Finset.univ.filter fun y : L => y^2 + H M.1 x z * y = F M.2 x z).card
  (∑ x : L, n x 1) + n 1 0

variable [Fintype K]

def Weil (L : Type) [Field L] [Fintype L] [Algebra K L] (a b : ℤ) (M : Model K) : Prop :=
  let q : ℤ := Fintype.card K
  (points K M : ℤ) = q + 1 + a ∧ (points L M : ℤ) = q^2 + 1 + 2*b - a^2

/-- Frobenius polynomial from the first two point counts by Newton's identities.
Rational coefficients allow exact division by two. -/
def frobeniusPolynomial (L : Type) [Field L] [Fintype L] [Algebra K L] (M : Model K) :
    ℚ[X] :=
  let q : ℚ := Fintype.card K
  let a := (points K M : ℚ) - q - 1
  let b := ((points L M : ℚ) - q^2 - 1 + a^2) / 2
  X^4 + C a * X^3 + C b * X^2 + C (q*a) * X + C (q^2)

def twistProduct (p : ℕ) (t : ℤ) : ℚ[X] :=
  (X^2 - C (t : ℚ)*X + C (p : ℚ)) * (X^2 + C (t : ℚ)*X + C (p : ℚ))

/-- Count the original, unrestricted smooth models modulo base-field isomorphism. -/
def classCount (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    (a b : ℤ) : ℕ :=
  Nat.card (Quot fun M N : {M : Model K // Smooth M ∧ Weil L a b M} =>
    Isomorphic M.val N.val)

variable {p : ℕ} [Fact p.Prime]

/-- In odd characteristic enumerate just the p⁷ sextics. -/
def equations (p : ℕ) [Fact p.Prime] : Finset (Model (ZMod p)) :=
  if p = 2 then Finset.univ else Finset.univ.image (fun f => (0, f))

open Classical in
def smoothList (p : ℕ) [Fact p.Prime] : Finset (Model (ZMod p)) :=
  (equations p).filter passes

open Classical in
def candidates (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Fintype L]
    [Algebra (ZMod p) L] (a b : ℤ) : Finset (Model (ZMod p)) :=
  (equations p).filter fun M => passes M ∧ Weil L a b M

def key (M : Model (ZMod p)) : List ℕ ×ₗ List ℕ :=
  toLex (List.ofFn fun j => (M.1 j).val, List.ofFn fun j => (M.2 j).val)

open Classical in
/-- Keep the lexicographically first coefficient vector in each orbit. -/
def catalogue (s : Finset (Model (ZMod p))) : Finset (Model (ZMod p)) :=
  s.filter fun M => ∀ N ∈ s, Isomorphic M N → key M ≤ key N

open Classical in
/-- Find distinct matches by testing changes of coordinates. -/
def orbitIn (s : Finset (Model K)) (M : Model K) : Finset (Model K) :=
  s.filter fun N => Isomorphic M N

/-- A polynomial recording the two point counts, with each equation weighted
by the reciprocal of its orbit size in the full smooth list. It can be
constructed once for all isogeny classes over a given prime field. -/
def censusPolynomial (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Fintype L]
    [Algebra (ZMod p) L] : ℚ[X][X] :=
  ∑ M ∈ smoothList p, monomial (points (ZMod p) M)
    (monomial (points L M) ((orbitIn (smoothList p) M).card : ℚ)⁻¹)

/-- For every trace, list exactly one equation per class for the product with
the quadratic twist. For arbitrary Weil coefficients give an exact count
(hence a sharp bound), including when the isogeny class has no Jacobian. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Fintype L] [Algebra (ZMod p) L],
    Fintype.card L = p^2 →
    (p = 2 → ∀ M : Model (ZMod p), Smooth M → M.1 ≠ 0) ∧
    (∀ t : ℤ,
      let b := 2 * (p : ℤ) - t^2
      let out := catalogue (candidates p L 0 b)
      (∀ N ∈ out, Smooth N ∧ frobeniusPolynomial L N = twistProduct p t ∧ (p ≠ 2 → N.1 = 0)) ∧
      (∀ M : Model (ZMod p), Smooth M →
        (frobeniusPolynomial L M = twistProduct p t ↔
        ∃! N, N ∈ out ∧ Isomorphic M N))) ∧
    (∀ a b : ℤ,
      let s := candidates p L a b
      classCount (ZMod p) L a b = (catalogue s).card ∧
      (Nonempty {M : Model (ZMod p) // Smooth M ∧ Weil L a b M} →
        (classCount (ZMod p) L a b : ℚ) =
          ((censusPolynomial p L).coeff ((p : ℤ) + 1 + a).toNat).coeff
            ((p : ℤ)^2 + 1 + 2*b - a^2).toNat)) := by sorry

end
end OMA.S_mo_512692_c2
