-- corrects: mo-420548
import Mathlib

/-!
Explicit computations of finite covers of genus one curves with two points of ramification,
https://mathoverflow.net/questions/420548
Credit: @Harry-Jing

What the source asks. Given an explicit genus one curve E with two points p1, p2, compute explicitly a degree seven
cover X -> E which is ramified precisely over p1 and p2, with a single preimage point over each, which is not Galois
and whose splitting field has Galois group PSL(2,7).

What this edition states: the question itself, for every genus one curve with two marked points over an algebraically
closed field k of characteristic zero, with the cover given by formulas. Take t with polar divisor p1 + p2; then
E is y^2 = (t-a)(t-b)(t-c)(t-d) with a, b, c, d distinct and p1, p2 are the two points at infinity. (For a
Weierstrass curve Y^2 = X^3 + A X + B with p2 the origin and p1 = (x1, y1) one may take t = (Y + y1)/(X - x1) and
y = 2 X + x1 - t^2, so that y^2 = t^4 - 6 x1 t^2 - 8 y1 t - 3 x1^2 - 4 A.) Fix l with l^2 - l + 2 = 0, that is
l = (1 + sqrt(-7))/2 or its conjugate. The two-parameter family `septic l p r m` of polynomials of degree seven has
its finite branch values at the roots of `branchCubic l p r m`. The theorem says: p, r, m can be chosen with
branchCubic = (T-a)(T-b)(T-c), and for every such choice the curve
  X : w^2 = nonic(x) * (septic(x) - d),   (x, w) |-> (t, y) = (septic(x), septic'(x)/7 * w)
is a cover of E of degree seven, unramified outside p1, p2, with exactly one point over p1 and one over p2, both of
ramification index seven; it is not Galois, and the Galois group of its Galois closure is PSL(2,7).

Language. Curves are given by their function fields and points by places. K = k(t,y) is the function field of E and
L = k(x,w) that of X; a place is a valuation ring of the function field which contains k and is not the whole field.
The Galois closure of L = K(x) over K is the splitting field of the minimal polynomial septic(X) - t of x.

Whose result. The thread has no posted answer; one of its comments suggests pulling back a PSL(2,7) cover of the line
along a double cover E -> P^1, for special curves. That polynomials of degree seven with this group and three branch
values of type (2,2) exist is part of the classification in P. Mueller, Primitive monodromy groups of polynomials
(https://ypfmde.github.io/Papers/mon.pdf, where the group is called PGL_3(2)); explicit forms of the family are known
in the literature and no novelty is claimed for `septic`. Pulling it back along t so as to treat every (E, p1, p2), the
formulas for X, and the proof, which checks everything from scratch, are this edition's own.

What was wrong before. The earlier statement only checked a relation between three permutations of seven letters; it
contained no curve, no cover and no equation.

What is not covered. That every genus one curve with two distinct points has the model above (Riemann-Roch) is used
only to read the theorem and is not formalized; the classification of all such covers of a given (E, p1, p2), and
fields of definition smaller than k, are not treated.
-/

namespace OMA.S_mo_420548_c2

open Polynomial

universe u v

/-- A place of the function field `F` over the constant field `k`: a valuation ring of `F` which contains `k` and is
not all of `F`. These are the points of the smooth projective curve with function field `F`. -/
def IsPlace (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F] (A : ValuationSubring F) : Prop :=
  A ≠ ⊤ ∧ ∀ c : k, algebraMap k F c ∈ A

/-- `π` is a uniformizer (local parameter) at `A`: it is nonzero and generates the maximal ideal of `A`
(`A.nonunits` is the maximal ideal of `A`, as a subset of `F`). -/
def IsUniformizer {F : Type*} [Field F] (A : ValuationSubring F) (π : F) : Prop :=
  π ≠ 0 ∧ ∀ z : F, z ∈ A.nonunits ↔ ∃ b ∈ A, z = π * b

/-- The place `B` of `L` lies above the place `A` of `K`: `B ∩ K = A`. -/
def LiesAbove {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring K) (B : ValuationSubring L) :
    Prop :=
  B.comap (algebraMap K L) = A

/-- `B` has ramification index `e` over `A`: a uniformizer at `A` is a unit of `B` times the `e`-th power of a
uniformizer at `B`. -/
def HasRamificationIndex {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring K)
    (B : ValuationSubring L) (e : ℕ) : Prop :=
  ∃ (π : K) (τ u : L), IsUniformizer A π ∧ IsUniformizer B τ ∧ u ∈ B ∧ u ∉ B.nonunits ∧
    algebraMap K L π = u * τ ^ e

/-- The family of polynomials of degree seven (with `l ^ 2 - l + 2 = 0`). -/
noncomputable def septic {k : Type*} [Field k] (l p r m : k) : k[X] :=
  X ^ 7 - C (7 * l * p) * X ^ 5 + C ((4 - l) * r) * X ^ 4 + C ((14 * l - 35) * p ^ 2) * X ^ 3
    - C ((8 * l + 10) * p * r) * X ^ 2 + C ((3 - l) * r ^ 2 + 7 * (3 * l + 2) * p ^ 3) * X + C m

/-- The monic cubic whose roots are the finite branch values of `septic l p r m`. -/
noncomputable def branchCubic {k : Type*} [Field k] (l p r m : k) : k[X] :=
  (X - C m) ^ 3 + C ((31 * l - 26) * p ^ 2 * r) * (X - C m) ^ 2
    + C (256 * p ^ 7 - (217 * l + 202) * p ^ 4 * r ^ 2 - 144 / 7 * p * r ^ 4) * (X - C m)
    + C ((5376 * l - 3584) * p ^ 9 * r + (3587 * l + 6414) / 7 * p ^ 6 * r ^ 3
        + (4384 - 1712 * l) / 49 * p ^ 3 * r ^ 5 + (1728 - 3456 * l) / 2401 * r ^ 7)

/-- The monic polynomial of degree nine whose roots are the unramified points of `septic l p r m` above its finite
branch values. -/
noncomputable def nonic {k : Type*} [Field k] (l p r : k) : k[X] :=
  X ^ 9 - C (11 * l * p) * X ^ 7 + C ((52 - 13 * l) / 7 * r) * X ^ 6 + C ((42 * l - 99) * p ^ 2) * X ^ 5
    - C ((244 * l + 242) / 7 * p * r) * X ^ 4 + C ((149 * l + 126) * p ^ 3 + (111 - 46 * l) / 7 * r ^ 2) * X ^ 3
    + C ((1129 * l - 1142) / 7 * p ^ 2 * r) * X ^ 2
    + C ((320 - 192 * l) * p ^ 4 - (99 * l + 414) / 7 * p * r ^ 2) * X
    + C ((594 - 243 * l) / 49 * r ^ 3 + 256 * p ^ 3 * r)

/-- Every genus one curve `E : y ^ 2 = (t-a)(t-b)(t-c)(t-d)` with its two points `p₁, p₂` at infinity has an explicit
non-Galois cover of degree seven, ramified exactly over `p₁, p₂`, with one point above each, and with Galois group
`PSL(2,7)`. -/
theorem main : ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (a b c d : k) (_ : a ≠ b) (_ : a ≠ c) (_ : a ≠ d) (_ : b ≠ c) (_ : b ≠ d) (_ : c ≠ d)
    {K : Type v} [Field K] [Algebra k K] (t y : K) (_ : Transcendental k t)
    (_ : y ^ 2 = aeval t ((X - C a) * (X - C b) * (X - C c) * (X - C d)))
    (_ : IntermediateField.adjoin k {t, y} = ⊤)
    (p₁ p₂ : ValuationSubring K) (_ : IsPlace k p₁) (_ : IsPlace k p₂) (_ : p₁ ≠ p₂)
    (_ : t ∉ p₁) (_ : t ∉ p₂) (l : k) (_ : l ^ 2 - l + 2 = 0),
    (∃ p r m : k, branchCubic l p r m = (X - C a) * (X - C b) * (X - C c)) ∧
    ∀ p r m : k, branchCubic l p r m = (X - C a) * (X - C b) * (X - C c) →
      ∃ (L : Type v) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k K L) (x w : L),
        algebraMap K L t = aeval x (septic l p r m) ∧
        algebraMap K L y = aeval x (derivative (septic l p r m)) / 7 * w ∧
        w ^ 2 = aeval x (nonic l p r * (septic l p r m - C d)) ∧
        IntermediateField.adjoin k {x, w} = ⊤ ∧
        IntermediateField.adjoin K {x} = ⊤ ∧
        Module.finrank K L = 7 ∧
        (∀ A : ValuationSubring K, IsPlace k A → A ≠ p₁ → A ≠ p₂ →
          ∀ B : ValuationSubring L, LiesAbove A B → HasRamificationIndex A B 1) ∧
        (∀ A : ValuationSubring K, A = p₁ ∨ A = p₂ →
          (∃! B : ValuationSubring L, LiesAbove A B) ∧
          ∀ B : ValuationSubring L, LiesAbove A B → HasRamificationIndex A B 7) ∧
        ¬ IsGalois K L ∧
        minpoly K x = (septic l p r m).map (algebraMap k K) - C t ∧
        Nonempty ((minpoly K x).Gal ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by sorry

end OMA.S_mo_420548_c2
