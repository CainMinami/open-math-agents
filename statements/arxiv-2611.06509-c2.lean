-- corrects: arxiv-2611.06509
import Mathlib

/-!
Uniform localization and boundary corrections for two-node quiver Coulomb branches,
https://arxiv.org/abs/2611.06509 (Xiaomin Tang)
Credit: @Harry-Jing

What the source asks. The paper poses two questions: when saturation produces a simple intermediate
extension, and which algebraic conditions characterize its normalized localization, a
rank-two difference operator `∑ B R S · U (R, S)`. The algebraic conditions it tests are: Weyl covariance and bar
invariance of the symmetric coefficients (A1), strict positive order in `u` of the lower coefficients
(A2), and simple even-root poles with paired residues (A3).

What this edition states (a PARTIAL answer, to the second question only). For every number `m ≥ 1`
of matter columns:
(1) on the orbit-closure support of `(r, s)` with `r ≥ s ≥ -2`, the conditions A1, A2, A3 and the top
symmetric coefficient determine the whole operator, so there is at most one such operator;
(2) on the support of `(-1, -3)` they do not: there is a nonzero operator, even with no poles
at all, which satisfies A1, A2, A3 with top coefficient zero, exactly as the zero operator does.

Whose result. For `s = -1`, that is for every first-strip support `(N - 1, -1)`, part (1) is the
residue-class form of the triangular uniqueness corollary in the section on triangular characterization of the
paper (it is also the uniqueness clause of its second main theorem). Part (2) is the pole-free
counterexample announced in the abstract and given in Remark 7.5, for `m = 4` in the paper. The
range `s ≥ -2` in (1) in place of `s = -1` (it then contains the boundary support `(2, -2)` of the third
main theorem), and all `m ≥ 1` in (2), are small extensions made here by the same arguments.

What the earlier statement got wrong. It only computed the bar symmetry and the leading term of the one
rational coefficient of Remark 7.5; no operator, no residue condition, no support and no uniqueness
claim appeared in it.

NOT covered. The geometric half of the paper (coherent sheaves, intermediate extensions, the correction
on `(2, -2)`), the existence of an operator with a prescribed top coefficient (which the paper leaves
open on general deeper mixed-sign supports), and uniqueness inside the actual integral Coulomb image on
arbitrary supports, which uses more than A1, A2, A3.

Conventions. The characters `u, a, b, x_1, ..., x_m` are independent variables over the integers and
all coefficients are rational functions of them. An operator is its family of
coefficients `B R S`, indexed by all pairs of integers and zero off the support. The factor `J` is the
global one that the paper writes for `m = 4`, with the common component unit removed, taken with `m` columns; on
the first strip it is the one that the paper writes for every `m`. Symmetric coefficients are read at dominant
labels `R ≥ S`; the other labels are given by Weyl covariance.
-/

namespace OMA.S_arxiv_2611_06509_c2

/-- Index set of the characters: `none` is the loop character `u`, `some (inl 0)` and `some (inl 1)`
are the two target characters `a` and `b`, and `some (inr v)` is the source character `x v`. -/
abbrev Idx (m : ℕ) : Type := Option (Fin 2 ⊕ Fin m)

/-- Integral polynomials in all the characters. -/
abbrev Poly (m : ℕ) : Type := MvPolynomial (Idx m) ℤ

/-- Rational functions in all the characters. -/
abbrev Rat (m : ℕ) : Type := FractionRing (Poly m)

/-- A character, as a rational function. -/
noncomputable def gen {m : ℕ} (i : Idx m) : Rat m := algebraMap (Poly m) (Rat m) (MvPolynomial.X i)

/-- The loop-rotation character `u`. -/
noncomputable def u {m : ℕ} : Rat m := gen none

/-- The first target character `a`. -/
noncomputable def a {m : ℕ} : Rat m := gen (some (Sum.inl 0))

/-- The second target character `b`. -/
noncomputable def b {m : ℕ} : Rat m := gen (some (Sum.inl 1))

/-- The source characters `x v`, one for each matter column. -/
noncomputable def x {m : ℕ} (v : Fin m) : Rat m := gen (some (Sum.inr v))

/-- The integral Laurent polynomial ring in all the characters `u, a, b, x v`, inside the field of
rational functions. -/
noncomputable def Laurent (m : ℕ) : Subalgebra ℤ (Rat m) :=
  Algebra.adjoin ℤ (Set.range gen ∪ Set.range fun i => (gen i)⁻¹)

/-- The point with `u`, `a`, `b` replaced by `p`, `q`, `r`, and every `x v` kept. -/
noncomputable def point {m : ℕ} (p q r : Rat m) : Idx m → Rat m
  | none => p
  | some (Sum.inl i) => if i = 0 then q else r
  | some (Sum.inr v) => x v

/-- The value `f(p, q, r, x)` of the rational function `f(u, a, b, x)`: substitute in the numerator and in the
denominator of its reduced form. -/
noncomputable def subst {m : ℕ} (p q r : Rat m) (f : Rat m) : Rat m :=
  MvPolynomial.aeval (point p q r) (IsFractionRing.num (Poly m) f) /
    MvPolynomial.aeval (point p q r) (IsFractionRing.den (Poly m) f : Poly m)

/-- The bar involution: `u` goes to `u⁻¹`, all other characters are fixed. -/
noncomputable def bar {m : ℕ} (f : Rat m) : Rat m := subst u⁻¹ a b f

/-- The Weyl involution of the target torus: exchange `a` and `b`. -/
noncomputable def swap {m : ℕ} (f : Rat m) : Rat m := subst u b a f

/-- The substitution `f(u ^ i * a, u ^ j * b)`. -/
noncomputable def shift {m : ℕ} (i j : ℤ) (f : Rat m) : Rat m := subst u (u ^ i * a) (u ^ j * b) f

/-- The even-root binomial `1 - u ^ (-2h) * b / a`, which vanishes on the wall `b = u ^ (2h) * a`. -/
noncomputable def root {m : ℕ} (h : ℤ) : Rat m := 1 - u ^ (-(2 * h)) * b / a

/-- The residue at the wall `b = u ^ (2h) * a`: the restriction of `(1 - u ^ (-2h) * b / a) * B` to that wall. -/
noncomputable def residue {m : ℕ} (h : ℤ) (B : Rat m) : Rat m :=
  subst u a (u ^ (2 * h) * a) (root h * B)

/-- The orbit denominator `V_h = ∏_{l < h} (1 - u ^ (-2l) * b / a)`. -/
noncomputable def V {m : ℕ} (h : ℕ) : Rat m := ∏ l ∈ Finset.range h, root (l : ℤ)

/-- The matter factor `P_d(Z) = ∏_v ∏_{l = 1}^{d} (1 + u ^ (-(2l - 1)) * Z / x v)`. -/
noncomputable def P {m : ℕ} (d : ℕ) (Z : Rat m) : Rat m :=
  ∏ v : Fin m, ∏ l ∈ Finset.range d, (1 + u ^ (-(2 * (l : ℤ) + 1)) * Z / x v)

/-- The normalizing factor `J_{R,S} = (-u) ^ (-S) P_{max(-R,0)}(a) P_{max(-S,0)}(b) / V_{R-S}`, for `R ≥ S`. -/
noncomputable def J {m : ℕ} (R S : ℤ) : Rat m :=
  (-u) ^ (-S) * P (-R).toNat a * P (-S).toNat b / V (R - S).toNat

/-- The symmetric coefficient `f_{R,S}` at a dominant label `R ≥ S`, defined by
`B_{R,S}(a, b) = J_{R,S}(a, b) * f_{R,S}(u ^ R * a, u ^ S * b)`. -/
noncomputable def symCoeff {m : ℕ} (B : ℤ → ℤ → Rat m) (R S : ℤ) : Rat m :=
  shift (-R) (-S) (B R S / J R S)

/-- Strictly positive order at `u = 0`: `f = u * n / d` with polynomials `n, d` such that `d` is not
divisible by `u`. This says that the expansion of `f` at `u = 0`, over the fraction field of the other
characters, is `O(u)`. -/
def PosOrder {m : ℕ} (f : Rat m) : Prop :=
  ∃ n d : Poly m, ¬ (MvPolynomial.X none ∣ d) ∧
    f = u * algebraMap (Poly m) (Rat m) n / algebraMap (Poly m) (Rat m) d

/-- The residue class on the closure of the orbit of `(r, s)`: Weyl-covariant operators
`∑ B R S · U (R, S)` supported on the labels of that closure, whose coefficients are integral Laurent polynomials up
to simple poles at even-root binomials, with cancelling residues at the paired labels `(R, S)` and
`(S + h, R - h)` of every wall `b = u ^ (2h) * a`. -/
structure ResidueClass {m : ℕ} (r s : ℤ) (B : ℤ → ℤ → Rat m) : Prop where
  /-- Only labels of the closure occur: same determinant, and dominated by `(r, s)`. -/
  support : ∀ R S, B R S ≠ 0 → R + S = r + s ∧ R ≤ r ∧ S ≤ r
  /-- Weyl covariance. -/
  weyl : ∀ R S, B S R = swap (B R S)
  /-- At most simple poles, all at even-root binomials, and integral Laurent numerators. -/
  simplePoles : ∀ R S, ∃ H : Finset ℤ, B R S * ∏ h ∈ H, root h ∈ Laurent m
  /-- The paired residue identities. -/
  paired : ∀ R S h, residue h (B R S) + residue h (B (S + h) (R - h)) = 0

/-- The triangular lifts of the top symmetric coefficient `p` on the closure of the orbit of `(r, s)`:
operators of the residue class with `f_{r,s} = p`, all of whose strictly lower symmetric coefficients are fixed by the
bar involution and have strictly positive order in `u`. -/
def lifts (m : ℕ) (r s : ℤ) (p : Rat m) : Set (ℤ → ℤ → Rat m) :=
  {B | ResidueClass r s B ∧ symCoeff B r s = p ∧
    ∀ R S, S ≤ R → R < r → bar (symCoeff B R S) = symCoeff B R S ∧ PosOrder (symCoeff B R S)}

/-- The residue tests and the top coefficient determine the operator on every support `(r, s)` with
`s ≥ -2`, and do not determine it on the support `(-1, -3)`, where a nonzero operator without poles has the same
top coefficient zero as the zero operator. -/
theorem main : ∀ m : ℕ, 1 ≤ m →
    (∀ r s : ℤ, s ≤ r → -2 ≤ s → ∀ p : Rat m, (lifts m r s p).Subsingleton) ∧
    ((0 : ℤ → ℤ → Rat m) ∈ lifts m (-1) (-3) 0 ∧
      ∃ B ∈ lifts m (-1) (-3) 0, B ≠ 0 ∧ ∀ R S, B R S ∈ Laurent m) := by sorry

end OMA.S_arxiv_2611_06509_c2
