-- corrects: arxiv-2101.08771
import Mathlib

/-!
# Ehrhart-equivalence and equidecomposability: the conjecture for Lawrence prisms, in every dimension

Source: https://arxiv.org/abs/2101.08771 (Fiona Abney-McPeek, Sanket Biswas, Senjuti Dutta, Yongyuan Huang, Deyuan Li, Nancy Xu,
Ehrhart-Equivalence, Equidecomposability, and Unimodular Equivalence of Integral Polytopes, 21 January 2021)
Credit: @pankajarm

## The question
Conjecture 3.2 of the paper: for any n ≥ 1, if P, Q ⊂ ℝ^n are two arbitrary Ehrhart-equivalent integral n-polytopes, then they are
GL_n(ℤ)-equidecomposable into 1/(n-1)!-th unimodular simplices. In other words, ((n-1)!)P and ((n-1)!)Q are GL_n(ℤ)-equidecomposable.
Conjecture 3.3 says the same for (j(n-1)!)P and (j(n-1)!)Q, for all j ≥ 1. The paper says that n = 1, 2, 3 are known (n = 3 is due to Erbe,
Haase and Santos) and that dimensions n ≥ 4 are open.

## What is stated
This is a PARTIAL result: the conjecture is proved, in every dimension n = d + 1 ≥ 1, only for one family of polytopes, the Lawrence
prisms. A Lawrence prism is the convex hull of a unimodular d-simplex v_0, ..., v_d and of the points v_i + h_i e_0 above it, with
integer heights h_i ≥ 0; here it may sit in any position, that is, affine-unimodular images are included. Its total height is
H = h_0 + ... + h_d.
1. Two Lawrence prisms P and Q in the same ℝ^n are Ehrhart-equivalent if and only if their total heights agree.
2. They are Ehrhart-equivalent if and only if they are GL_n(ℤ)-equidecomposable into relatively open simplices each of which is a face of a
   unimodular integral n-simplex. So for this family no fractions 1/(n-1)! are needed.
3. If they are Ehrhart-equivalent, then kP and kQ are GL_n(ℤ)-equidecomposable for every integer k ≥ 1. In particular this holds for k = (n-1)! and
   its multiples, which is the conclusion of both conjectures in their dilated form.
4. The family is not trivial: for all n ≥ 2 and H ≥ 2 it contains two prisms of total height H that are not unimodularly equivalent.

Conventions: equidecomposable is the paper's definition, with relatively open simplices of all dimensions 0, ..., n as pieces; a relatively open
simplex is given by its affinely independent vertex set. In part 3 no condition is put on the pieces. If H = 0 the prism is the base simplex,
which has dimension n - 1 only; such degenerate cases are included and are harmless. The paper asks for full-dimensional polytopes, that is H ≥ 1.

Not covered: all integral polytopes that are not Lawrence prisms, so the conjecture itself stays open for n ≥ 4; also the
subdivision of the pieces of P and Q into 1/(n-1)!-th unimodular simplices, which is the literal first form of the conjecture (part 2 has
unimodular simplices instead, part 3 is the dilated form).

## How it is settled
In barycentric coordinates β_i of the base, the prism is given by β_i ≥ 0 and 0 ≤ x_0 ≤ ∑ h_i β_i. Cut it by the partial sums of a sequence
of H edges in which i occurs h_i times. This gives the base and H layers c < x_0 ≤ c + β_i. An integral shear moves c to 0 and an
exchange of two barycentric coordinates moves i to 0, so each layer is a unimodular image of one and the same half-open
simplex, a union of open faces of the standard unimodular simplex. Hence all prisms with the same H are
decomposed into the same pieces. Conversely equidecomposable sets have equally many lattice points in all dilations (Theorem 2.3 of the paper,
proved here for arbitrary sets), and a prism contains exactly H + n lattice points. For part 4 take heights (H, 0, ..., 0) and
(H - 1, 0, ..., 0, 1): only the first contains H + 1 equally spaced lattice points on a line.

## Earlier work
Lawrence prisms and their unimodular triangulations are well known, and the argument is elementary; it is close to Proposition 3.1 of the
paper on polytopes cut into unimodular simplices: since Lawrence prisms have unimodular triangulations, the implication from Ehrhart-equivalence to
equidecomposability in parts 2 and 3 is in essence a case of that proposition, worked out here with the faces of all dimensions. We know of no place where this case of the conjecture is written down, but it will not
surprise experts. The parent statement for this id has only Proposition 2.6 of the paper (any two unimodular simplices are unimodularly
equivalent), a standard fact that is not the conjecture. This was reported in review issue 164696 by jswiergo and confirmed by hermitokatt and
sturdy4days.
-/

namespace OMA.S_arxiv_2101_08771_c2

open Matrix Pointwise

/-- An affine-unimodular transformation of `ℝ^n`: `x ↦ A x + b` with `A ∈ GL_n(ℤ)` and `b ∈ ℤ^n`. -/
def IsAffineUnimodular {n : ℕ} (U : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, ∃ b : Fin n → ℤ, IsUnit A.det ∧
    ∀ x, U x = A.map (Int.cast : ℤ → ℝ) *ᵥ x + fun r => (b r : ℝ)

/-- Two subsets of `ℝ^n` are unimodularly equivalent if an affine-unimodular transformation maps one onto the other. -/
def UnimodularlyEquivalent {n : ℕ} (P Q : Set (Fin n → ℝ)) : Prop :=
  ∃ U, IsAffineUnimodular U ∧ U '' P = Q

/-- Number of lattice points of the dilation `tP`. -/
noncomputable def latticeCount {n : ℕ} (P : Set (Fin n → ℝ)) (t : ℕ) : ℕ :=
  {z : Fin n → ℤ | (fun r => (z r : ℝ)) ∈ (t : ℝ) • P}.ncard

/-- Ehrhart-equivalence: `tP` and `tQ` have equally many lattice points for every integer `t ≥ 1`. -/
def EhrhartEquivalent {n : ℕ} (P Q : Set (Fin n → ℝ)) : Prop :=
  ∀ t : ℕ, 1 ≤ t → latticeCount P t = latticeCount Q t

/-- The points with a strictly positive convex combination of all points of `F`. If `F` is nonempty and affinely independent
this is the relatively open simplex with vertex set `F` (a point if `F` is a singleton). -/
def relOpen {n : ℕ} (F : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ w : (Fin n → ℝ) → ℝ, (∀ v ∈ F, 0 < w v) ∧ ∑ v ∈ F, w v = 1 ∧ ∑ v ∈ F, w v • v = x}

/-- `F` consists of vertices of one unimodular integral `n`-simplex `conv(s 0, ..., s n)`: the edge vectors
`s j - s 0` have determinant `1` or `-1`, so that the normalized volume is `1`. -/
def IsUnimodularFace {n : ℕ} (F : Finset (Fin n → ℝ)) : Prop :=
  ∃ s : Fin (n + 1) → Fin n → ℤ,
    IsUnit (Matrix.of fun r j : Fin n => s j.succ r - s 0 r).det ∧
    ∀ v ∈ F, ∃ i, v = fun r => (s i r : ℝ)

/-- `GL_n(ℤ)`-equidecomposability: `P` is the disjoint union of relatively open simplices `P_1, ..., P_r`, and `Q` is the
disjoint union of their images under affine-unimodular transformations `U_1, ..., U_r`. Every simplex used
has to satisfy the extra condition `good`. -/
def EquidecomposableInto {n : ℕ} (good : Finset (Fin n → ℝ) → Prop) (P Q : Set (Fin n → ℝ)) : Prop :=
  ∃ (r : ℕ) (F : Fin r → Finset (Fin n → ℝ)) (U : Fin r → (Fin n → ℝ) → (Fin n → ℝ)),
    (∀ i, (F i).Nonempty ∧ AffineIndependent ℝ ((↑) : F i → Fin n → ℝ) ∧ good (F i)) ∧
    (∀ i, IsAffineUnimodular (U i)) ∧
    (⋃ i, relOpen (F i) = P) ∧ Pairwise (fun i j => Disjoint (relOpen (F i)) (relOpen (F j))) ∧
    (⋃ i, U i '' relOpen (F i) = Q) ∧
    Pairwise (fun i j => Disjoint (U i '' relOpen (F i)) (U j '' relOpen (F j)))

/-- `GL_n(ℤ)`-equidecomposability as the paper defines it, with no condition on the simplices. -/
def Equidecomposable {n : ℕ} (P Q : Set (Fin n → ℝ)) : Prop :=
  EquidecomposableInto (fun _ => True) P Q

/-- Vertices of the base simplex in `ℝ^(d+1)`: the origin and the unit vectors `e_1, ..., e_d`. The unit vector `e_0` is the
vertical direction. -/
def baseVertex {d : ℕ} (i : Fin (d + 1)) : Fin (d + 1) → ℝ := if i = 0 then 0 else Pi.single i 1

/-- The standard Lawrence prism with heights `h 0, ..., h d`: the convex hull of the base vertices `v_i` and of the points
`v_i + h_i e_0`. -/
def stdPrism {d : ℕ} (h : Fin (d + 1) → ℕ) : Set (Fin (d + 1) → ℝ) :=
  convexHull ℝ (Set.range baseVertex ∪ Set.range fun i => baseVertex i + Pi.single 0 (h i : ℝ))

/-- `P` is a Lawrence prism of total height `H`, in any position: it is unimodularly equivalent to a standard
Lawrence prism whose heights add up to `H`. -/
def IsLawrencePrism {d : ℕ} (P : Set (Fin (d + 1) → ℝ)) (H : ℕ) : Prop :=
  ∃ h : Fin (d + 1) → ℕ, ∑ i, h i = H ∧ UnimodularlyEquivalent (stdPrism h) P

theorem main :
    (∀ (d H H' : ℕ) (P Q : Set (Fin (d + 1) → ℝ)), IsLawrencePrism P H → IsLawrencePrism Q H' →
      (EhrhartEquivalent P Q ↔ H = H') ∧
      (EhrhartEquivalent P Q ↔ EquidecomposableInto IsUnimodularFace P Q) ∧
      (EhrhartEquivalent P Q → ∀ k : ℕ, 1 ≤ k → Equidecomposable ((k : ℝ) • P) ((k : ℝ) • Q))) ∧
    (∀ d H : ℕ, 1 ≤ d → 2 ≤ H → ∃ P Q : Set (Fin (d + 1) → ℝ),
      IsLawrencePrism P H ∧ IsLawrencePrism Q H ∧ ¬ UnimodularlyEquivalent P Q) := by
  sorry

end OMA.S_arxiv_2101_08771_c2
