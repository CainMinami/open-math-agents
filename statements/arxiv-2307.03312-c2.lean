-- corrects: arxiv-2307.03312
import Mathlib

/-!
Reconstruction of anisotropic stiffness tensors from partial data around one polarization, generic reconstruction of
a stiffness tensor from its slowness polynomial, https://arxiv.org/abs/2307.03312
Credit: @Harry-Jing

The source (Maarten V. de Hoop, Joonas Ilmavirta, Matti Lassas, Anthony Varilly-Alvarado) asks whether the slowness
polynomial `P_a(p) = det (Γ(p) - I)` determines the stiffness tensor `a`, for a generic tensor `a` of a given symmetry
type, and if not, how many tensors (anomalous companions) share it.

This edition is a PARTIAL ANSWER: it states the whole of the paper's theorem Generic Reconstruction (all three parts),
which is the part of this question that the paper settles:
(1) in dimension 2 a generic stiffness tensor is the only one with its slowness polynomial;
(2) in dimension 3 a generic orthorhombic tensor shares its slowness polynomial with exactly 4 orthorhombic tensors,
itself included (three anomalous companions);
(3) in dimension 3 a generic monoclinic tensor shares its slowness polynomial with exactly 2 monoclinic tensors,
itself included (one anomalous companion).

NOT covered: the paper's conjecture that in dimension 3 a generic tensor with no symmetry assumption (triclinic) is
determined by its slowness polynomial. It is open in the paper and is not claimed here. In parts (2) and (3), as in
the paper, companions are counted inside the same symmetry class, and positivity of the tensors is not required.

The earlier statement was only the expansion of one 2 by 2 determinant into the nine terms of the slowness polynomial; it
said nothing about determining the tensor from the polynomial.

Conventions: coordinates are indexed by `Fin n`, so the paper's indices 1, 2, 3 are 0, 1, 2 here. A tensor is a function
of four indices, and the stiffness tensors are the real tensors with the paper's symmetries. The slowness polynomial is an
element of the polynomial ring in `n` variables over the reals. Generic has the paper's meaning, that of algebraic
geometry: outside the zero set of a polynomial in the tensor entries which does not vanish identically on the space
of tensors considered.
-/

namespace OMA.S_arxiv_2307_03312_c2

/-- Real tensors with four indices in dimension `n`. -/
abbrev Tensor (n : ℕ) : Type := Fin n → Fin n → Fin n → Fin n → ℝ

/-- The set `E(n)` of stiffness tensors: `a i j k l = a j i k l = a k l i j` for all indices. -/
def stiffness (n : ℕ) : Set (Tensor n) :=
  {a | ∀ i j k l, a i j k l = a j i k l ∧ a i j k l = a k l i j}

/-- Monoclinic stiffness tensors in dimension 3: the entries with (one-based) indices 1123, 1112, 2223, 2212, 3323,
3312, 2313 and 1312 vanish. -/
def monoclinic : Set (Tensor 3) :=
  {a | a ∈ stiffness 3 ∧ a 0 0 1 2 = 0 ∧ a 0 0 0 1 = 0 ∧ a 1 1 1 2 = 0 ∧ a 1 1 0 1 = 0 ∧
    a 2 2 1 2 = 0 ∧ a 2 2 0 1 = 0 ∧ a 1 2 0 2 = 0 ∧ a 0 2 0 1 = 0}

/-- Orthorhombic stiffness tensors in dimension 3: the monoclinic ones whose entries with (one-based) indices 1113, 2213,
3313 and 2312 vanish as well. -/
def orthorhombic : Set (Tensor 3) :=
  {a | a ∈ monoclinic ∧ a 0 0 0 2 = 0 ∧ a 1 1 0 2 = 0 ∧ a 2 2 0 2 = 0 ∧ a 1 2 0 1 = 0}

/-- The Christoffel matrix of `a`, with entries `Γ i l = ∑ j k, a i j k l * p j * p k`, as a matrix of polynomials in the
slowness vector `p`. -/
noncomputable def christoffel {n : ℕ} (a : Tensor n) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of fun i l => ∑ j, ∑ k, MvPolynomial.C (a i j k l) * MvPolynomial.X j * MvPolynomial.X k

/-- The slowness polynomial `P_a(p) = det (Γ(p) - I)` of `a`. -/
noncomputable def slownessPoly {n : ℕ} (a : Tensor n) : MvPolynomial (Fin n) ℝ :=
  (christoffel a - 1).det

/-- The value at the tensor `a` of a polynomial `D` in the tensor entries. -/
noncomputable def evalAt {n : ℕ} (D : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ) (a : Tensor n) : ℝ :=
  MvPolynomial.eval (fun x => a x.1 x.2.1 x.2.2.1 x.2.2.2) D

/-- The map `a ↦ slownessPoly a`, restricted to the set `S` of tensors, is generically `m`-to-1: there is a polynomial
`D` in the tensor entries, not vanishing identically on `S`, such that for every `a` in `S` with `D a ≠ 0` exactly `m`
tensors in `S` (one of them is `a`) have the same slowness polynomial as `a`. -/
def GenericallyToOne {n : ℕ} (S : Set (Tensor n)) (m : ℕ) : Prop :=
  ∃ D : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ,
    (∃ a ∈ S, evalAt D a ≠ 0) ∧
    ∀ a ∈ S, evalAt D a ≠ 0 → {b | b ∈ S ∧ slownessPoly b = slownessPoly a}.encard = m

theorem main :
    (∃ D : MvPolynomial (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ,
      (∃ a ∈ stiffness 2, evalAt D a ≠ 0) ∧
      ∀ a ∈ stiffness 2, evalAt D a ≠ 0 →
        ∀ b ∈ stiffness 2, slownessPoly b = slownessPoly a → b = a) ∧
    GenericallyToOne orthorhombic 4 ∧
    GenericallyToOne monoclinic 2 := by sorry

end OMA.S_arxiv_2307_03312_c2
