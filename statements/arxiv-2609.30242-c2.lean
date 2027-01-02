-- corrects: arxiv-2609.30242
import Mathlib

/-!
A Peterson program for general Schubert varieties and mirror symmetry, https://arxiv.org/abs/2609.30242
Credit: @Harry-Jing

What the source asks. Li, Rietsch and Yang attach to a Schubert variety `X_{w,P}` a generalised Peterson variety
`Y_{w,P}` (Definition 6.1) and conjecture that, when `X_{w,P}` is smooth Fano, the coordinate ring of
`Y_{w,P}` is the small quantum cohomology ring of `X_{w,P}` localised at the quantum parameters.

What this edition states. This is a PARTIAL ANSWER: the case which the paper itself settles in Section 12
(Proposition 12.5 and part (1) of Theorem 12.9), namely the smooth Schubert divisor
`X_{w,B}`, `w = w_0 s_{n-1}`, in the complete flag variety of `ℂ^n`, for every `n ≥ 3`. The result is due to
Changzheng Li, Konstanze Rietsch and Mingzhi Yang. The coordinate ring of `Y_{w,B}` is identified through its functor
of points: the localised quantum cohomology ring carries a matrix `U` such that, for every commutative `ℂ`-algebra
`R`, the map `f ↦ f(U)` is a bijection from the `ℂ`-algebra homomorphisms from that ring to `R` onto the `R`-points of
`Y_{w,B}`. By the Yoneda lemma this says exactly that the (possibly non-reduced) scheme `Y_{w,B}` is the spectrum of
the localised quantum cohomology ring. As in the paper, the entry `U_{i,i+1}` is the class of `x_1 + ... + x_i`, and
the coordinates of the torus over which `Y_{w,B}` lies are `q_1, ..., q_{n-2}` and `q_{n-2} q_{n-1}` (they are the
negatives of entries of `U F U⁻¹`, because the root vectors chosen in the paper are here `-E_{j,i}`).

How quantum cohomology enters. As in the paper, through the presentation of Li, Song, Xiong and Yang
(https://arxiv.org/abs/2509.17857) that it recalls as Proposition 12.3: the small quantum cohomology ring of `X_{w,B}` is
`ℂ[x_1,...,x_n,q_1,...,q_{n-1}] / (Ê_1, ..., Ê_{n-1}, E)`, where the `Ê_i` are the coefficients of `det (1 + λ M)` for
the matrix `M` of the divisor and `E` is the top quantum elementary symmetric polynomial in `n-1` variables. That this
presentation computes the Gromov-Witten ring is cited by the paper from elsewhere, and is not stated or proved here.

What the earlier statement got wrong. It stated only the auxiliary Claim 12.6 (one element of a quotient ring is
a unit), with neither the generalised Peterson variety nor the quantum cohomology ring in it.

What is NOT covered. The conjecture for other smooth Fano Schubert varieties (open in general), the second conjecture
on the partial compactification and the full quantum cohomology ring, the description of `Y_{w,B}` as the critical
locus of the superpotential, and the Gromov-Witten side of the presentation.

Conventions. Rows, columns and variables are numbered from `0`, so `x_i` and `q_i` of the paper are `x (i-1)` and
`q (i-1)` here. `G = PGL_n`, `B_-` is the lower triangular Borel subgroup, `U_+` the upper unitriangular matrices. The
dual of the Lie algebra is identified with matrices by the trace form, so that the value of `M` on the root space of
`-(ε_i - ε_j)` is a multiple of the entry `M i j` by a unit, and the coadjoint action is conjugation. The generalised
Peterson variety is defined for every `w` in the symmetric group (with `P = B`), and then specialised. The `R`-points
of the cell `B_- w⁻¹ B_-` are the products of `R`-points, since `U_-(w) × B_- → B_- w⁻¹ B_-` is an isomorphism of
schemes (Section 2 of the paper).
-/

namespace OMA.S_arxiv_2609_30242_c2

open Polynomial

/-- A finite vector extended by zero to a sequence indexed by the natural numbers. -/
def extend {R : Type*} [Zero R] {k : ℕ} (v : Fin k → R) (i : ℕ) : R :=
  if h : i < k then v ⟨i, h⟩ else 0

/-- The `k × k` tridiagonal matrix of the flag variety: `x` on the diagonal, `1` below it, `-q` above it. -/
def flagMatrix {R : Type*} [CommRing R] (k : ℕ) (x q : ℕ → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j =>
    if i.val = j.val then x i.val
    else if i.val = j.val + 1 then 1
    else if j.val = i.val + 1 then -q i.val
    else 0

/-- The `n × n` matrix of the Schubert divisor (equation (12.1) of the paper). It differs from the matrix of
the flag variety only in the last column, whose entries (in the numbering of the paper) in the rows `n-2`, `n-1`, `n`
are `-q_{n-2} q_{n-1}`, `x_{n-1} q_{n-1}`, `x_n`. -/
def divisorMatrix {R : Type*} [CommRing R] (n : ℕ) (x q : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i.val = j.val then x i.val
    else if i.val = j.val + 1 then 1
    else if j.val = i.val + 1 then (if j.val + 1 = n then x i.val * q i.val else -q i.val)
    else if j.val = i.val + 2 ∧ j.val + 1 = n then -(q i.val * q (i.val + 1))
    else 0

/-- The coefficient of `λ^i` in `det (1 + λ M)`. -/
noncomputable def detCoeff {R : Type*} [CommRing R] {k : ℕ} (M : Matrix (Fin k) (Fin k) R) (i : ℕ) : R :=
  (Matrix.det (1 + (X : R[X]) • M.map C)).coeff i

/-- The polynomial ring `ℂ[x_1,...,x_n,q_1,...,q_{n-1}]`. -/
abbrev PolyRing (n : ℕ) := MvPolynomial (Fin n ⊕ Fin (n - 1)) ℂ

/-- The variables `x`. -/
noncomputable def xVar (n : ℕ) : ℕ → PolyRing n := extend fun i => MvPolynomial.X (Sum.inl i)

/-- The variables `q`. -/
noncomputable def qVar (n : ℕ) : ℕ → PolyRing n := extend fun i => MvPolynomial.X (Sum.inr i)

/-- The ideal generated by `Ê_1, ..., Ê_{n-1}` (coefficients for the matrix of the divisor) and by the quantum
elementary symmetric polynomial of degree `n-1` in `n-1` variables. -/
noncomputable def relations (n : ℕ) : Ideal (PolyRing n) :=
  Ideal.span ({f | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n - 1 ∧ f = detCoeff (divisorMatrix n (xVar n) (qVar n)) i} ∪
    {detCoeff (flagMatrix (n - 1) (xVar n) (qVar n)) (n - 1)})

/-- The small quantum cohomology ring of the Schubert divisor, in the presentation of Li, Song, Xiong and
Yang. -/
abbrev QH (n : ℕ) := PolyRing n ⧸ relations n

/-- The localisation of the quantum cohomology ring at the quantum parameters, `QH[q_1⁻¹,...,q_{n-1}⁻¹]`. -/
abbrev LocalizedQH (n : ℕ) :=
  Localization.Away (∏ i ∈ Finset.range (n - 1), Ideal.Quotient.mk (relations n) (qVar n i))

/-- The class of a polynomial in the localised quantum cohomology ring. -/
noncomputable def cls (n : ℕ) (f : PolyRing n) : LocalizedQH n :=
  algebraMap (QH n) (LocalizedQH n) (Ideal.Quotient.mk (relations n) f)

/-- The principal nilpotent matrix `F`, with `1` in the places just below the diagonal. -/
def principalNilpotent (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- Membership in `U_+`: upper triangular with `1` on the diagonal. -/
def IsUpperUnipotent {n : ℕ} {R : Type*} [CommRing R] (u : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, j < i → u i j = 0) ∧ ∀ i, u i i = 1

/-- Membership in `B_-`: lower triangular with invertible diagonal. -/
def IsLowerBorel {n : ℕ} {R : Type*} [CommRing R] (b : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, i < j → b i j = 0) ∧ ∀ i, IsUnit (b i i)

/-- The permutation matrix of `w`, which sends the basis vector `e_j` to `e_{w j}`. -/
def weylMatrix {n : ℕ} (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = w j then 1 else 0

/-- The root `ε_i - ε_j` lies in the inversion set `R⁺(w)`: it is positive and `w` makes it negative. -/
def IsInversion {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) : Prop := i < j ∧ w j < w i

/-- The root `ε_i - ε_j` lies in `R⁺_{w,B}`: it is an inversion of `w` that is not the sum of two inversions of `w`.
These roots index the Schubert divisors of `X_{w,B}`. -/
def IsIndecomposableInversion {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  IsInversion w i j ∧ ¬ ∃ k, IsInversion w i k ∧ IsInversion w k j

/-- The `R`-points of the generalised Peterson variety `Y_{w,B}` of `X_{w,B}` in type `A`, each point represented by
its unique matrix `u` in `U_+ ∩ B_- w⁻¹ B_-`. The coadjoint translate `u · F = u F u⁻¹`, restricted to `𝔲_-(w)`, has to
lie in the divisor class torus: its coordinates at the indecomposable inversions of `w` are invertible, and those at the
other inversions of `w` vanish. -/
def petersonPoints {n : ℕ} (w : Equiv.Perm (Fin n)) (R : Type*) [CommRing R] : Set (Matrix (Fin n) (Fin n) R) :=
  {u | IsUpperUnipotent u ∧
    (∃ b₁ b₂ : Matrix (Fin n) (Fin n) R, IsLowerBorel b₁ ∧ IsLowerBorel b₂ ∧ u = b₁ * weylMatrix R w⁻¹ * b₂) ∧
    (∀ i j, IsIndecomposableInversion w i j → IsUnit ((u * principalNilpotent n R * u⁻¹) i j)) ∧
    (∀ i j, IsInversion w i j → ¬ IsIndecomposableInversion w i j →
      (u * principalNilpotent n R * u⁻¹) i j = 0)}

/-- The permutation `w_0 s_{n-1}` of the smooth Schubert divisor: first exchange the last two indices, then reverse
the order. -/
def divisorPerm (n : ℕ) (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Fin.revPerm * Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩

/-- For every `n ≥ 3`, the localised quantum cohomology ring of the smooth Schubert divisor `X_{w,B}`,
`w = w_0 s_{n-1}`, represents the generalised Peterson variety `Y_{w,B}`, by a universal point `U` with
`U_{i,i+1} = x_1 + ... + x_i` and with torus coordinates `q_1, ..., q_{n-2}, q_{n-2} q_{n-1}`. -/
theorem main : ∀ (n : ℕ) (hn : 3 ≤ n),
    ∃ U : Matrix (Fin n) (Fin n) (LocalizedQH n),
      (∀ (R : Type) [CommRing R] [Algebra ℂ R],
        Set.BijOn (fun f : LocalizedQH n →ₐ[ℂ] R => U.map f) Set.univ (petersonPoints (divisorPerm n hn) R)) ∧
      (∀ i j : Fin n, j.val = i.val + 1 →
        U i j = ∑ k ∈ Finset.range (i.val + 1), cls n (xVar n k)) ∧
      (∀ i j : Fin n, j.val = i.val + 1 → j.val + 1 < n →
        (U * principalNilpotent n (LocalizedQH n) * U⁻¹) i j = -cls n (qVar n i.val)) ∧
      (∀ i j : Fin n, j.val = i.val + 2 → j.val + 1 = n →
        (U * principalNilpotent n (LocalizedQH n) * U⁻¹) i j =
          -(cls n (qVar n i.val) * cls n (qVar n (i.val + 1)))) := by sorry

end OMA.S_arxiv_2609_30242_c2
