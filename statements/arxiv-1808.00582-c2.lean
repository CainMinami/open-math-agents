-- corrects: arxiv-1808.00582
import Mathlib

/-!
The Delta square conjecture, https://arxiv.org/abs/1808.00582
Credit: @Harry-Jing

What the source asks. M. D'Adderio, A. Iraci and A. Vanden Wyngaerd conjecture (generalized Delta
square conjecture, Section 3) that for m ≥ 0 and n > k ≥ 0
  ([n-k]_t / [n]_t) Δ_{h_m} Δ_{e_{n-k}} ω(p_n) = ∑_P q^{dinv(P)} t^{area(P)} x^P,
where P runs over the partially labelled square paths ending east with m zero labels, n nonzero
labels and k decorated rises. The case m = 0 is the Delta square conjecture.

What this edition states: a PARTIAL answer, the unconditional linear relation between these
conjectures that the same paper establishes (announced in its abstract; Theorem 4.8 together with the
theorem and the corollary of Section 8). `SquareConjecture` is the conjecture itself, for given m, n, k,
with both sides defined as in the paper. The theorem says, for all m ≥ 0 and n ≥ 1:
(1) the two sides of the conjecture agree after taking the alternating sum ∑_{k=0}^{n-1} (-t)^k;
(2) hence, if the conjecture holds for all k in {0, …, n-1} except one, it holds for the missing one
(for n = 1 there is no other k, so the conjecture itself holds there, for every m).
Whose result: D'Adderio, Iraci, Vanden Wyngaerd, https://arxiv.org/abs/1808.00582.

NOT covered: the conjecture for an individual k when n ≥ 2 (the theorem does not prove it); nor the
other cases settled in the paper (q = 0, the Schröder case, and m = 0 with k = n-1); nor the same
relation for the generalized Delta conjecture, which is about Dyck paths.

What was wrong before: the earlier statement was only the auxiliary Lemma 4.9 about e_{n-s}[B_μ], with
neither the symmetric function nor the square paths of the conjecture.

Conventions.
* The coefficient field is ℚ(q,t), the fraction field of ℚ[q,t]. The ring Λ of symmetric functions is
  the polynomial ring over it in the power sums p_1, p_2, …; the variable with index i is p_{i+1}.
  Plethysm f[E] replaces p_k by p_k[E].
* A symmetric function is read in N variables x_1, …, x_N by p_k ↦ x_1^k + ⋯ + x_N^k. An identity of
  formal series in x_1, x_2, … is the same identity in N variables for every N, labels being at most N.
* The modified Macdonald polynomials of degree n enter through their standard characterization
  (Macdonald; M. Haiman, Macdonald polynomials and geometry, 1999, where existence and uniqueness are
  proved): a basis of Λ^(n) with two triangularities and a normalization, see `ModifiedMacdonald`.
  The theorem is about any such basis, so about the modified Macdonald polynomials.
* Rows and indices start from 0: the i-th vertical step (i = 0, 1, …) starts at height y = i.
-/

namespace OMA.S_arxiv_1808_00582_c2

open MvPolynomial

/-! ### Symmetric functions -/

section Symmetric

variable {K : Type} [Field K]

/-- The ring `Λ` of symmetric functions over `K`, as the polynomial ring in the power sums: the
variable `X i` is the power sum `p_{i+1}`. -/
abbrev Sym (K : Type) [Field K] : Type := MvPolynomial ℕ K

/-- The homogeneous part `Λ^(n)`, where `p_k` has degree `k`. -/
abbrev SymDeg (K : Type) [Field K] (n : ℕ) : Submodule K (Sym K) :=
  weightedHomogeneousSubmodule K (fun i : ℕ => i + 1) n

/-- The complete homogeneous symmetric functions `h_n`, by Newton's identities
`h_0 = 1` and `n h_n = p_1 h_{n-1} + p_2 h_{n-2} + ⋯ + p_n h_0`. -/
noncomputable def h (K : Type) [Field K] : ℕ → Sym K
  | 0 => 1
  | n + 1 => C ((n + 1 : ℕ) : K)⁻¹ * ∑ i : Fin (n + 1), X (i : ℕ) * h K (n - i)
termination_by n => n
decreasing_by omega

/-- The involution `ω`, `p_k ↦ (-1)^{k-1} p_k`. -/
noncomputable def omega : Sym K →ₐ[K] Sym K := aeval fun i => (-1) ^ i * X i

/-- The elementary symmetric functions `e_n = ω h_n`. -/
noncomputable def e (K : Type) [Field K] (n : ℕ) : Sym K := omega (h K n)

/-- The plethysm `f[X (1 - a)]`, i.e. `p_k ↦ (1 - a^k) p_k`. -/
noncomputable def plethOneSub (a : K) : Sym K →ₐ[K] Sym K :=
  aeval fun i => C (1 - a ^ (i + 1)) * X i

/-- The plethystic evaluation `f[∑_{b ∈ A} b]` at a finite sum of monomials in `q, t`, given as the
list `A` of these monomials: `p_k ↦ ∑_{b ∈ A} b^k`. -/
noncomputable def evalAt (A : List K) : Sym K →ₐ[K] K :=
  aeval fun i => (A.map fun b => b ^ (i + 1)).sum

/-- The symmetric function read in the variables `x_1, …, x_N`: `p_k ↦ x_1^k + ⋯ + x_N^k`. -/
noncomputable def inVars (N : ℕ) : Sym K →ₐ[K] MvPolynomial (Fin N) K :=
  aeval fun i => ∑ j : Fin N, X j ^ (i + 1)

/-- The rows `μ_1 ≥ μ_2 ≥ ⋯` of a partition. -/
def rows {n : ℕ} (μ : n.Partition) : List ℕ := μ.parts.sort (· ≥ ·)

/-- The Schur function `s_μ`, by the Jacobi–Trudi formula `det (h_{μ_i - i + j})`, with `h_k = 0` for
`k < 0`. -/
noncomputable def schur (K : Type) [Field K] {n : ℕ} (μ : n.Partition) : Sym K :=
  (Matrix.of fun i j : Fin (rows μ).length =>
    if (i : ℕ) ≤ (rows μ).get i + j then h K ((rows μ).get i + j - i) else 0).det

/-- The number `μ_1 + ⋯ + μ_i` of cells of `μ` in its first `i` rows. -/
def cellsInRows {n : ℕ} (μ : n.Partition) (i : ℕ) : ℕ := ((rows μ).take i).sum

/-- The number `μ'_1 + ⋯ + μ'_i` of cells of `μ` in its first `i` columns, i.e. in the first `i` rows
of the conjugate partition `μ'`. -/
def cellsInCols {n : ℕ} (μ : n.Partition) (i : ℕ) : ℕ := ((rows μ).map fun r => min r i).sum

/-- The modified Macdonald polynomials `H̃_μ[X; q, t]`, `μ ⊢ n`: the basis of `Λ^(n)` with
* `H̃_μ[X(1-q)]` in the span of the `s_lam` with `lam ≥ μ` in the dominance order;
* `H̃_μ[X(1-t)]` in the span of the `s_lam` with `lam ≥ μ'` in the dominance order;
* `⟨H̃_μ, s_(n)⟩ = 1`, i.e. `H̃_μ[1] = 1` (for `f` of degree `n`, `⟨f, h_n⟩ = f[1]`). -/
structure ModifiedMacdonald (q t : K) (n : ℕ) where
  /-- the family `H̃_μ`, a basis of `Λ^(n)` -/
  basis : Module.Basis n.Partition K (SymDeg K n)
  /-- triangularity of `H̃_μ[X(1-q)]` -/
  triangular_q : ∀ μ, plethOneSub q (basis μ : Sym K) ∈
    Submodule.span K {f | ∃ lam : n.Partition,
      (∀ i, cellsInRows μ i ≤ cellsInRows lam i) ∧ f = schur K lam}
  /-- triangularity of `H̃_μ[X(1-t)]` -/
  triangular_t : ∀ μ, plethOneSub t (basis μ : Sym K) ∈
    Submodule.span K {f | ∃ lam : n.Partition,
      (∀ i, cellsInCols μ i ≤ cellsInRows lam i) ∧ f = schur K lam}
  /-- normalization -/
  normalized : ∀ μ, evalAt [1] (basis μ : Sym K) = 1

/-- The monomials `q^{a'(c)} t^{l'(c)}` over the cells `c` of `μ` (`a'` the co-arm, `l'` the co-leg);
their sum is `B_μ`. -/
def cellWeights (q t : K) {n : ℕ} (μ : n.Partition) : List K :=
  (rows μ).zipIdx.flatMap fun r => (List.range r.1).map fun a => q ^ a * t ^ r.2

/-- The Delta operator `Δ_f` on `Λ^(n)`: `Δ_f H̃_μ = f[B_μ] H̃_μ`. -/
noncomputable def Delta {q t : K} {n : ℕ} (H : ModifiedMacdonald q t n) (f : Sym K) :
    SymDeg K n →ₗ[K] SymDeg K n :=
  H.basis.constr K fun μ => evalAt (cellWeights q t μ) f • H.basis μ

/-- The power sum `p_n`, `n ≥ 1`, with the sign `(-1)^{n-1}`: this is `ω(p_n)`. -/
noncomputable def omegaP (K : Type) [Field K] (n : ℕ) (hn : 0 < n) : SymDeg K n :=
  ⟨omega (X (n - 1)), by
    have h1 : IsWeightedHomogeneous (fun i : ℕ => i + 1) (X (n - 1) : Sym K) n := by
      have := isWeightedHomogeneous_X K (fun i : ℕ => i + 1) (n - 1)
      rwa [show n - 1 + 1 = n by omega] at this
    have h2 : omega (X (n - 1) : Sym K) = ((-1 : K) ^ (n - 1)) • X (n - 1) := by
      simp [omega, smul_eq_C_mul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1⟩

/-- The `t`-integer `[j]_t = 1 + t + ⋯ + t^{j-1}`. -/
def tInt (t : K) (j : ℕ) : K := ∑ i ∈ Finset.range j, t ^ i

/-- The symmetric function side `([n-k]_t / [n]_t) Δ_{h_m} Δ_{e_{n-k}} ω(p_n)`. -/
noncomputable def symSide {q t : K} {n : ℕ} (H : ModifiedMacdonald q t n) (hn : 0 < n) (m k : ℕ) :
    SymDeg K n :=
  (tInt t (n - k) / tInt t n) • Delta H (h K m) (Delta H (e K (n - k)) (omegaP K n hn))

end Symmetric

/-! ### Decorated partially labelled square paths ending east -/

/-- A square path ending east of size `L`, from `(0,0)` to `(L,L)`, by north and east unit steps with
the last step east: `col i` is the abscissa of the `i`-th vertical step, the one from height `i` to
`i + 1`; these abscissas weakly increase, and are less than `L` because the last step is east. Each
vertical step carries a label in `{0, …, N}`, and some vertical steps are decorated. -/
structure PrePath (L N : ℕ) where
  /-- abscissas of the vertical steps -/
  col : Fin L → Fin L
  /-- labels of the vertical steps -/
  label : Fin L → Fin (N + 1)
  /-- the decorated vertical steps -/
  deco : Finset (Fin L)
  deriving DecidableEq, Fintype

namespace PrePath

variable {L N : ℕ} (P : PrePath L N)

/-- The area word: the `i`-th vertical step starts from the diagonal `y = x + a_i`. -/
def a (i : Fin L) : ℤ := (i : ℤ) - (P.col i : ℤ)

/-- The shift `s ≥ 0`: the base diagonal `y = x - s` is the lowest diagonal touched by the path. (The
lowest diagonal is touched at the start of a vertical step, since `a_0 ≤ 0`.) -/
def shift : ℕ := Finset.univ.sup fun i => (-(P.a i)).toNat

/-- The rises: the vertical steps directly preceded by another vertical step, i.e. `a_{i-1} < a_i`. -/
def rises : Finset (Fin L) := {i | ∃ j : Fin L, (j : ℕ) + 1 = i ∧ P.a j < P.a i}

/-- The conditions defining the partially labelled decorated square paths ending east with `m` zero
labels, `n` nonzero labels and `k` decorated rises: the abscissas weakly increase; labels strictly
increase from bottom to top in each column; some vertical step starting from the base diagonal has a
nonzero label; if the path starts with a vertical step, its label is nonzero; the decorated steps are
`k` rises. -/
def IsSquarePath (m n k : ℕ) : Prop :=
  (∀ i j, i ≤ j → P.col i ≤ P.col j) ∧
  (∀ i j, i < j → P.col i = P.col j → P.label i < P.label j) ∧
  (∃ i, P.a i = -(P.shift : ℤ) ∧ P.label i ≠ 0) ∧
  (∀ i : Fin L, (i : ℕ) = 0 → (P.col i : ℕ) = 0 → P.label i ≠ 0) ∧
  (Finset.univ.filter fun i => P.label i = 0).card = m ∧
  (Finset.univ.filter fun i => P.label i ≠ 0).card = n ∧
  P.deco ⊆ P.rises ∧ P.deco.card = k

instance (m n k : ℕ) : Decidable (P.IsSquarePath m n k) := by
  unfold IsSquarePath; infer_instance

/-- The area: the sum of `a_i + s` over the vertical steps that are not decorated rises. -/
def area : ℕ := ∑ i ∈ P.decoᶜ, (P.a i + P.shift).toNat

/-- The dinv: the number of primary inversions (`i < j`, `a_i = a_j`, `l_i < l_j`) and secondary
inversions (`i < j`, `a_i = a_j + 1`, `l_i > l_j`), plus the bonus dinv, the number of vertical steps
with `a_i < 0` and a nonzero label. -/
def dinv : ℕ :=
  (Finset.univ.filter fun p : Fin L × Fin L => p.1 < p.2 ∧
    ((P.a p.1 = P.a p.2 ∧ P.label p.1 < P.label p.2) ∨
      (P.a p.1 = P.a p.2 + 1 ∧ P.label p.2 < P.label p.1))).card +
  (Finset.univ.filter fun i => P.a i < 0 ∧ P.label i ≠ 0).card

/-- The monomial `x^P`, the product of `x_{l_i}` over the nonzero labels `l_i`; the variable `x_{j+1}`
is `X j`. -/
noncomputable def monomial (K : Type) [Field K] : MvPolynomial (Fin N) K :=
  ∏ i, Fin.cases 1 (fun j => X j) (P.label i)

end PrePath

/-- The combinatorial side `∑_P q^{dinv(P)} t^{area(P)} x^P` over the partially labelled decorated
square paths ending east with `m` zero labels, `n` nonzero labels and `k` decorated rises, in the
variables `x_1, …, x_N`. -/
noncomputable def pathSide {K : Type} [Field K] (q t : K) (N m n k : ℕ) : MvPolynomial (Fin N) K :=
  ∑ P : PrePath (m + n) N with P.IsSquarePath m n k,
    C (q ^ P.dinv * t ^ P.area) * P.monomial K

/-- The generalized Delta square conjecture for given `m`, `n`, `k`. -/
def SquareConjecture {K : Type} [Field K] {q t : K} {n : ℕ} (H : ModifiedMacdonald q t n)
    (hn : 0 < n) (m k : ℕ) : Prop :=
  ∀ N : ℕ, inVars N (symSide H hn m k : Sym K) = pathSide q t N m n k

/-- The field `ℚ(q,t)`. -/
abbrev Qqt : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The element `q` of `ℚ(q,t)`. -/
noncomputable def q : Qqt := algebraMap (MvPolynomial (Fin 2) ℚ) Qqt (X 0)

/-- The element `t` of `ℚ(q,t)`. -/
noncomputable def t : Qqt := algebraMap (MvPolynomial (Fin 2) ℚ) Qqt (X 1)

theorem main : ∀ (m n : ℕ) (hn : 0 < n) (H : ModifiedMacdonald q t n),
    (∀ N : ℕ, ∑ k ∈ Finset.range n, C ((-t) ^ k) * inVars N (symSide H hn m k : Sym Qqt) =
      ∑ k ∈ Finset.range n, C ((-t) ^ k) * pathSide q t N m n k) ∧
    (∀ k₀ < n, (∀ k < n, k ≠ k₀ → SquareConjecture H hn m k) → SquareConjecture H hn m k₀) := by
  sorry

end OMA.S_arxiv_1808_00582_c2
