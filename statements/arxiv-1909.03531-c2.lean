-- corrects: arxiv-1909.03531
import Mathlib

/-!
(GL_k x S_n)-modules and nabla of hook-indexed Schur functions, https://arxiv.org/abs/1909.03531
Credit: @Harry-Jing

What the source asks. F. Bergeron attaches to every hook shape `(a | b) = (a+1, 1^b)` of size `n = a+b+1` a module
`M_(a|b)` of polynomials in `k` sets of `n` variables and `n` inert variables `theta_i`, puts
`S_(a|b) = M_(a|b) / M_(a+1|b-1)`, and conjectures (Conjecture 1, Modules) that the coefficient of every Schur
function `s_mu(z)` in the graded Frobenius characteristic of `S_(a|b)`, for two sets of variables, is the coefficient of
`s_mu(z)` in nabla of the normalized Schur function of the hook `(a|b)`.

What this edition states: a PARTIAL ANSWER, not the conjecture. It is the part of Conjecture 1 about the two partitions
`mu = (n)` and `mu = (n-1,1)`, on the side of the modules, for every hook with `a >= 1` and for every number `k >= 1`
of sets of variables (`k = 2` is the case of the conjecture). It is the pair of formulas which the source gives in its
subsection Length conjecture:
  `< S_(a|b), s_(n) > = 0`   and   `< S_(a|b), s_(n-1,1) > = s_b(q_1, ..., q_k)`,
and which the source says are also the values of these two coefficients for nabla of the normalized hook Schur function.
The source obtains them from its (conjectural) skewing identity; here they are proved unconditionally from the definition
of the modules.

Whose result: the formulas are F. Bergeron's, arXiv 1909.03531.

What is NOT covered: the operator nabla does not occur in the formal statement (the values of the two coefficients of
nabla are quoted from the source only in this comment), and nothing is said about the other partitions `mu`, nor about
the hook `(0 | n-1)`. Conjecture 1 itself stays open.

What the earlier statement got wrong: it stated only the elementary derivative of the hook determinant (the identity
which shows that the modules are nested), and nothing about the modules, their characters or the conjecture.

Conventions. The `k` sets of variables are the rows `u : Fin k` of a `k x n` matrix; row `0` is the set `x`. The symmetric
group permutes the columns and the inert variables simultaneously. The multiplicity of an irreducible character in a
graded piece is written as the usual scalar product of characters; the irreducible characters for `(n)` and `(n-1,1)` are
`1` and (number of fixed points) `- 1`. The coefficient of `q^d` in `s_b(q_1, ..., q_k)` is `1` if `|d| = b` and `0`
otherwise. As in the source, the character of `S_(a|b)` is the difference of those of `M_(a|b)` and `M_(a+1|b-1)`, and
`M_(n|-1) = 0`.
-/

namespace OMA.S_arxiv_1909_03531_c2

/-- The variables: `Sum.inl (u, i)` is the variable in row (set) `u` and column `i`; `Sum.inr i` is the inert
variable `theta_i`. -/
abbrev Var (k n : ℕ) : Type := (Fin k × Fin n) ⊕ Fin n

/-- The polynomial ring over the rationals in the `k` sets of `n` variables and the `n` inert variables. -/
abbrev Poly (k n : ℕ) : Type := MvPolynomial (Var k n) ℚ

/-- The determinant `D_(a|b)(x)`, `n = a+b+1`: the first column is `theta_1, ..., theta_n`, the other columns are the
powers `x_i^0, x_i^1, ..., x_i^(n-1)` of the variables of the first set, with the power `x_i^a` omitted. -/
noncomputable def hookDet (k n a : ℕ) [NeZero k] : Poly k n :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    if j.val = 0 then (MvPolynomial.X (Sum.inr i) : Poly k n)
    else MvPolynomial.X (Sum.inl (0, i)) ^ (if j.val ≤ a then j.val - 1 else j.val))

/-- The (higher) polarization operator `E_{uv}^(r) = sum_i v_i (d/du_i)^r` between the rows `u` and `v`. -/
noncomputable def polarization {k n : ℕ} (u v : Fin k) (r : ℕ) (f : Poly k n) : Poly k n :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inl (v, i)) * (MvPolynomial.pderiv (Sum.inl (u, i)))^[r] f

/-- A space of polynomials is closed if it is stable under the partial derivatives with respect to all variables except
the inert ones, and under all the polarization operators `E_{uv}^(r)`, `r >= 1`. -/
def IsClosedSpace {k n : ℕ} (N : Submodule ℚ (Poly k n)) : Prop :=
  (∀ (u : Fin k) (i : Fin n), ∀ f ∈ N, MvPolynomial.pderiv (Sum.inl (u, i)) f ∈ N) ∧
  (∀ (u v : Fin k) (r : ℕ), 1 ≤ r → ∀ f ∈ N, polarization u v r f ∈ N)

/-- The module `M_(a|b)`, `n = a+b+1`, for `k` sets of variables: the smallest closed space which contains the
determinant `D_(a|b)(x)`. By convention it is `0` when `a >= n` (the source sets `M_(n|-1) = 0`). -/
noncomputable def hookModule (k n a : ℕ) [NeZero k] : Submodule ℚ (Poly k n) :=
  if a < n then sInf {N | hookDet k n a ∈ N ∧ IsClosedSpace N} else ⊥

/-- The multidegree of a variable: a variable of row `u` has degree the `u`-th unit vector, the inert variables have
degree `0`. -/
def multidegree {k n : ℕ} : Var k n → (Fin k → ℕ) :=
  Sum.elim (fun p => Pi.single p.1 1) (fun _ => 0)

/-- The homogeneous component of multidegree `d` of the module `M_(a|b)`. -/
noncomputable def hookPiece (k n a : ℕ) [NeZero k] (d : Fin k → ℕ) : Submodule ℚ (Poly k n) :=
  hookModule k n a ⊓ MvPolynomial.weightedHomogeneousSubmodule ℚ multidegree d

/-- The action of a permutation: it permutes the columns of variables, and the inert variables in the same way. -/
noncomputable def act {k n : ℕ} (σ : Equiv.Perm (Fin n)) : Poly k n →ₗ[ℚ] Poly k n :=
  (MvPolynomial.rename (Sum.map (Prod.map id σ) σ)).toLinearMap

open Classical in
/-- The character of the symmetric group on the component of multidegree `d` of `M_(a|b)`: the trace of the action.
(The component is stable under the action: this is the first claim of the theorem, so that the value `0` of the
`else` branch is never used.) -/
noncomputable def charM (k n a : ℕ) [NeZero k] (d : Fin k → ℕ) (σ : Equiv.Perm (Fin n)) : ℚ :=
  if h : ∀ f ∈ hookPiece k n a d, act σ f ∈ hookPiece k n a d then
    LinearMap.trace ℚ (hookPiece k n a d) ((act σ).restrict h)
  else 0

/-- The character of the component of multidegree `d` of `S_(a|b) = M_(a|b) / M_(a+1|b-1)`. -/
noncomputable def charS (k n a : ℕ) [NeZero k] (d : Fin k → ℕ) (σ : Equiv.Perm (Fin n)) : ℚ :=
  charM k n a d σ - charM k n (a + 1) d σ

/-- The scalar product of two characters of the symmetric group on `n` letters. -/
noncomputable def charInner {n : ℕ} (χ ψ : Equiv.Perm (Fin n) → ℚ) : ℚ :=
  (n.factorial : ℚ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), χ σ * ψ σ

/-- The irreducible character of the symmetric group indexed by the partition `(n-1,1)`: the number of fixed points
minus one. -/
def chiStandard {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℚ :=
  ((Finset.univ.filter fun i => σ i = i).card : ℚ) - 1

/-- For every hook `(a|b)` of size `n = a+b+1` with `a >= 1`, every number `k >= 1` of sets of variables and every
multidegree `d`: the graded pieces of the modules are finite dimensional and stable under the symmetric group; the
multiplicity of the irreducible `(n)` in the component of degree `d` of `S_(a|b)` is `0`; and the multiplicity of the
irreducible `(n-1,1)` in it is `1` if `|d| = b` and `0` otherwise, that is, the coefficient of `q^d` in `s_b(q)`. -/
theorem main : ∀ (k n a b : ℕ) [NeZero k], 1 ≤ a → n = a + b + 1 → ∀ d : Fin k → ℕ,
    (∀ (c : ℕ) (σ : Equiv.Perm (Fin n)), ∀ f ∈ hookPiece k n c d, act σ f ∈ hookPiece k n c d) ∧
    (∀ c : ℕ, Module.Finite ℚ (hookPiece k n c d)) ∧
    charInner (fun _ => 1) (charS k n a d) = 0 ∧
    charInner chiStandard (charS k n a d) = if ∑ u, d u = b then 1 else 0 := by sorry

end OMA.S_arxiv_1909_03531_c2
