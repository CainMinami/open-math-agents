-- corrects: arxiv-2008.10597
import Mathlib

/-!
Extended systems of Baxter Q-functions and fused flags I: simply-laced case,
https://arxiv.org/abs/2008.10597 (S. Ekhammar, H. Shu, D. Volin)
Credit: @Harry-Jing

What the source asks. Section 4.3 of the paper (Analytic Bethe Ansatz, paragraph on the completeness and faithfulness
conjectures) conjectures that the extended Q-system, constrained by an explicit analytic ansatz, encodes the spectrum
of the corresponding spin chain.
Completeness: the algebraic number of extended Q-systems of the given analytic form equals the dimension of the
corresponding weight subspace of the Hilbert space. Faithfulness: the algebra of Q-functions is isomorphic to the
Bethe algebra restricted to that weight subspace.

What this edition states. A PARTIAL answer: the completeness half, for the series `A_r` (`r + 1 = N` arbitrary), for
rational chains of arbitrary length `L` with the vector representation at every site, generic diagonal twist (pairwise
distinct twist eigenvalues), arbitrary inhomogeneities `θ` and arbitrary weight `M`. This is the case which the paper
cites as already proved and on which it bases the conjecture (the paper itself does not prove it); the result is due to
D. Chernyak, S. Leurent and D. Volin, Completeness of Wronskian Bethe equations for rational gl(m|n) spin chains,
https://arxiv.org/abs/2004.02865 (here only `gl(N)`, no supersymmetry, and only the twisted boundary condition), after
E. Mukhin, V. Tarasov and A. Varchenko, https://arxiv.org/abs/1303.1578.

NOT covered: the faithfulness half (the isomorphism with the Bethe algebra of transfer matrices), the chain without
twist or with coinciding twist eigenvalues, other representations at the sites, trigonometric and elliptic chains, and
the series `D_r`, `E_r`, for which the conjecture is not addressed here.

What the earlier statement got wrong: it was only the three-term Pluecker identity for two-by-two minors, a polynomial
identity which says nothing about the number of Q-systems or about the spin chain.

Conventions. For `A_r` the paper defines the extended Q-system by the Wronskian formula
`Q_A = W(Q_{a_1}, ..., Q_{a_k})`, where `W(f_1, ..., f_k) = det f_a^{[k+1-2b]}`, `1 ≤ a, b ≤ k`, and
`f^{[n]}(u) = f(u + n ħ / 2)`, subject to the quantisation condition `W(Q_1, ..., Q_N) = 1`. The ansatz is
`Q_a(u) = (constant) * x_a^{u/ħ} * σ(u) * q_a(u)` with `q_a` a monic polynomial of degree `M a`. After the twist
factors and the dressing factor `σ` are taken out, the quantisation condition becomes the polynomial identity
`det (x_a^{N-b} q_a(u + (N+1-2b) ħ/2)) = det (x_a^{N-b}) * ∏_ℓ (u - θ_ℓ)`, the constant being the one of the character
solution `q_a = 1`. So the unknowns are the coefficients of the `q_a`, and the algebra of Q-functions is, as in the
paper, the polynomial ring in these coefficients modulo the coefficients of this identity. With this choice of `σ` (the
one of arXiv:2004.02865) the inhomogeneities enter at the last node of the Dynkin diagram; the choice of the first
node is the same system for the Hodge dual Q-functions, and the two are exchanged by the diagram automorphism, which
exchanges the vector representation and its dual and does not change the dimensions. The algebraic number of
solutions (solutions counted with multiplicity) is the dimension of this quotient ring. Column indices `b` start from
`0` below. The source has `ħ ≠ 0` and `x_a ≠ 0`; the statement holds without these two hypotheses.
-/

namespace OMA.S_arxiv_2008_10597_c2

open Polynomial TensorProduct

/-- Labels `(a, j)` of the unknown coefficients: `j < M a` is the power of the spectral parameter in `q_a`. -/
abbrev CoeffIndex {N : ℕ} (M : Fin N → ℕ) : Type := Σ a : Fin N, Fin (M a)

/-- The polynomial ring whose variables are the coefficients of the Baxter polynomials. -/
abbrev CoeffRing {N : ℕ} (M : Fin N → ℕ) : Type := MvPolynomial (CoeffIndex M) ℂ

/-- The Baxter polynomial `q_a(u) = u^(M a) + ∑_{j < M a} c_{a,j} u^j`, monic of degree `M a`, with indeterminate
coefficients `c_{a,j}`. -/
noncomputable def baxterQ {N : ℕ} (M : Fin N → ℕ) (a : Fin N) : (CoeffRing M)[X] :=
  X ^ M a + ∑ j : Fin (M a), C (MvPolynomial.X ⟨a, j⟩) * X ^ (j : ℕ)

/-- The Q-function `Q_A` of the extended Q-system of type `A_{N-1}`, for the multi-index `A = (e 0, ..., e (k-1))`, as
the twisted Wronskian determinant of the `q_a`, `a ∈ A`: the entry in row `i` and column `b` is
`x_a^(k-1-b) * q_a(u + (k-1-2b) ħ/2)` with `a = e i`. -/
noncomputable def extendedQ {N : ℕ} {M : Fin N → ℕ} (x : Fin N → ℂ) (ħ : ℂ) (q : Fin N → (CoeffRing M)[X])
    {k : ℕ} (e : Fin k → Fin N) : (CoeffRing M)[X] :=
  Matrix.det (Matrix.of fun i b : Fin k =>
    C (MvPolynomial.C (x (e i) ^ (k - 1 - (b : ℕ)))) *
      (q (e i)).comp (X + C (MvPolynomial.C (((k : ℂ) - 1 - 2 * (b : ℂ)) * ħ / 2))))

/-- The normalisation constant `det (x_a^(N-1-b))`, which is the value of the full Wronskian on the character solution
(all `q_a = 1`). -/
noncomputable def characterNorm {N : ℕ} (x : Fin N → ℂ) : ℂ :=
  Matrix.det (Matrix.of fun a b : Fin N => x a ^ (N - 1 - (b : ℕ)))

/-- Left side minus right side of the quantisation condition
`Q_{12...N}(u) = det (x_a^(N-1-b)) * ∏_ℓ (u - θ_ℓ)`. -/
noncomputable def quantisation {N L : ℕ} (x : Fin N → ℂ) (ħ : ℂ) (θ : Fin L → ℂ) (M : Fin N → ℕ) :
    (CoeffRing M)[X] :=
  extendedQ x ħ (baxterQ M) (id : Fin N → Fin N) -
    C (MvPolynomial.C (characterNorm x)) * ∏ l : Fin L, (X - C (MvPolynomial.C (θ l)))

/-- The algebra of Q-functions: the polynomial ring in the coefficients of the Baxter polynomials modulo all the
coefficients (in the spectral parameter) of the quantisation condition. Its complex points are the extended Q-systems
of the prescribed analytic form, and its dimension is their algebraic number. -/
abbrev QAlgebra {N L : ℕ} (x : Fin N → ℂ) (ħ : ℂ) (θ : Fin L → ℂ) (M : Fin N → ℕ) : Type :=
  CoeffRing M ⧸ Ideal.span (Set.range fun n : ℕ => (quantisation x ħ θ M).coeff n)

/-- The Hilbert space of the chain: the tensor product of `L` copies of the vector representation `ℂ^N`. -/
abbrev HilbertSpace (N L : ℕ) : Type := ⨂[ℂ] _ : Fin L, (Fin N → ℂ)

/-- The Cartan generator `E_aa` of `gl(N)` acting on the chain: the sum over the sites `l` of the projector to the
`a`-th basis vector at the site `l`, with the identity at the other sites. -/
noncomputable def cartan (N L : ℕ) (a : Fin N) : Module.End ℂ (HilbertSpace N L) :=
  ∑ l : Fin L, PiTensorProduct.map (fun k : Fin L =>
    if k = l then (LinearMap.single ℂ (fun _ : Fin N => ℂ) a) ∘ₗ (LinearMap.proj a) else LinearMap.id)

/-- The subspace of the Hilbert space of weight `M`: every Cartan generator `E_aa` acts by the number `M a`. -/
noncomputable def weightSpace {N : ℕ} (L : ℕ) (M : Fin N → ℕ) : Submodule ℂ (HilbertSpace N L) :=
  ⨅ a : Fin N, Module.End.eigenspace (cartan N L a) (M a : ℂ)

/-- Completeness for twisted rational `gl(N)` chains in the vector representation: the algebraic number of extended
Q-systems with Baxter polynomials of degrees `M a` is finite and equals the dimension of the subspace of weight `M`. -/
theorem main : ∀ {N L : ℕ} (x : Fin N → ℂ), Function.Injective x →
    ∀ (ħ : ℂ) (θ : Fin L → ℂ) (M : Fin N → ℕ), ∑ a, M a = L →
    Module.Finite ℂ (QAlgebra x ħ θ M) ∧
      Module.finrank ℂ (QAlgebra x ħ θ M) = Module.finrank ℂ (weightSpace L M) := by sorry

end OMA.S_arxiv_2008_10597_c2
