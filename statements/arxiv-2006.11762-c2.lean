-- corrects: arxiv-2006.11762
import Mathlib

/-!
Hermite spectral projection operator: the uniform L^p - L^q bound in dimension two
https://arxiv.org/abs/2006.11762 (E. Jeong, S. Lee, J. Ryu, Hermite spectral projection operator)
Credit: @Harry-Jing

What the source asks. For the Hermite operator H = -Laplacian + |x|^2 on R^d let Pi_lambda be the
spectral projection onto the eigenspace of the eigenvalue lambda = 2k + d. The paper studies for
which 1 <= p <= 2 <= q <= infinity the operator norm of Pi_lambda from L^p to L^q is bounded by a
given power of lambda, and first of all for which p, q it is bounded uniformly in lambda
(Theorem 1.2, estimate `‖Pi_lambda‖_{p -> q} <= C` with C independent of lambda).

What this edition states. It is a PARTIAL answer: the last sentence of Theorem 1.2 of the paper,
`When d = 2, the uniform estimate holds for all 1 <= p <= 2 <= q <= infinity`, in its full range of
exponents (endpoints included). In dimension two this settles the uniform boundedness question on
the whole square of exponents that the paper considers. The result is the one of Jeong, Lee and Ryu;
they call this case easy, since for d = 2 it follows by duality from the uniform L^1 - L^infinity
bound for Pi_lambda, which they quote from Thangavelu's book (Lemma 3.2.2 there). The proof given
with this edition does not assume that bound; it proves it.

What is NOT covered: the part of Theorem 1.2 for d >= 3 (the pentagon of exponents), the endpoint
L^2 - L^{2(d+3)/(d+1)} estimate for d >= 5 (Theorem 1.3, the one quoted in the abstract), and the
local estimates (Theorem 1.5).

What the earlier statement got wrong: it only contained algebraic identities for the auxiliary
function tau^- of Section 3.3, and no L^p - L^q estimate for the projection operator at all.

Conventions. R^d is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure; the eigenvalue is indexed by
k = |alpha|, that is lambda = 2k + d; functions are complex valued; the operator norm is the one of
the paper, a supremum over Schwartz functions f with ‖f‖_p <= 1, with values in [0, infinity], so no
junk value can occur; the definitions are given in every dimension d and `main` is about d = 2.
-/

namespace OMA.S_arxiv_2006_11762_c2

/-- The `k`-th one-dimensional `L²`-normalized Hermite function
`h_k(t) = (2^k k! √π)^(-1/2) (-1)^k e^(t²/2) (d/dt)^k e^(-t²)`,
the eigenfunction of `-d²/dt² + t²` with eigenvalue `2k + 1`. -/
noncomputable def hermiteFun (k : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ *
    ((-1) ^ k * Real.exp (t ^ 2 / 2) * iteratedDeriv k (fun s : ℝ => Real.exp (-s ^ 2)) t)

/-- The `d`-dimensional Hermite function `Φ_α`, the tensor product of the `h_{α_j}`; it is an
eigenfunction of `H = -Δ + |x|²` with eigenvalue `2|α| + d`. -/
noncomputable def hermitePhi {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j, hermiteFun (α j) (x j)

/-- The spectral projection `Π_λ f = ∑_{α : 2|α| + d = λ} ⟨f, Φ_α⟩ Φ_α` for the eigenvalue
`λ = 2k + d`; the sum runs over the multi-indices `α ∈ ℕ^d` with `|α| = k`. -/
noncomputable def hermiteProj (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag k,
    (∫ y, f y * (hermitePhi α y : ℂ)) * (hermitePhi α x : ℂ)

/-- The operator norm `‖T‖_{p → q} = sup {‖T f‖_q : f ∈ 𝓢(ℝ^d), ‖f‖_p ≤ 1}`, in `[0, ∞]`. -/
noncomputable def opNorm {d : ℕ}
    (T : (EuclideanSpace ℝ (Fin d) → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ) (p q : ENNReal) :
    ENNReal :=
  ⨆ (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (_ : MeasureTheory.eLpNorm (fun x => f x) p MeasureTheory.volume ≤ 1),
    MeasureTheory.eLpNorm (T (fun x => f x)) q MeasureTheory.volume

/-- Theorem 1.2 of the paper for `d = 2`: there is a constant `C` such that for every eigenvalue
`λ = 2k + 2` of the Hermite operator on `ℝ²` and all `1 ≤ p ≤ 2 ≤ q ≤ ∞` one has
`‖Π_λ‖_{p → q} ≤ C`. -/
theorem main :
    ∃ C : NNReal, ∀ (k : ℕ) (p q : ENNReal), 1 ≤ p → p ≤ 2 → 2 ≤ q →
      opNorm (hermiteProj 2 k) p q ≤ (C : ENNReal) := by sorry

end OMA.S_arxiv_2006_11762_c2
