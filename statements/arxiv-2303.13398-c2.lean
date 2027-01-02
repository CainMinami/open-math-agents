-- corrects: arxiv-2303.13398
import Mathlib

/-!
SO(3)-Berezin-Toeplitz quantization and the AJ conjecture, https://arxiv.org/abs/2303.13398
Credit: @Harry-Jing

WHAT THE SOURCE ASKS. Honghuai Fang, Conjecture 4.4: for every knot `K` in the 3-sphere, with A-polynomial
`A_K(m,l)` and symbol `A(p,q) = -(A_K(e^{-2πiq}, e^{-2πip}) + A_K(e^{2πiq}, e^{2πip}))`, the SO(3)-Berezin-Toeplitz
operator with symbol `A` annihilates the SO(3)-knot state: `T_{r+1/2}(A) Z'_r(S^3 \ K) = 0` for `r = 1, 2, ...`.

WHAT THIS EDITION STATES. The question itself, with its answer: the conjecture, as stated, is FALSE. The unknot is a
counterexample, at every level `r ≥ 1` and for every complex structure `τ`. Its A-polynomial is `l - 1`, its symbol is
`2 - 2 cos(2πp)`, and the Toeplitz operator with this symbol exists, is unique and is injective on the whole quantum
space, so it kills no nonzero vector at all; the knot state of the unknot is a nonzero vector of the alternating
subspace and is not killed. The refutation (a Toeplitz operator with a nonnegative, not identically zero symbol is
positive definite) is our own; the definitions are those of the source and of the paper it builds on,
H. Fang, SO(3)-knot states and the volume conjecture, https://arxiv.org/abs/2211.00570.

WHAT WAS WRONG BEFORE. The earlier statement was only the product formula (22) for two curve operators, a routine
computation inside the proof of Theorem 4.1, and did not mention the A-polynomial, Toeplitz operators or knot states.

NOT COVERED. Other knots than the unknot; the weaker assertion that `T_{r+1/2}(A) Z'_r` tends to `0` as `r` grows; the
original AJ conjecture of Garoufalidis, and the variant in which the operator is obtained from a noncommutative
polynomial in the curve operators instead of from the symbol `A`. None of these is refuted here.

CONVENTIONS. `V` is the plane with the coordinates `(p,q)` dual to `(μ,λ)`, `z = p + τ q`, `ω = 4π dp∧dq`, and the
fundamental domain is the unit square. Sections of `L^r ⊗ L^{1/2} ⊗ δ` are written as functions `Φ p q`, the
coefficient in the unitary frame of `L^r ⊗ L^{1/2}` times the constant vector `Ω_μ` of `δ`, whose squared norm is
`(Im τ / 2π)^{1/2}`. The translation operators are
`(T*_x Φ)(y) = exp(-((2r+1)/4) i ω(x,y)) Φ(x+y)`: this is the sign for which they preserve the connection `d - iα` and
for which the formulas of Lemma 3.7 of arXiv 2211.00570 and the symbol `exp(-(i/2) ω(γ,z))` of Theorem 3.3 of the source
hold (the displayed definition in the source has a sign slip; with the displayed sign the space of invariant holomorphic
sections would be zero). `Λ`-invariant means invariant under the two commuting operators `T*_μ` and `T*_λ`, as for the
basis `Ψ_l` of the source (one has `T*_{μ+λ} = - T*_μ T*_λ` at half-integral level). The orthogonal projector `Π` onto
the quantum space is used through its characterisation: `T(f)Φ = Π(fΦ)` is the element of the space whose inner products
with all elements of the space are those of `fΦ`; existence and uniqueness are part of the theorem.
The knot state is `Z'_r(S^3 \ K) = ∑_{n=1}^{r} η'_r ⟨e_{n-1}⟩_K Φ_n` as in arXiv 2211.00570, with
`η'_r = 2 sin(2π/(2r+1)) / (2r+1)^{1/2}`, `A = exp(2πi/(4r+2))`; for the unknot `⟨e_n⟩` is the `n`-th Chebyshev
polynomial `e_0 = 1, e_1 = z, e_{n+1} = z e_n - e_{n-1}` at the value `-A^2 - A^{-2}` of a circle. Since the operator is
injective, the conclusion does not depend on the normalisation or on signs in the state.
-/

namespace OMA.S_arxiv_2303_13398_c2

open Complex MeasureTheory

/-- The translation operator `T*_x` for `x = a μ + b λ` (with real `a`, `b`) at level `r + 1/2`:
`(T*_x Φ)(p,q) = exp(-((2r+1)/4) i ω(x,(p,q))) Φ(p+a, q+b)`, where `ω(x,(p,q)) = 4π (a q - b p)`. -/
noncomputable def latticeShift (r : ℕ) (a b : ℝ) (Φ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun p q =>
  exp (-((2 * r + 1 : ℂ) / 4) * I * (4 * Real.pi * (a * q - b * p))) * Φ (p + a) (q + b)

/-- The holomorphic section `t^{r+1/2}`, where `t(p,q) = exp(2πi q (p + τ q))`. -/
noncomputable def frame (τ : ℂ) (r : ℕ) (p q : ℝ) : ℂ :=
  exp ((r + 1 / 2 : ℂ) * (2 * Real.pi * I * q * (p + τ * q)))

/-- The quantum space `H_{r+1/2}(j,δ)`: the holomorphic sections `g(p + τ q) t^{r+1/2}`, with `g` entire, which are
invariant under the translations `T*_μ` and `T*_λ` by the basis of the lattice. -/
noncomputable def sections (τ : ℂ) (r : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {Φ | (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ p q : ℝ, Φ p q = g (p + τ * q) * frame τ r p q) ∧
    latticeShift r 1 0 Φ = Φ ∧ latticeShift r 0 1 Φ = Φ}
  add_mem' := by
    rintro Φ Ψ ⟨⟨g, hg, h1⟩, h2, h3⟩ ⟨⟨g', hg', h1'⟩, h2', h3'⟩
    refine ⟨⟨g + g', hg.add hg', fun p q => ?_⟩, ?_, ?_⟩
    · simp only [Pi.add_apply, h1, h1', add_mul]
    · conv_rhs => rw [← h2, ← h2']
      funext p q
      simp only [latticeShift, Pi.add_apply, mul_add]
    · conv_rhs => rw [← h3, ← h3']
      funext p q
      simp only [latticeShift, Pi.add_apply, mul_add]
  zero_mem' := by
    refine ⟨⟨0, differentiable_const 0, fun p q => ?_⟩, ?_, ?_⟩
    · simp
    · funext p q
      simp [latticeShift]
    · funext p q
      simp [latticeShift]
  smul_mem' := by
    rintro c Φ ⟨⟨g, hg, h1⟩, h2, h3⟩
    refine ⟨⟨c • g, hg.const_smul c, fun p q => ?_⟩, ?_, ?_⟩
    · simp only [Pi.smul_apply, h1, smul_eq_mul, mul_assoc]
    · conv_rhs => rw [← h2]
      funext p q
      simp only [latticeShift, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · conv_rhs => rw [← h3]
      funext p q
      simp only [latticeShift, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The alternating elements `Φ(-x) = -Φ(x)` of the quantum space: the space `H^{alt}_{r+1/2}(j,δ)`. -/
def IsAlternating (τ : ℂ) (r : ℕ) (Φ : ℝ → ℝ → ℂ) : Prop :=
  Φ ∈ sections τ r ∧ ∀ p q : ℝ, Φ (-p) (-q) = -Φ p q

/-- The inner product of the source: the integral over the fundamental domain `D` (the unit square) of the pointwise
hermitian product, against `ω = 4π dp∧dq`; the factor `(Im τ / 2π)^{1/2}` is the squared norm of `Ω_μ`. -/
noncomputable def innerProd (τ : ℂ) (Φ Ψ : ℝ → ℝ → ℂ) : ℂ :=
  ((Real.sqrt (τ.im / (2 * Real.pi)) * (4 * Real.pi) : ℝ) : ℂ) *
    ∫ x in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Φ x.1 x.2 * (starRingEnd ℂ) (Ψ x.1 x.2)

/-- `T` is the Berezin-Toeplitz operator `T_{r+1/2}(f) = Π M_f` with symbol `f`: for every `Φ` in the quantum space,
`T Φ` is the orthogonal projection of the product `f Φ` to the quantum space. -/
def IsToeplitz (τ : ℂ) (r : ℕ) (f : ℝ → ℝ → ℂ) (T : sections τ r →ₗ[ℂ] sections τ r) : Prop :=
  ∀ Φ Ψ : sections τ r,
    innerProd τ (T Φ : ℝ → ℝ → ℂ) (Ψ : ℝ → ℝ → ℂ) =
      innerProd τ (fun p q => f p q * (Φ : ℝ → ℝ → ℂ) p q) (Ψ : ℝ → ℝ → ℂ)

/-- The symbol `A(p,q) = -(A_K(e^{-2πiq}, e^{-2πip}) + A_K(e^{2πiq}, e^{2πip}))` attached to a polynomial `A_K(m,l)`
with integer coefficients; the variable `0` is `m` and the variable `1` is `l`. -/
noncomputable def aSymbol (P : MvPolynomial (Fin 2) ℤ) (p q : ℝ) : ℂ :=
  -(MvPolynomial.aeval ![exp (-(2 * Real.pi * I * q)), exp (-(2 * Real.pi * I * p))] P +
    MvPolynomial.aeval ![exp (2 * Real.pi * I * q), exp (2 * Real.pi * I * p)] P)

/-- The A-polynomial `l - 1` of the unknot. -/
noncomputable def unknotAPolynomial : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1 - 1

/-- The lift to the pairs of nonzero complex numbers of the image of the `SL(2,ℂ)`-character variety of a group `G` in
that of a torus: the pairs `(m,l)` of eigenvalues of `ρ(mer)` and `ρ(lon)` on a common eigenvector, for `ρ` a
representation of `G`, where `mer` and `lon` are the meridian and the longitude. -/
def IsEigenvaluePair {G : Type} [Group G] (mer lon : G) (m l : ℂ) : Prop :=
  m ≠ 0 ∧ l ≠ 0 ∧ ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    (ρ mer : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = m • v ∧ (ρ lon : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = l • v

/-- The theta series `g_0(z) = ∑_{m ∈ ℤ} exp(m π i ((4r+2) z + (2r+1) m τ))`. -/
noncomputable def g0 (τ : ℂ) (r : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℤ, exp (m * Real.pi * I * ((4 * r + 2) * z + (2 * r + 1) * m * τ))

/-- The unit vector `Ψ_0 = ((2r+1)/4π)^{1/4} g_0 t^{r+1/2} Ω_μ`. -/
noncomputable def psi0 (τ : ℂ) (r : ℕ) (p q : ℝ) : ℂ :=
  (((2 * r + 1 : ℝ) / (4 * Real.pi)) ^ (1 / 4 : ℝ) : ℝ) * (g0 τ r (p + τ * q) * frame τ r p q)

/-- The basis vector `Ψ_l = (T*_{λ/(2r+1)})^l Ψ_0 = T*_{lλ/(2r+1)} Ψ_0`, for an integer `l`. -/
noncomputable def psi (τ : ℂ) (r : ℕ) (l : ℤ) : ℝ → ℝ → ℂ :=
  latticeShift r 0 ((l : ℝ) / (2 * r + 1)) (psi0 τ r)

/-- The basis vector `Φ_l = (Ψ_l - Ψ_{-l}) / √2` of the alternating subspace, for `l = 1, ..., r`. -/
noncomputable def phi (τ : ℂ) (r : ℕ) (l : ℤ) : ℝ → ℝ → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (psi τ r l - psi τ r (-l))

/-- The Kauffman bracket `⟨e_n⟩` of the unknot cabled by the `n`-th Chebyshev polynomial `e_n`, at
`A = exp(2πi/(4r+2))`: the value of `e_n` at `-A^2 - A^{-2}`. -/
noncomputable def unknotBracket (r n : ℕ) : ℂ :=
  (Polynomial.Chebyshev.S ℂ n).eval
    (-exp (2 * Real.pi * I / (4 * r + 2)) ^ 2 - (exp (2 * Real.pi * I / (4 * r + 2)))⁻¹ ^ 2)

/-- The SO(3)-knot state of the unknot `U`:
`Z'_r(S^3 \ U) = ∑_{n=1}^{r} η'_r ⟨e_{n-1}⟩_U Φ_n` with `η'_r = 2 sin(2π/(2r+1)) / √(2r+1)`. -/
noncomputable def unknotState (τ : ℂ) (r : ℕ) : ℝ → ℝ → ℂ :=
  ∑ n ∈ Finset.range r,
    (((2 * Real.sin (2 * Real.pi / (2 * r + 1)) / Real.sqrt (2 * r + 1) : ℝ) : ℂ) * unknotBracket r n) •
      phi τ r ((n : ℤ) + 1)

/-- Conjecture 4.4 of arXiv 2303.13398 fails for the unknot. First, `l - 1` is its A-polynomial: the group of the
unknot is infinite cyclic, generated by the meridian, its longitude is trivial, and the pairs of nonzero numbers at which
`l - 1` vanishes are exactly the eigenvalue pairs. Then, for every complex structure `τ` and every level `r ≥ 1`, the
state of the unknot lies in the alternating subspace, the Toeplitz operator `T` with the symbol `A` of the unknot exists
and is unique, it annihilates no nonzero vector, and it does not annihilate the state of the unknot. -/
theorem main :
    (∀ m l : ℂ, m ≠ 0 → l ≠ 0 →
      (MvPolynomial.aeval ![m, l] unknotAPolynomial = 0 ↔
        IsEigenvaluePair (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ) m l)) ∧
    ∀ (τ : ℂ) (r : ℕ), 0 < τ.im → 1 ≤ r →
      IsAlternating τ r (unknotState τ r) ∧
      ∃ T : sections τ r →ₗ[ℂ] sections τ r,
        IsToeplitz τ r (aSymbol unknotAPolynomial) T ∧
        (∀ T' : sections τ r →ₗ[ℂ] sections τ r, IsToeplitz τ r (aSymbol unknotAPolynomial) T' → T' = T) ∧
        (∀ Φ : sections τ r, T Φ = 0 → Φ = 0) ∧
        ∀ Z : sections τ r, (Z : ℝ → ℝ → ℂ) = unknotState τ r → T Z ≠ 0 := by sorry

end OMA.S_arxiv_2303_13398_c2
