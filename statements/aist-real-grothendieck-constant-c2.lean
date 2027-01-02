-- corrects: aist-real-grothendieck-constant
import Mathlib

/-!
Value of the real Grothendieck constant, https://arxiv.org/abs/2610.10477
Credit: @Harry-Jing

What the source asks. The real Grothendieck constant is `K_G = sup_A SDP(A) / OPT(A)` over all real
matrices `A`, where `OPT(A)` is the maximum of `∑ A_ij x_i y_j` over signs and `SDP(A)` the supremum of
`∑ A_ij ⟨u_i, v_j⟩` over unit vectors (S. Heilman, C. Jones, G. Malavolta, Primal/Dual Method for the
Grothendieck Constant, eq. (1.1)). The problem is to determine `K_G`.

What this edition states. A PARTIAL answer: the exact variational formula for `K_G` which the source proves,
Theorem 2.2 (displayed again as the minimax identity (2.3)) of that paper, and not a numerical bound. Let `𝒞`
be the set of coefficient sequences `c(μ)` of Krivine rounding schemes and `𝒬` the set of sequences `q` with
`q_1 = 1`, `|q_m| ≤ 1` and `q_m = 0` for even `m`. Then `K_G` is finite and
  `1 / K_G = sup { c_1 - ∑_{odd m ≥ 3} |c_m| : c ∈ 𝒞 } = min { sup_{c ∈ 𝒞} ∑_m c_m q_m : q ∈ 𝒬 }`,
the minimum over `q` being attained. So `K_G` is determined as the common value of two explicit optimization
problems. The first equality is also a theorem of A. Naor and O. Regev (Krivine schemes are optimal).

What is NOT covered. No closed form and no decimal digit of `K_G` is claimed: its numerical value is open (the
paper proves `1.773 ≤ K_G ≤ 1.7799` with very large computer certificates), and these bounds are not stated here.
The paper writes `v_∞(q)` for the supremum over `n` of `OPT` of the Hermite projection game `∑ q_m Π_m` on
Gaussian space and remarks in the same theorem that `v_∞(q) = sup_{c ∈ 𝒞} ⟨c, q⟩`; here this last supremum is used
directly and the identification with `OPT` of the operator is not formalized.

What the earlier statement got wrong. It replaced the problem of determining `K_G` by the two published numerical
bounds `1.773 ≤ K_G < 1.77987164`. This edition states an exact characterization of `K_G` instead.

Conventions. Matrices are indexed by `Fin m`, `Fin n`; the zero matrix (ratio `0 / 0`) is left out. Unit vectors
are taken in `ℝ^d` for every finite `d`; `m + n` vectors span at most `m + n` dimensions, so this is the paper's
`SDP(A)`. A scheme is a probability space `(Ω, P)` with jointly measurable families `f_ω, g_ω : ℝ^n → {-1, 1}`,
`n ≥ 1`, odd away from the origin (a function with values in `{-1, 1}` cannot be odd at `0`, a null set). Two
standard Gaussian vectors with correlation `t` are realized as `x` and `t x + √(1 - t^2) z` with `x`, `z` independent
standard Gaussian. `c(μ)` is the sequence of Taylor coefficients of the kernel function `H_μ`, that is, the
absolutely summable sequence with `H_μ(t) = ∑_m c_m t^m` for all `|t| ≤ 1` (Lemma 2.5 of the paper).
-/

namespace OMA.S_aist_real_grothendieck_constant_c2

open MeasureTheory ProbabilityTheory

/-- `OPT(A)`: the maximum of `∑ A_ij x_i y_j` over sign vectors `x`, `y`. -/
noncomputable def opt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ), (∀ i, x i = 1 ∨ x i = -1) ∧ (∀ j, y j = 1 ∨ y j = -1) ∧
    r = ∑ i, ∑ j, A i j * (x i * y j)}

/-- `SDP(A)`: the supremum of `∑ A_ij ⟨u_i, v_j⟩` over unit vectors `u_i`, `v_j` of a Euclidean space. -/
noncomputable def sdp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ r = ∑ i, ∑ j, A i j * inner ℝ (u i) (v j)}

/-- The ratios `SDP(A) / OPT(A)` over all nonzero real matrices `A` of all sizes. -/
def ratios : Set ℝ :=
  {r | ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), A ≠ 0 ∧ r = sdp A / opt A}

/-- The real Grothendieck constant `K_G`, the supremum of `SDP(A) / OPT(A)`. -/
noncomputable def KG : ℝ := sSup ratios

/-- The kernel function `H_μ(t)` of a random pair `(f_ω, g_ω)`, `ω ∼ P`, of functions on `ℝ^n`: the expectation of
`f_ω(X) g_ω(Y)` for independent `ω` and standard Gaussian vectors `X`, `Y` of correlation `t`. -/
noncomputable def kernel {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f g : Ω → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, ∫ x, ∫ z, f ω x * g ω (t • x + √(1 - t ^ 2) • z)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ∂P

/-- The set `𝒞` of coefficient sequences of Krivine rounding schemes: `c` belongs to it when, for some `n ≥ 1` and
some probability distribution on pairs of odd measurable functions `f, g : ℝ^n → {-1, 1}`, `c` is absolutely
summable and is the sequence of Taylor coefficients of the kernel function, `H(t) = ∑ c_m t^m` for `|t| ≤ 1`. -/
def schemeCoeffs : Set (ℕ → ℝ) :=
  {c | ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (f g : Ω → EuclideanSpace ℝ (Fin n) → ℝ),
    0 < n ∧ IsProbabilityMeasure P ∧
    Measurable (Function.uncurry f) ∧ Measurable (Function.uncurry g) ∧
    (∀ ω x, f ω x = 1 ∨ f ω x = -1) ∧ (∀ ω x, g ω x = 1 ∨ g ω x = -1) ∧
    (∀ ω x, x ≠ 0 → f ω (-x) = -f ω x) ∧ (∀ ω x, x ≠ 0 → g ω (-x) = -g ω x) ∧
    Summable (fun m => |c m|) ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasSum (fun m => c m * t ^ m) (kernel P f g t)}

/-- The set `𝒬` of multiplier sequences: `q_1 = 1`, `|q_m| ≤ 1` for all `m`, and `q_m = 0` for even `m`. -/
def multipliers : Set (ℕ → ℝ) :=
  {q | q 1 = 1 ∧ (∀ m, |q m| ≤ 1) ∧ ∀ m, q (2 * m) = 0}

/-- `K_G` is finite and positive, `1 / K_G` is the supremum of `c_1 - ∑_{odd m ≥ 3} |c_m|` over all Krivine
schemes, and it is the minimum (attained) over the multipliers `q` of the supremum of `∑ c_m q_m` over all
Krivine schemes. -/
theorem main :
    BddAbove ratios ∧ 0 < KG ∧
    IsLUB {r : ℝ | ∃ c ∈ schemeCoeffs, r = c 1 - ∑' k : ℕ, |c (2 * k + 3)|} (1 / KG) ∧
    IsLeast {v : ℝ | ∃ q ∈ multipliers, IsLUB {r : ℝ | ∃ c ∈ schemeCoeffs, r = ∑' m : ℕ, c m * q m} v}
      (1 / KG) := by sorry

end OMA.S_aist_real_grothendieck_constant_c2
