-- corrects: arxiv-1811.05107
import Mathlib

/-!
Towards the topological recursion for double Hurwitz numbers, https://arxiv.org/abs/1811.05107
Credit: @Harry-Jing

The paper assembles double Hurwitz numbers with weights `s, q_1, …, q_d` into numbers `DH_{g,n}` and
conjectures (Conjecture 1, its main conjecture) that the topological recursion of Chekhov, Eynard and
Orantin, applied to the spectral curve `x(z) = z exp (-s P(z))`, `y(z) = P(z)` with
`P(z) = q_1 z + ⋯ + q_d z ^ d`, produces differentials `ω_{g,n}` whose expansions at `x_i = 0` are
`∑ DH_{g,n}(μ_1, …, μ_n) ∏ μ_i x_i ^ (μ_i - 1) dx_i`.

This edition is a partial answer: it states the case `(g, n) = (0, 3)` of that conjecture, for every
`d`, all complex weights `s, q_1, …, q_d`, under the paper's own standing assumption that the zeros of
`dx` are distinct. Here the recursion (kernel, local involutions, residues) is really applied, unlike
in the initial cases `(0, 1)` and `(0, 2)`, and the paper itself settles this case: N. Do and M. Karev, Section 3.2, Calculation of
`F_{0,3}`, which ends with the words that Conjecture 1 holds in the case `(g, n) = (0, 3)`.

The earlier statement was a uniqueness statement for a formal power series solution of the
`(g, n) = (0, 1)` cut-and-join equation; topological recursion did not occur in it. Here both sides of
the conjecture occur: the numbers `DH_{0,3}` and the differential `ω_{0,3}` computed by residues.

NOT covered: all other `(g, n)`, in particular the case `(1, 1)`, which the paper also treats. The
conjecture for all `(g, n)` was proved later by Borot, Do, Karev, Lewański and Moskovsky
(https://arxiv.org/abs/2002.00900); that proof is not formalised here.

Conventions. (1) The numbers `DH_{g,n}` are defined by the cut-and-join recursion with its initial
values (Proposition 2 and Corollary 3 of the paper, due to Zhu), which the paper states determines all
of them; the geometric definition as weighted counts of branched covers, and its equivalence with the
recursion, are not formalised. The recursion is written for all `g` and `n`, with a multiset for
`(μ_1, …, μ_n)`, and is solved for the coefficient of `s ^ m`. (2) A differential is represented by its
coefficient with respect to `dz_1 dz_2 dz_3`. (3) As in the paper, expanding at `x_i = 0` means
substituting `x_i = x(z_i)`; the substitution is carried out with formal power series in
`z_1, z_2, z_3`, and the theorem says that the resulting power series converges near the origin to the
value of `ω_{0,3}`. (4) The local involution at a branch point `a` is any function that is analytic
near `a` and has the defining properties; only its germ at `a` matters. (5) If `dx` has no zeros, then
the sum over the branch points is empty and the theorem says that the expansion is zero.
-/

namespace OMA.S_arxiv_1811_05107_c2

/-- The coefficient of `s ^ m` in the double Hurwitz number `DH_{g,n}(M)`, where the multiset `M`
lists the `n` ramification indices over infinity and `m` is the number of simple branch points.
It is computed by the cut-and-join recursion (Proposition 2 and Corollary 3 of the paper, with its
initial values), which determines all double Hurwitz numbers; the recursion for `∂/∂s DH_{g,n}` is read
off at the coefficient of `s ^ m`. First line: join of two parts `i, j` of `M` (the 2-element sub-multisets `u`).
Other lines: cut of a part `μ = α + β` of `M`, the two pieces lying on one component of
genus `g - 1`, or on two components among which the genus, the other parts and the simple branch
points are distributed. At `m = 0` only `DH_{0,1}(μ) = q_μ / μ` is non-zero. -/
noncomputable def dhCoeff (q : ℕ → ℂ) : ℕ → ℕ → Multiset ℕ → ℂ
  | 0, g, M => if g = 0 ∧ M.card = 1 then q M.sum / M.sum else 0
  | m + 1, g, M => (1 / ((m : ℂ) + 1)) *
      (((M.powersetCard 2).map fun u : Multiset ℕ => (u.sum : ℂ) * dhCoeff q m g (u.sum ::ₘ (M - u))).sum
      + (1 / 2) * (M.map fun μ : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (p.1 : ℂ) * (p.2 : ℂ) *
          ((if g = 0 then 0 else dhCoeff q m (g - 1) (p.1 ::ₘ p.2 ::ₘ M.erase μ))
          + ∑ k : Fin (m + 1), ∑ h ∈ Finset.HasAntidiagonal.antidiagonal g,
              ((M.erase μ).antidiagonal.map fun S =>
                dhCoeff q k h.1 (p.1 ::ₘ S.1) * dhCoeff q (m - k) h.2 (p.2 ::ₘ S.2)).sum)).sum)
  termination_by m => m
  decreasing_by all_goals omega

/-- The double Hurwitz number `DH_{g,n}(M)` with weights `s, q_1, q_2, …`. By Riemann-Hurwitz the
number of simple branch points is `m = 2g - 2 + n + ℓ` with `ℓ ≤ |M|`, so the sum is complete. -/
noncomputable def doubleHurwitz (q : ℕ → ℂ) (s : ℂ) (g : ℕ) (M : Multiset ℕ) : ℂ :=
  ∑ m ∈ Finset.range (2 * g + M.card + M.sum), dhCoeff q m g M * s ^ m

/-- The weights `q_1, …, q_d`, extended by zero. -/
def weight {d : ℕ} (q : Fin d → ℂ) (k : ℕ) : ℂ :=
  if h : 1 ≤ k ∧ k ≤ d then q ⟨k - 1, by omega⟩ else 0

/-- The polynomial `P(z) = q_1 z + q_2 z ^ 2 + ⋯ + q_d z ^ d`. -/
noncomputable def P {d : ℕ} (q : Fin d → ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.Icc 1 d, Polynomial.C (weight q k) * Polynomial.X ^ k

/-- The function `x(z) = z exp (-s P(z))` of the spectral curve. -/
noncomputable def xCurve {d : ℕ} (q : Fin d → ℂ) (s z : ℂ) : ℂ :=
  z * Complex.exp (-s * (P q).eval z)

/-- The polynomial `1 - s z P'(z)`, whose zeros are the zeros of `dx`. -/
noncomputable def branchPoly {d : ℕ} (q : Fin d → ℂ) (s : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C s * Polynomial.X * Polynomial.derivative (P q)

/-- `σ` is (a representative of the germ of) the local involution at the branch point `a`:
it is analytic near `a`, fixes `a`, satisfies `x(σ(z)) = x(z)`, and is not the identity. -/
def IsLocalInvolution {d : ℕ} (q : Fin d → ℂ) (s a : ℂ) (σ : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ σ a ∧ σ a = a ∧ (∀ᶠ z in nhds a, xCurve q s (σ z) = xCurve q s z) ∧
    ¬ ∀ᶠ z in nhds a, σ z = z

/-- `ω_{0,1}(z) = y(z) dx(z) / x(z)` with `y = P`, divided by `dz`. -/
noncomputable def omega01 {d : ℕ} (q : Fin d → ℂ) (s z : ℂ) : ℂ :=
  (P q).eval z * deriv (xCurve q s) z / xCurve q s z

/-- `ω_{0,2}(z, w) = dz dw / (z - w) ^ 2`, divided by `dz dw`. -/
noncomputable def omega02 (z w : ℂ) : ℂ := 1 / (z - w) ^ 2

/-- The residue at `a` of `f(z) dz`: the common value of `1/(2πi) ∮ f(z) dz` over all small circles
around `a`, taken as the limit when the radius tends to zero. -/
noncomputable def residue (f : ℂ → ℂ) (a : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (fun r : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(a, r), f z)

/-- The recursion kernel `K(z₁, z) = 1/(z₁ - z) · 1/(ω_{0,1}(z) - ω_{0,1}(σ(z)))`; the differential
`ω_{0,1}(σ(z))` is the pull-back, hence the factor `σ'(z)`. -/
noncomputable def kernel {d : ℕ} (q : Fin d → ℂ) (s : ℂ) (σ : ℂ → ℂ) (z₁ z : ℂ) : ℂ :=
  1 / (z₁ - z) * (1 / (omega01 q s z - omega01 q s (σ z) * deriv σ z))

/-- The correlation differential `ω_{0,3}(z₁, z₂, z₃)` (divided by `dz₁ dz₂ dz₃`) that topological
recursion produces: the sum over the branch points `a` of the residues at `z = a` of
`K_a(z₁, z) [ω_{0,2}(z, z₂) ω_{0,2}(σ_a(z), z₃) + ω_{0,2}(z, z₃) ω_{0,2}(σ_a(z), z₂)]`, which is the
bracket of the recursion for `(g, n) = (0, 3)`: there is no term of genus `-1`, and the terms with
`ω_{0,1}` are excluded. -/
noncomputable def omega03 {d : ℕ} (q : Fin d → ℂ) (s : ℂ) (σ : ℂ → ℂ → ℂ) (z₁ z₂ z₃ : ℂ) : ℂ :=
  ∑ a ∈ (branchPoly q s).roots.toFinset, residue (fun z => kernel q s (σ a) z₁ z *
    (omega02 z z₂ * (omega02 (σ a z) z₃ * deriv (σ a) z) +
      omega02 z z₃ * (omega02 (σ a z) z₂ * deriv (σ a) z))) a

/-- The free energy `F_{0,3}(x₁, x₂, x₃) = ∑ DH_{0,3}(μ₁, μ₂, μ₃) x₁^μ₁ x₂^μ₂ x₃^μ₃`, the sum being over
`μ₁, μ₂, μ₃ ≥ 1`, as a formal power series. -/
noncomputable def freeEnergy03 (q : ℕ → ℂ) (s : ℂ) : MvPowerSeries (Fin 3) ℂ :=
  fun μ => if 1 ≤ μ 0 ∧ 1 ≤ μ 1 ∧ 1 ≤ μ 2 then doubleHurwitz q s 0 {μ 0, μ 1, μ 2} else 0

/-- The formal power series `x(z_i) = z_i exp (-s P(z_i))` in the variables `z₁, z₂, z₃`. -/
noncomputable def xSeries {d : ℕ} (q : Fin d → ℂ) (s : ℂ) (i : Fin 3) : MvPowerSeries (Fin 3) ℂ :=
  MvPowerSeries.X i * (PowerSeries.exp ℂ).subst
    (-(MvPowerSeries.C s * Polynomial.aeval (MvPowerSeries.X i : MvPowerSeries (Fin 3) ℂ) (P q)))

/-- The coefficient of `z₁^k₁ z₂^k₂ z₃^k₃` in `Ω_{0,3} = d₁ d₂ d₃ F_{0,3}(x(z₁), x(z₂), x(z₃))`
(divided by `dz₁ dz₂ dz₃`), that is, in
`∑ DH_{0,3}(μ₁, μ₂, μ₃) ∏ μ_i x_i^(μ_i - 1) dx_i` expanded with `x_i = x(z_i)`. -/
noncomputable def expansionCoeff {d : ℕ} (q : Fin d → ℂ) (s : ℂ) (k : ℕ × ℕ × ℕ) : ℂ :=
  ((k.1 : ℂ) + 1) * ((k.2.1 : ℂ) + 1) * ((k.2.2 : ℂ) + 1) *
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![k.1 + 1, k.2.1 + 1, k.2.2 + 1])
      ((freeEnergy03 (weight q) s).subst (xSeries q s))

/-- The case `(g, n) = (0, 3)` of the main conjecture of Do and Karev: for every spectral curve
`x(z) = z exp (-s P(z))`, `y(z) = P(z)` whose branch points are simple, the differential `ω_{0,3}`
produced by topological recursion is, near `z₁ = z₂ = z₃ = 0`, the sum of the series
`∑ DH_{0,3}(μ₁, μ₂, μ₃) ∏ μ_i x_i^(μ_i - 1) dx_i` with `x_i = x(z_i)`. -/
theorem main : ∀ (d : ℕ) (q : Fin d → ℂ) (s : ℂ), (branchPoly q s).roots.Nodup →
    ∀ σ : ℂ → ℂ → ℂ, (∀ a ∈ (branchPoly q s).roots, IsLocalInvolution q s a (σ a)) →
    ∃ ε > 0, ∀ z₁ z₂ z₃ : ℂ, ‖z₁‖ < ε → ‖z₂‖ < ε → ‖z₃‖ < ε →
      HasSum (fun k : ℕ × ℕ × ℕ => expansionCoeff q s k * (z₁ ^ k.1 * z₂ ^ k.2.1 * z₃ ^ k.2.2))
        (omega03 q s σ z₁ z₂ z₃) := by sorry

end OMA.S_arxiv_1811_05107_c2
