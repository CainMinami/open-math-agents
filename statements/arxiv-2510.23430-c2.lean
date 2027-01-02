-- corrects: arxiv-2510.23430
import Mathlib

/-!
# Coherent-system generating functions, steepest-descent lemmas, Gaussian Vandermonde integral, and uniform convergence for discrete TASEP

Source: https://arxiv.org/abs/2510.23430 (Vadim Gorin and Sergei Korotkikh,
*On the Martin boundary for discrete TASEP*, Sections 2.3, 3.2, 4.2, 4.3, and 5.2,
`TASEPgraph.tex`).
Credit: @yhay81.

## What is corrected and expanded

The parent formalization `statements/arxiv-2510.23430.lean` states only the
first elementary Taylor-expansion display inside the proof of Proposition
`topologicalprop`. This corrected edition states eight parts:

1. **Parent display verbatim (Section 3.2, proof of Proposition `topologicalprop`):**
   for `p ∈ [0, 1)`, `-1 ≤ x ≤ p / (1 - p)`, `0 ≤ y`, `x ≤ y`, and `‖z‖ ≤ 1`,
   the series `∑' m, coeff x y m * z^(m + 1)` converges to
   `(1 - x(z - 1)) / (1 - y(z - 1)) - (1 + x) / (1 + y)` with nonnegative
   coefficients `coeff x y m = (y - x) * y^m / (1 + y)^(m + 2)`.
2. **Proposition `topologicalprop` (Section 3.2):** for every `Φ` in the
   uniform-on-`closedBall 0 1` closure `InF p` of finite products of the basic
   factors `(1 - x(z - 1)) / (1 - y(z - 1))`, the Taylor coefficients
   `a m = iteratedDeriv m Φ 0 / m!` are real and nonnegative, satisfy
   `Summable a` and `∑' m, a m ≤ 1`, and their partial sums converge uniformly
   on `closedBall 0 1` to `Φ`. (Note a typo in the proof writing `Φ_k(z)`
   instead of `Φ(z)` for the limit series.)
3. **Lemma `descent-lem1` (Section 4.2):** for `α, β > 0` and
   `r = α / (1 + α)`, `Re hRow β (r e^{iθ})` has derivative
   `-(r * sin θ) / (1 + r^2 - 2 r cos θ)` (correcting the missing factor `r` in
   the proof display), is strictly decreasing on `(0, π)`, and is strictly
   increasing on `(-π, 0)`.
4. **Lemma `Taylor1` (Section 4.2):** for `α > 0` and `uc = α / (1 + α)`,
   `hRowReal α` has derivative `(1 + α) / (u (1 - u)) * (u - uc)` on `(0, 1)`,
   attains a unique strict minimum on `(0, 1)` at `uc`, has second derivative
   `(1 + α)^3 / α` at `uc`, and satisfies a uniform cubic Taylor remainder bound
   `‖hRow α u - hRow α uc - ((1 + α)^3 / (2 α)) (u - uc)^2‖ ≤ K ‖u - uc‖^3` on
   any convex compact `D ⊆ slitPlane ∩ {z | 1 - z ∈ slitPlane}` containing `uc`
   (correcting `z ∈ D` to `u ∈ D`, strict `<` to `≤`, and branch-cut domain).
5. **Lemma `descent-lem2` (Section 4.3):** for `p ∈ [0, 1)`, `β, β̃ ∈ (0, 1)`,
   and `r = (1 - p) β / (1 - β)`, `Re hCol p β̃ (p - r e^{iθ})` has derivative
   `-sin θ / (β / (1 - β) + (1 - β) / β + 2 cos θ)` (correcting the two sign
   typos in the proof display), is strictly decreasing on `(0, π)`, and is
   strictly increasing on `(-π, 0)`.
6. **Lemma `Taylor2` (Section 4.3):** for `p ∈ [0, 1)`, `β ∈ (0, 1)`, and
   `uc = (p - β) / (1 - β)`, `hColReal p β` has derivative
   `(1 - β) * (u - uc) / ((1 - u)(p - u))` on `(-∞, p)` (correcting the missing
   factor `1 - β` in the proof display), attains a unique strict minimum
   on `(-∞, p)` at `uc`, has second derivative `(1 - β)^3 / (β (1 - p)^2)` at
   `uc`, and satisfies a uniform cubic Taylor remainder bound on any convex
   compact `D ⊆ {z | 1 - z ∈ slitPlane ∧ p - z ∈ slitPlane}` containing `uc`
   (correcting `z ∈ D` to `u ∈ D`, strict `<` to `≤`, missing norm bars, and
   branch-cut domain).
7. **Lemma `gaussian` corrected and refuted (Section 4.2):** for every `k ≥ 1`,
   `σ > 0`, and `x : Fin k → ℝ`, the `k`-fold imaginary-axis Vandermonde
   Gaussian integral equals
   `(2π)^(-k/2) * σ^(-k(k+1)/2) * (∏ i, exp(-x_i^2 / 2)) * ∏_{i<j} (x_i - x_j)`.
   The paper's displayed exponent `σ^(-k(k+1))` is explicitly refuted at
   `k = 1, σ = 2, x = 0`.
8. **Proposition `uniconv` (Section 5.2):** defining `G_λ^{(0,-p)}` recursively
   by the branching rule of Proposition `Gbranch` (`Gone`), for `p ∈ [0, 1)`,
   `n : ℕ`, and `r ∈ (0, 1)`, `G_λ^{(0,-p)}(1^n)` is strictly positive real,
   `‖G_λ^{(0,-p)}(z) / G_λ^{(0,-p)}(1^n)‖ ≤ r^|λ| ((1 + p r)/(1 - p))^(n^2)` on
   `∀ i, ‖z i‖ ≤ r`, `∑' λ : PartN n, r^|λ| = ∏_{i=1}^n (1 - r^i)⁻¹`, and
   `∑' λ, c λ * G_λ^{(0,-p)}(z) / G_λ^{(0,-p)}(1^n)` is summable and converges
   uniformly over `∀ λ, ‖c λ‖ ≤ 1` and `∀ i, ‖z i‖ ≤ r` (correcting the
   statement's `G^p_k` to `G^p_n` and the proof's `r(μ / μ̄)` to `r(μ / λ̄)`).

## Conventions and what is not covered

- `coeff` and conjunct 1 match `statements/arxiv-2510.23430.lean` verbatim.
- `PartN n` models partitions of length at most `n` as antitone `Fin n → ℕ`.
- `Complex.log` is Mathlib's principal branch on `Complex.slitPlane`.
- The imaginary-axis contour integral `∫_{iℝ} dv_i / (2πi)` is parametrized by
  `v_i = I * t_i` (`t_i : ℝ`), so `dv_i / (2πi) = dt_i / (2π)`.
- Not covered: the full steepest-descent asymptotics (Theorems `steeptheo1`,
  `steeptheo2`, `gtheo`), Theorems `coherent-thm`, `limittheo`, and
  `Theorem_extreme`, contour integral formulas (Proposition `Gintl`, Corollary
  `Gint2`), and the open exhaustion problem for the Martin boundary of discrete
  TASEP (Section 6).
-/

open Filter Topology MeasureTheory

namespace OMA.S_arxiv_2510_23430_c2

/-- The coefficient of `z^(m+1)`: `(y - x) * y^m / (1 + y)^(m + 2)`. -/
noncomputable def coeff (x y : ℝ) (m : ℕ) : ℝ := (y - x) * y ^ m / (1 + y) ^ (m + 2)

/-- A single factor `(1 - x(z - 1)) / (1 - y(z - 1))` with `-1 ≤ x ≤ p/(1-p)`, `y ≥ 0`, `y ≥ x`. -/
def IsBasicFactor (p : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ x y : ℝ, -1 ≤ x ∧ x ≤ p / (1 - p) ∧ 0 ≤ y ∧ x ≤ y ∧
    ∀ z : ℂ, f z = (1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1))

/-- Finite products of basic factors from equation `Phik`. -/
def InFApprox (p : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (gs : Fin n → ℂ → ℂ), (∀ i, IsBasicFactor p (gs i)) ∧
    ∀ z : ℂ, f z = ∏ i, gs i z

/-- The space `ℱ` of uniform limits on the closed unit disk of functions in `InFApprox p`. -/
def InF (p : ℝ) (Φ : ℂ → ℂ) : Prop :=
  ∃ Fs : ℕ → ℂ → ℂ, (∀ k, InFApprox p (Fs k)) ∧
    TendstoUniformlyOn Fs Φ atTop (Metric.closedBall (0 : ℂ) 1)

/-- Complex row phase function `h_β(u) = -log(1 - u) - β log(u)` from Section 4.2. -/
noncomputable def hRow (β : ℝ) (u : ℂ) : ℂ :=
  -Complex.log (1 - u) - (β : ℂ) * Complex.log u

/-- Real row phase function `h_α(x) = -log(1 - x) - α log(x)` on `(0, 1)`. -/
noncomputable def hRowReal (α x : ℝ) : ℝ :=
  -Real.log (1 - x) - α * Real.log x

/-- Complex column phase function `h_β(u) = log(1 - u) - β log(p - u)` from Section 4.3. -/
noncomputable def hCol (p β : ℝ) (u : ℂ) : ℂ :=
  Complex.log (1 - u) - (β : ℂ) * Complex.log ((p : ℂ) - u)

/-- Real column phase function `h_β(x) = log(1 - x) - β log(p - x)` on `(-∞, p)`. -/
noncomputable def hColReal (p β x : ℝ) : ℝ :=
  Real.log (1 - x) - β * Real.log (p - x)

/-- Strictly ordered index pairs `(i, j)` with `i < j` in `Fin k`. -/
def strictPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun q => q.1 < q.2

/-- The `k`-fold imaginary-axis Vandermonde Gaussian integral from Lemma `gaussian`. -/
noncomputable def gaussianVandermondeIntegral (k : ℕ) (σ : ℝ) (x : Fin k → ℝ) : ℂ :=
  ∫ t : Fin k → ℝ,
    Complex.exp (∑ i : Fin k,
      (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t i : ℂ)) +
        (σ : ℂ) ^ 2 * (Complex.I * (t i : ℂ)) ^ 2 / 2)) *
    (∏ q ∈ strictPairs k, (Complex.I * ((t q.1 : ℂ) - (t q.2 : ℂ)))) /
    ((2 * Real.pi : ℝ) : ℂ) ^ k

/-- Partitions of length at most `n`, represented as antitone tuples `Fin n → ℕ`. -/
abbrev PartN (n : ℕ) : Type := { l : Fin n → ℕ // Antitone l }

/-- Weight `|λ| = ∑ i, λ_i` of a partition in `PartN n`. -/
def partWeight {n : ℕ} (l : PartN n) : ℕ := ∑ i : Fin n, l.val i

/-- Interlacing relation `μ ⪯ λ` between `μ : PartN n` and `λ : PartN (n + 1)`. -/
def Interlaces {n : ℕ} (μ : PartN n) (l : PartN (n + 1)) : Prop :=
  ∀ i : Fin n, l.val i.succ ≤ μ.val i ∧ μ.val i ≤ l.val i.castSucc

noncomputable instance instDecidableInterlaces {n : ℕ} (μ : PartN n) (l : PartN (n + 1)) :
    Decidable (Interlaces μ l) :=
  Classical.propDecidable _

/-- Number of nonempty rows `r(μ / λ̄)` where `λ̄ = (λ_2, ..., λ_{n+1})`. -/
def skewRowCount {n : ℕ} (μ : PartN n) (l : PartN (n + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => l.val i.succ < μ.val i).card

/-- Single-variable skew Grothendieck weight `G_{λ/μ}^{(0, -p)}(x)` from equation `Gone`. -/
noncomputable def skewG (p : ℝ) {n : ℕ} (μ : PartN n) (l : PartN (n + 1)) (x : ℂ) : ℂ :=
  if Interlaces μ l then
    x ^ (partWeight l - partWeight μ) * (1 - (p : ℂ) * x) ^ skewRowCount μ l
  else 0

/-- The finite set of partitions `μ : PartN n` interlacing `l : PartN (n + 1)`. -/
noncomputable def interlacingSet {n : ℕ} (l : PartN (n + 1)) : Finset (PartN n) :=
  let box : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun i : Fin n => Finset.Icc (l.val i.succ) (l.val i.castSucc)
  box.attach.filterMap
    (fun f =>
      if h : Antitone f.val then
        some ⟨f.val, h⟩
      else none)
    (fun _ _ _ h1 h2 => by
      split_ifs at h1 h2 <;> simp_all [Subtype.ext_iff])

/-- Stable Grothendieck polynomial `G_λ^{(0, -p)}(z_1, ..., z_n)` via Proposition `Gbranch`. -/
noncomputable def stableG (p : ℝ) : ∀ {n : ℕ}, PartN n → (Fin n → ℂ) → ℂ
  | 0, _, _ => 1
  | _ + 1, l, z =>
    ∑ μ ∈ interlacingSet l,
      skewG p μ l (z (Fin.last _)) * stableG p μ (fun i => z i.castSucc)

/-- Eight-part formalization of results (and corrected errors) from arXiv:2510.23430. -/
theorem main :
    -- 1. Parent display verbatim (Section 3.2, proof of Proposition topologicalprop)
    (∀ p x y : ℝ, 0 ≤ p → p < 1 → -1 ≤ x → x ≤ p / (1 - p) → 0 ≤ y → x ≤ y →
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        HasSum (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1))
          ((1 - x * (z - 1)) / (1 - y * (z - 1)) - (1 + x) / (1 + y))) ∧
      (∀ m : ℕ, 0 ≤ coeff x y m)) ∧
    -- 2. Proposition topologicalprop (Section 3.2)
    (∀ (p : ℝ) (Φ : ℂ → ℂ), 0 ≤ p → p < 1 → InF p Φ →
      ∃ a : ℕ → ℝ,
        (∀ m : ℕ, 0 ≤ a m) ∧
        Summable a ∧
        ∑' m : ℕ, a m ≤ 1 ∧
        (∀ m : ℕ, (a m : ℂ) = iteratedDeriv m Φ 0 / (m.factorial : ℂ)) ∧
        TendstoUniformlyOn (fun N z => ∑ m ∈ Finset.range N, (a m : ℂ) * z ^ m) Φ
          atTop (Metric.closedBall (0 : ℂ) 1)) ∧
    -- 3. Lemma descent-lem1 with corrected derivative (Section 4.2)
    (∀ α β : ℝ, 0 < α → 0 < β →
      let r : ℝ := α / (1 + α)
      let g : ℝ → ℝ := fun θ => (hRow β ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re
      (∀ θ : ℝ, HasDerivAt g (-(r * Real.sin θ) / (1 + r ^ 2 - 2 * r * Real.cos θ)) θ) ∧
      StrictAntiOn g (Set.Ioo 0 Real.pi) ∧
      StrictMonoOn g (Set.Ioo (-Real.pi) 0)) ∧
    -- 4. Lemma Taylor1 with corrected part (3) (Section 4.2)
    (∀ α : ℝ, 0 < α →
      let uc : ℝ := α / (1 + α)
      0 < uc ∧ uc < 1 ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (hRowReal α) ((1 + α) / (u * (1 - u)) * (u - uc)) u) ∧
      deriv (hRowReal α) uc = 0 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ uc → hRowReal α uc < hRowReal α x) ∧
      HasDerivAt (deriv (hRowReal α)) ((1 + α) ^ 3 / α) uc) ∧
    (∀ D : Set ℂ, Convex ℝ D → IsCompact D →
      (∀ z ∈ D, z ∈ Complex.slitPlane ∧ (1 : ℂ) - z ∈ Complex.slitPlane) →
      ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 0 < α →
        let uc : ℝ := α / (1 + α)
        (uc : ℂ) ∈ D → ∀ u ∈ D,
          ‖hRow α u - hRow α (uc : ℂ) -
            (((1 + α) ^ 3 / (2 * α) : ℝ) : ℂ) * (u - (uc : ℂ)) ^ 2‖ ≤
            K * ‖u - (uc : ℂ)‖ ^ 3) ∧
    -- 5. Lemma descent-lem2 with corrected derivative (Section 4.3)
    (∀ p β βt : ℝ, 0 ≤ p → p < 1 → 0 < β → β < 1 → 0 < βt → βt < 1 →
      let r : ℝ := (1 - p) * β / (1 - β)
      let g : ℝ → ℝ := fun θ =>
        (hCol p βt ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re
      (∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
        HasDerivAt g (-Real.sin θ / (β / (1 - β) + (1 - β) / β + 2 * Real.cos θ)) θ) ∧
      StrictAntiOn g (Set.Ioo 0 Real.pi) ∧
      StrictMonoOn g (Set.Ioo (-Real.pi) 0)) ∧
    -- 6. Lemma Taylor2 with corrected part (3) (Section 4.3)
    (∀ p β : ℝ, 0 ≤ p → p < 1 → 0 < β → β < 1 →
      let uc : ℝ := (p - β) / (1 - β)
      uc < p ∧
      (∀ u : ℝ, u < p → HasDerivAt (hColReal p β) ((1 - β) * (u - uc) / ((1 - u) * (p - u))) u) ∧
      deriv (hColReal p β) uc = 0 ∧
      (∀ x : ℝ, x < p → x ≠ uc → hColReal p β uc < hColReal p β x) ∧
      HasDerivAt (deriv (hColReal p β)) ((1 - β) ^ 3 / (β * (1 - p) ^ 2)) uc) ∧
    (∀ (p : ℝ) (D : Set ℂ), 0 ≤ p → p < 1 → Convex ℝ D → IsCompact D →
      (∀ z ∈ D, (1 : ℂ) - z ∈ Complex.slitPlane ∧ (p : ℂ) - z ∈ Complex.slitPlane) →
      ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 0 < β → β < 1 →
        let uc : ℝ := (p - β) / (1 - β)
        (uc : ℂ) ∈ D → ∀ u ∈ D,
          ‖hCol p β u - hCol p β (uc : ℂ) -
            (((1 - β) ^ 3 / (2 * β * (1 - p) ^ 2) : ℝ) : ℂ) * (u - (uc : ℂ)) ^ 2‖ ≤
            K * ‖u - (uc : ℂ)‖ ^ 3) ∧
    -- 7. Lemma gaussian corrected identity and refutation of sigma^(-k(k+1))
    (∀ (k : ℕ) (σ : ℝ) (x : Fin k → ℝ), 1 ≤ k → 0 < σ →
      gaussianVandermondeIntegral k σ x =
        (((2 * Real.pi) ^ (-(k : ℝ) / 2) *
          σ ^ (-((k * (k + 1) / 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
        (∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2))) *
        (∏ q ∈ strictPairs k, ((x q.1 : ℂ) - (x q.2 : ℂ)))) ∧
    (gaussianVandermondeIntegral 1 2 (fun _ => 0) ≠
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (2 : ℝ) ^ (-((1 * (1 + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
      (∏ i : Fin 1, Complex.exp (-(((0 : ℝ) : ℂ) ^ 2 / 2))) *
      (∏ q ∈ strictPairs 1, (((0 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)))) ∧
    -- 8. Proposition uniconv (Section 5.2)
    (∀ (p : ℝ) (n : ℕ) (r : ℝ), 0 ≤ p → p < 1 → 0 < r → r < 1 →
      (∀ l : PartN n, 0 < (stableG p l (fun _ => 1)).re ∧ (stableG p l (fun _ => 1)).im = 0) ∧
      (∀ (l : PartN n) (z : Fin n → ℂ), (∀ i, ‖z i‖ ≤ r) →
        ‖stableG p l z / stableG p l (fun _ => 1)‖ ≤
          r ^ partWeight l * ((1 + p * r) / (1 - p)) ^ (n * n)) ∧
      Summable (fun l : PartN n => r ^ partWeight l) ∧
      (∑' l : PartN n, r ^ partWeight l = ∏ i : Fin n, (1 - r ^ (i.val + 1))⁻¹) ∧
      (∀ (c : PartN n → ℂ) (z : Fin n → ℂ), (∀ l, ‖c l‖ ≤ 1) → (∀ i, ‖z i‖ ≤ r) →
        Summable (fun l : PartN n => c l * (stableG p l z / stableG p l (fun _ => 1)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ F : Finset (PartN n),
        ∀ (c : PartN n → ℂ) (z : Fin n → ℂ) (G : Finset (PartN n)),
          (∀ l, ‖c l‖ ≤ 1) → (∀ i, ‖z i‖ ≤ r) → F ⊆ G →
          ‖(∑' l : PartN n, c l * (stableG p l z / stableG p l (fun _ => 1))) -
            ∑ l ∈ G, c l * (stableG p l z / stableG p l (fun _ => 1))‖ < ε)) := by
  sorry

end OMA.S_arxiv_2510_23430_c2
