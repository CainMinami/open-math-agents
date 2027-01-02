-- corrects: mo-107013-c2
import Mathlib

/-!
# Reconstructing Birth-Death Processes from Classical Orthogonal Polynomials
https://mathoverflow.net/questions/107013

This edition extends `mo-107013-c2` by formalizing the general reconstruction method and the
full classical Bochner classification, together with the four-way correspondence connecting
orthogonal polynomials, birth-death processes, lattice paths, and continued fractions.

What was missing in `mo-107013-c2`:
1. The general reconstruction theorem: given any orthogonal polynomial family satisfying a
   three-term recurrence `y * P n y = a n * P (n+1) y + b n * P n y + c n * P (n-1) y`
   (`P 0 = 1`, `c 0 = 0`, `a n ≠ 0`, `0 < a n * c (n+1)`), an affine spectral change of
   variable `y = a₀ - s * x` (`s ≠ 0`) and per-degree rescaling `Q n x = scale n * P n (a₀ - s * x)`
   yield a Karlin-McGregor birth-death process if and only if `P n a₀ ≠ 0` and
   `0 < a n * P (n+1) a₀ / (s * P n a₀)` for all `n`. Moreover, `scale`, the birth and death
   rates `lam, mu`, and the potential coefficients `piCoeff lam mu` are uniquely determined
   by explicit formulas.
2. The general uniformizable four-way framework: for any birth-death process with bounded
   total jump rates `lam n + mu n ≤ M` (`M > 0`), the embedded Motzkin lattice-path walk
   and its Poisson-subordinated continuous-time transition kernel satisfy stochasticity,
   reversibility, the Chapman-Kolmogorov semigroup law, both the Kolmogorov backward and
   forward equations, convergence of both the discrete-time Motzkin continued fraction and
   the continuous-time Laplace-transform Stieltjes-Jacobi continued fraction, and the
   Karlin-McGregor spectral integral representation for any orthogonality probability
   measure supported on `[0, M]`.
3. The full classical continuous orthogonal polynomial families:
   - General Jacobi polynomials `P_n^(α,β)` for all `α > -1`, `β > -1`: explicit
     uniformizable birth-death rates, Beta spectral measure on `[0, 1]`, full four-way
     correspondence, and explicit specialization at `α = β = 0` recovering the unit-rate
     Legendre process of `mo-107013-c2`.
   - Generalized Laguerre polynomials `L_n^(α)` for all `α > -1`: explicit unbounded-rate
     linear birth-death process with immigration (`lam n = n + α + 1`, `mu n = n`), Gamma
     spectral measure on `(0, ∞)`, Karlin-McGregor transition kernel with explicit closed
     form, nonnegativity, stochasticity, reversibility, Chapman-Kolmogorov, Kolmogorov
     backward and forward equations, and convergence of the Laplace-transform continued
     fraction.
   - Probabilists' Hermite polynomials `He_n`: satisfy a three-term recurrence, yet admit
     no Karlin-McGregor birth-death representation under any nondegenerate affine change of
     variable and per-degree rescaling (reusing the sign-obstruction formulation of
     `mo-107013-c2`).

References:
- S. Karlin and J. L. McGregor (1957), The differential equations of birth-and-death
  processes, and the Stieltjes moment problem, Trans. Amer. Math. Soc. 85, 489-546.
- P. Flajolet and F. Guillemin (2000), The formal theory of birth-and-death processes,
  lattice path combinatorics and continued fractions, Adv. in Appl. Probab. 32, 750-778.
-/

namespace OMA.S_mo_107013_c3
noncomputable section
open Filter MeasureTheory
open scoped Topology

/-- Karlin-McGregor three-term recurrence for birth-death polynomials on `[0, ∞)`. -/
def KM (Q : ℕ → ℝ → ℝ) (lam mu : ℕ → ℝ) : Prop :=
  Q 0 = (fun _ => 1) ∧ mu 0 = 0 ∧ (∀ n, 0 < lam n) ∧ (∀ n, 0 < mu (n + 1)) ∧
  ∀ n x, lam n * Q (n + 1) x + (x - lam n - mu n) * Q n x + mu n * Q (n - 1) x = 0

/-- General three-term recurrence for a family of orthogonal polynomials. -/
def ThreeTermRec (P : ℕ → ℝ → ℝ) (a b c : ℕ → ℝ) : Prop :=
  P 0 = (fun _ => 1) ∧ c 0 = 0 ∧ (∀ n, a n ≠ 0) ∧ (∀ n, 0 < a n * c (n + 1)) ∧
  ∀ n y, y * P n y = a n * P (n + 1) y + b n * P n y + c n * P (n - 1) y

/-- Potential (speed-measure) coefficients `π_0 = 1`, `π_n = (λ_0 ⋯ λ_{n-1}) / (μ_1 ⋯ μ_n)`. -/
def piCoeff (lam mu : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => piCoeff lam mu n * (lam n / mu (n + 1))

/-- Weighted `k`-step Motzkin lattice paths from state `m` to state `n` for a uniformizable
birth-death process with rates `lam, mu` and uniformization rate `M`. -/
def walk (lam mu : ℕ → ℝ) (M : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, m, n => if m = n then 1 else 0
  | k + 1, m, n =>
    (lam m / M) * walk lam mu M k (m + 1) n +
    (1 - (lam m + mu m) / M) * walk lam mu M k m n +
    (mu m / M) * walk lam mu M k (m - 1) n

/-- Continuous-time transition probability via Poisson subordination of `walk`. -/
def transition (lam mu : ℕ → ℝ) (M t : ℝ) (m n : ℕ) : ℝ :=
  ∑' k : ℕ, (Real.exp (-(M * t)) * ((M * t) ^ k / k.factorial)) * walk lam mu M k m n

/-- Height-`h` discrete-time Motzkin continued fraction starting at level `i`. -/
def walkFrac (lam mu : ℕ → ℝ) (M z : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h + 1, i =>
    1 / (1 - z * (1 - (lam i + mu i) / M) -
      z ^ 2 * (lam i / M) * (mu (i + 1) / M) * walkFrac lam mu M z h (i + 1))

/-- Height-`h` Stieltjes-Jacobi continued fraction starting at level `i` for the Laplace
transform of the return probability `P_{0,0}(t)`. -/
def jfrac (lam mu : ℕ → ℝ) (s : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h + 1, i =>
    1 / (s + lam i + mu i - lam i * mu (i + 1) * jfrac lam mu s h (i + 1))

/-- Generalized binomial coefficient `r * (r - 1) * ⋯ * (r - k + 1) / k!`. -/
def gBinom (r : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (r - (j : ℝ))) / (k.factorial : ℝ)

/-- General Jacobi polynomials `P_n^(α,β)(y)`. -/
def jacobi (α β : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
      ((y - 1) / 2) ^ k * ((y + 1) / 2) ^ (n - k)

/-- Three-term recurrence coefficients for Jacobi polynomials `P_n^(α,β)`. -/
def jacobiA (α β : ℝ) : ℕ → ℝ
  | 0 => 2 / (α + β + 2)
  | n + 1 => 2 * ((n + 1 : ℝ) + 1) * ((n + 1 : ℝ) + α + β + 1) /
      ((2 * (n + 1 : ℝ) + α + β + 1) * (2 * (n + 1 : ℝ) + α + β + 2))

def jacobiB (α β : ℝ) : ℕ → ℝ
  | 0 => (β - α) / (α + β + 2)
  | n + 1 => (β ^ 2 - α ^ 2) /
      ((2 * (n + 1 : ℝ) + α + β) * (2 * (n + 1 : ℝ) + α + β + 2))

def jacobiC (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * ((n + 1 : ℝ) + α) * ((n + 1 : ℝ) + β) /
      ((2 * (n + 1 : ℝ) + α + β) * (2 * (n + 1 : ℝ) + α + β + 1))

/-- Normalized Jacobi birth-death polynomials `Q_n^(α,β)(x) = P_n^(α,β)(1 - 2x) / P_n^(α,β)(1)`. -/
def jacobiQ (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  jacobi α β n (1 - 2 * x) / gBinom ((n : ℝ) + α) n

/-- Birth and death rates associated to Jacobi polynomials `P_n^(α,β)` on `[0, 1]`. -/
def jacobiLam (α β : ℝ) : ℕ → ℝ
  | 0 => (α + 1) / (α + β + 2)
  | n + 1 => ((n + 1 : ℝ) + α + 1) * ((n + 1 : ℝ) + α + β + 1) /
      ((2 * (n + 1 : ℝ) + α + β + 1) * (2 * (n + 1 : ℝ) + α + β + 2))

def jacobiMu (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((n + 1 : ℝ) * ((n + 1 : ℝ) + β)) /
      ((2 * (n + 1 : ℝ) + α + β) * (2 * (n + 1 : ℝ) + α + β + 1))

/-- Normalized Beta(α + 1, β + 1) spectral density on `(0, 1)`. -/
def betaWeight (α β x : ℝ) : ℝ :=
  x ^ α * (1 - x) ^ β / (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2))

/-- Legendre polynomials `P_n(y)` and unit-rate Legendre birth-death rates (from `mo-107013-c2`). -/
def leg : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | n + 2, y => ((2 * (n + 1 : ℝ) + 1) * y * leg (n + 1) y -
      (n + 1 : ℝ) * leg n y) / (n + 2 : ℝ)

def legBirth (n : ℕ) : ℝ := ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)
def legDeath (n : ℕ) : ℝ := (n : ℝ) / (2 * (n : ℝ) + 1)

/-- Generalized Laguerre polynomials `L_n^(α)(x)`. -/
def laguerre (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) * (x ^ k / (k.factorial : ℝ))

/-- Normalized Laguerre birth-death polynomials `Q_n^(α)(x) = L_n^(α)(x) / L_n^(α)(0)`. -/
def laguerreQ (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  laguerre α n x / gBinom ((n : ℝ) + α) n

/-- Linear birth-death-with-immigration rates associated to Laguerre polynomials `L_n^(α)`. -/
def laguerreLam (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) + α + 1
def laguerreMu (n : ℕ) : ℝ := (n : ℝ)

/-- Karlin-McGregor spectral transition kernel for the Laguerre birth-death process. -/
def laguerreTransition (α t : ℝ) (m n : ℕ) : ℝ :=
  piCoeff (laguerreLam α) laguerreMu n *
    ∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-t * x) * (laguerreQ α m x * laguerreQ α n x) *
        (Real.exp (-x) * x ^ α / Real.Gamma (α + 1))

/-- Probabilists' Hermite polynomials `He_n(y)`. -/
def herm : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | n + 2, y => y * herm (n + 1) y - (n + 1 : ℝ) * herm n y

theorem main :
    /- 1. General reconstruction theorem: necessary and sufficient criterion, uniqueness, and
       explicit formulas for `scale`, `lam`, `mu`, and `piCoeff`. -/
    (∀ (P : ℕ → ℝ → ℝ) (a b c : ℕ → ℝ), ThreeTermRec P a b c →
      ∀ (a₀ s : ℝ), s ≠ 0 →
        ((∃ (scale lam mu : ℕ → ℝ), KM (fun n x => scale n * P n (a₀ - s * x)) lam mu) ↔
          (∀ n, P n a₀ ≠ 0 ∧ 0 < a n * P (n + 1) a₀ / (s * P n a₀))) ∧
        (∀ (scale lam mu : ℕ → ℝ), KM (fun n x => scale n * P n (a₀ - s * x)) lam mu →
          ∀ n, P n a₀ ≠ 0 ∧
            scale n = 1 / P n a₀ ∧
            lam n = a n * P (n + 1) a₀ / (s * P n a₀) ∧
            mu n = c n * P (n - 1) a₀ / (s * P n a₀) ∧
            piCoeff lam mu n = (P n a₀) ^ 2 * ∏ k ∈ Finset.range n, (a k / c (k + 1)))) ∧
    /- 2. General uniformizable four-way bridge: lattice paths, transition semigroup,
       Kolmogorov backward & forward equations, discrete & Laplace continued fractions,
       and Karlin-McGregor spectral integral for any orthogonality measure on `[0, M]`. -/
    (∀ (lam mu : ℕ → ℝ) (M : ℝ),
      mu 0 = 0 → (∀ n, 0 < lam n) → (∀ n, 0 < mu (n + 1)) →
      0 < M → (∀ n, lam n + mu n ≤ M) →
      (∀ k m, HasSum (walk lam mu M k m) 1 ∧ ∀ n, 0 ≤ walk lam mu M k m n) ∧
      (∀ k m n, piCoeff lam mu m * walk lam mu M k m n =
        piCoeff lam mu n * walk lam mu M k n m) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m, HasSum (transition lam mu M t m) 1 ∧
        ∀ n, 0 ≤ transition lam mu M t m n) ∧
      (∀ m n, transition lam mu M 0 m n = if m = n then 1 else 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n, piCoeff lam mu m * transition lam mu M t m n =
        piCoeff lam mu n * transition lam mu M t n m) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ m n,
        HasSum (fun i => transition lam mu M s m i * transition lam mu M t i n)
          (transition lam mu M (s + t) m n)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        HasDerivWithinAt (fun u => transition lam mu M u m n)
          (lam m * (transition lam mu M t (m + 1) n - transition lam mu M t m n) +
            mu m * (transition lam mu M t (m - 1) n - transition lam mu M t m n))
          (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        HasDerivWithinAt (fun u => transition lam mu M u m n)
          ((if n = 0 then 0 else lam (n - 1) * transition lam mu M t m (n - 1)) -
            (lam n + mu n) * transition lam mu M t m n +
            mu (n + 1) * transition lam mu M t m (n + 1))
          (Set.Ici 0) t) ∧
      (∀ z : ℝ, 0 ≤ z → z < 1 →
        Tendsto (fun h => walkFrac lam mu M z h 0) atTop
          (𝓝 (∑' k : ℕ, z ^ k * walk lam mu M k 0 0))) ∧
      (∀ s : ℝ, 0 < s →
        Tendsto (fun h => jfrac lam mu s h 0) atTop
          (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * transition lam mu M t 0 0))) ∧
      (∀ (Q : ℕ → ℝ → ℝ) (ν : Measure ℝ),
        KM Q lam mu → IsProbabilityMeasure ν → ν (Set.Icc 0 M)ᶜ = 0 →
        (∀ m n, (∫ x, Q m x * Q n x ∂ν) = if m = n then 1 / piCoeff lam mu n else 0) →
        (∀ k m n, walk lam mu M k m n =
          piCoeff lam mu n * ∫ x, (1 - x / M) ^ k * (Q m x * Q n x) ∂ν) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ m n, transition lam mu M t m n =
          piCoeff lam mu n * ∫ x, Real.exp (-t * x) * (Q m x * Q n x) ∂ν))) ∧
    /- 3. General Jacobi family (α > -1, β > -1) and explicit Legendre (α = β = 0) specialization. -/
    (∀ (α β : ℝ), -1 < α → -1 < β →
      ThreeTermRec (jacobi α β) (jacobiA α β) (jacobiB α β) (jacobiC α β) ∧
      KM (jacobiQ α β) (jacobiLam α β) (jacobiMu α β) ∧
      (∀ n, jacobiLam α β n + jacobiMu α β n ≤ 1) ∧
      (∀ k m n, walk (jacobiLam α β) (jacobiMu α β) 1 k m n =
        piCoeff (jacobiLam α β) (jacobiMu α β) n *
          ∫ x in (0 : ℝ)..1, (1 - x) ^ k * (jacobiQ α β m x * jacobiQ α β n x) *
            betaWeight α β x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n, transition (jacobiLam α β) (jacobiMu α β) 1 t m n =
        piCoeff (jacobiLam α β) (jacobiMu α β) n *
          ∫ x in (0 : ℝ)..1, Real.exp (-t * x) * (jacobiQ α β m x * jacobiQ α β n x) *
            betaWeight α β x)) ∧
    ((∀ n y, jacobi 0 0 n y = leg n y) ∧
      KM (fun n x => leg n (1 - x)) legBirth legDeath ∧
      (∀ n, legBirth n + legDeath n = 1) ∧
      (∀ k m n, walk legBirth legDeath 1 k m n =
        ((2 * (n : ℝ) + 1) / 2) * ∫ y in (-1 : ℝ)..1, y ^ k * (leg m y * leg n y)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n, transition legBirth legDeath 1 t m n =
        ((2 * (n : ℝ) + 1) / 2) *
          ∫ y in (-1 : ℝ)..1, Real.exp (-t * (1 - y)) * (leg m y * leg n y))) ∧
    /- 4. Generalized Laguerre family (α > -1): linear birth-death process with immigration. -/
    (∀ (α : ℝ), -1 < α →
      ThreeTermRec (laguerre α)
        (fun n => -((n : ℝ) + 1))
        (fun n => 2 * (n : ℝ) + α + 1)
        (fun n => if n = 0 then 0 else -((n : ℝ) + α)) ∧
      KM (laguerreQ α) (laguerreLam α) laguerreMu ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        laguerreTransition α t m n =
          ∑ j ∈ Finset.range (min m n + 1),
            (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
              (t ^ (m + n - 2 * j) / (1 + t) ^ ((m + n : ℝ) + α + 1))) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m, HasSum (laguerreTransition α t m) 1 ∧
        ∀ n, 0 ≤ laguerreTransition α t m n) ∧
      (∀ m n, laguerreTransition α 0 m n = if m = n then 1 else 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        piCoeff (laguerreLam α) laguerreMu m * laguerreTransition α t m n =
          piCoeff (laguerreLam α) laguerreMu n * laguerreTransition α t n m) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ m n,
        HasSum (fun i => laguerreTransition α s m i * laguerreTransition α t i n)
          (laguerreTransition α (s + t) m n)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        HasDerivWithinAt (fun u => laguerreTransition α u m n)
          (laguerreLam α m * (laguerreTransition α t (m + 1) n - laguerreTransition α t m n) +
            laguerreMu m * (laguerreTransition α t (m - 1) n - laguerreTransition α t m n))
          (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        HasDerivWithinAt (fun u => laguerreTransition α u m n)
          ((if n = 0 then 0 else laguerreLam α (n - 1) * laguerreTransition α t m (n - 1)) -
            (laguerreLam α n + laguerreMu n) * laguerreTransition α t m n +
            laguerreMu (n + 1) * laguerreTransition α t m (n + 1))
          (Set.Ici 0) t) ∧
      (∀ s : ℝ, 0 < s →
        Tendsto (fun h => jfrac (laguerreLam α) laguerreMu s h 0) atTop
          (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * laguerreTransition α t 0 0)))) ∧
    /- 5. Probabilists' Hermite polynomials: three-term recurrence and impossibility on `[0, ∞)`. -/
    (ThreeTermRec herm (fun _ => 1) (fun _ => 0) (fun n => (n : ℝ)) ∧
      ¬ ∃ (a₀ s : ℝ) (scale lam mu : ℕ → ℝ), s ≠ 0 ∧
        KM (fun n x => scale n * herm n (a₀ - s * x)) lam mu) := by sorry

end
end OMA.S_mo_107013_c3
