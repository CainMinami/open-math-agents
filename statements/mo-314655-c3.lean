-- corrects: mo-314655-c2
import Mathlib

/-!
# Explicit solutions of the delay PDE `∂_t f = Φ(x) f + Ψ(x) f(t, x - α)`

Source: https://mathoverflow.net/questions/314655/delay-equations

The question asks for an explicit formula solving the delay partial differential equation
`∂_t f(t, x) = Φ(x) f(t, x) + Ψ(x) f(t, x - α)` with `f(0, x) = 1`, `f(t, 0) = 1`,
`Φ(x) = e^{-x} + e^x - 2`, `Ψ(x) = 1 - e^{-x}`, and delay `α ∈ ℝ`, or equivalently an
explicit formula for the Laplace transform `U(s, x)` satisfying
`s U(s, x) - 1 = Φ(x) U(s, x) + Ψ(x) U(s, x - α)`.

How `mo-314655-c3` fixes the mathematical gaps in `mo-314655-c2`:
1. `mo-314655-c2` stated only an existential global solution `∃ f` with an existential
   Borel-cutoff scaling `∃ d : ℕ → ℝ` and an implicit `ContDiffBump` cutoff, omitted
   explicit formulas for `α = 0` and for `x / α < -1`, and did not address the
   Laplace-domain equation or its inversion.
2. Here every object is defined explicitly with no existential witnesses:
   - `laplaceSol α s x` gives the explicit closed form `(s - (Φ x + Ψ x))⁻¹` for `α = 0`
     and the unconditionally convergent series `∑' k, laplaceTerm α s x k` for `α ≠ 0`
     on all `x ∈ ℝ` and non-pole `s`, solving `s U - 1 = Φ U + Ψ U(x - α)` and
     `U(s, 0) = s⁻¹`.
   - `invSol α t x` is the explicit cutoff-free term-by-term inverse Laplace series
     `∑' k, invTerm α t x k` built from iterated exponential convolutions `invKernel`.
     Each term has exact Laplace transform `laplaceTerm α s x k`; the series converges
     globally and matches `laplaceSol` via the Laplace integral for `α = 0` (all `x`) and
     on the entire lattice `x = n * α` (`n : ℕ`, where the series terminates); and it
     converges globally on the half-plane `t ≤ 0`, `x ∈ ℝ` for all `α ∈ ℝ` as a cutoff-free
     solution of the PDE and both side conditions.
   - `globalSol α t x` upgrades the global orbit-recursion construction of `mo-314655-c2`
     (reusing its jet/Duhamel/backward-orbit architecture) by replacing `ContDiffBump` and
     the existential scaling `d` with the explicit elementary bump function `bump` (built
     directly from `expGlue u = if u ≤ 0 then 0 else exp (-u⁻¹)`) and explicit scaling
     `borelScale`, supplying explicit formulas for all four regimes (`α = 0`,
     `-1 ≤ x / α < 0`, `0 ≤ x / α`, and `x / α < -1`), and proving agreement with
     `invSol` on `x = n * α`.
-/

namespace OMA.S_mo_314655_c3

noncomputable section

def Φ (x : ℝ) : ℝ := Real.exp (-x) + Real.exp x - 2

def Ψ (x : ℝ) : ℝ := 1 - Real.exp (-x)

/-- `k`-th term of the iterated Laplace-domain series for `U(s, x)`. -/
def laplaceTerm (α s x : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))) /
    (s - Φ (x - (k : ℝ) * α))

/-- Explicit Laplace-domain solution `U(α, s, x)` for all `α, s, x ∈ ℝ`. -/
def laplaceSol (α s x : ℝ) : ℝ :=
  if α = 0 then (s - (Φ x + Ψ x))⁻¹
  else ∑' k : ℕ, laplaceTerm α s x k

/-- Iterated exponential-convolution kernel inverting `∏ j ∈ range (k + 1), (s - Φ (x - j * α))⁻¹`. -/
def invKernel (α x : ℝ) : ℕ → ℝ → ℝ
  | 0, t => Real.exp (Φ x * t)
  | k + 1, t => ∫ u in (0 : ℝ)..t, Real.exp (Φ x * (t - u)) * invKernel α (x - α) k u

/-- `k`-th term of the cutoff-free inverse Laplace series. -/
def invTerm (α t x : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, Ψ (x - (j : ℝ) * α)) * invKernel α x k t

/-- Cutoff-free inverse Laplace series solution. -/
def invSol (α t x : ℝ) : ℝ := ∑' k : ℕ, invTerm α t x k

/-- Time-derivative jets at `t = 0` forced by the PDE and `f(0, x) = 1`. -/
def jet (α : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => Φ x * jet α n x + Ψ x * jet α n (x - α)

/-- Elementary smooth flat-transition function `u ↦ exp (-1 / u)` for `u > 0` and `0` for `u ≤ 0`. -/
def expGlue (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else Real.exp (-u⁻¹)

/-- Explicit smooth bump kernel supported on `[1, 2]`. -/
def bumpKernel (u : ℝ) : ℝ :=
  expGlue (u - 1) * expGlue (2 - u)

/-- Normalization constant of `bumpKernel`. -/
def bumpNorm : ℝ := ∫ u in (1 : ℝ)..2, bumpKernel u

/-- Explicit elementary `C^∞` bump function equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def bump (t : ℝ) : ℝ :=
  (1 - (∫ u in (0 : ℝ)..t, bumpKernel u) / bumpNorm) *
  (1 - (∫ u in (0 : ℝ)..(-t), bumpKernel u) / bumpNorm)

/-- Explicit upper bound on `‖iteratedDeriv k expGlue x‖`. -/
def glueBound (k : ℕ) : ℝ :=
  (2 * k + 1 : ℝ) ^ k * ((2 * k).factorial : ℝ)

/-- Explicit upper bound on `‖iteratedDeriv k bump t‖`. -/
def bumpBound (k : ℕ) : ℝ :=
  2 * Real.exp 8 * (2 : ℝ) ^ k * (glueBound k) ^ 2

/-- Explicit Borel-resummation dilation factor `d_n ≥ 1`. -/
def borelScale (a : ℝ) (n : ℕ) : ℝ :=
  max 1 (|a| * (8 : ℝ) ^ n * bumpBound n)

/-- `n`-th damped Taylor monomial with explicit bump and explicit scaling. -/
def borelTerm (a : ℝ) (n : ℕ) (d t : ℝ) : ℝ :=
  (a / (n.factorial : ℝ) * (bump (d * t) * (d * t) ^ n)) / d ^ n

/-- Explicit Borel-resummed time-derivative tower on `-1 ≤ x / α < 0`. -/
def borelTower (α x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, iteratedDeriv k (borelTerm (jet α n x) n (borelScale (jet α n x) n)) t

/-- Explicit backward derivative recursion into `x / α < -1`. -/
def down (α : ℝ) : ℕ → ℝ → ℕ → ℝ → ℝ
  | 0, x => borelTower α x
  | n + 1, x => fun k t =>
      (down α n (x + α) (k + 1) t - Φ (x + α) * down α n (x + α) k t) / Ψ (x + α)

/-- Explicit Duhamel variation-of-constants step into `0 ≤ x / α`. -/
def advance (x : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (Φ x * t) * (1 + ∫ u in (0 : ℝ)..t, Real.exp (-(Φ x * u)) * Ψ x * g u)

/-- Iterated forward Duhamel solution on `0 ≤ x / α`. -/
def up (α : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x => borelTower α x 0
  | n + 1, x => advance x (up α n (x - α))

/-- Orbit branch indexed by `⌊x / α⌋`. -/
def branch (α x : ℝ) : ℤ → ℝ → ℝ
  | .negSucc n => down α n x 0
  | .ofNat n => up α (n + 1) x

/-- Explicit global solution `f(α, t, x)` on all of `ℝ × ℝ` for every `α ∈ ℝ`. -/
def globalSol (α t x : ℝ) : ℝ :=
  if α = 0 then Real.exp ((Φ x + Ψ x) * t)
  else branch α x ⌊x / α⌋ t

theorem main :
    /- 1. Explicit Laplace-domain solution for all α, x and non-pole s -/
    (∀ x s, s ≠ Φ x + Ψ x →
      s * laplaceSol 0 s x - 1 = Φ x * laplaceSol 0 s x + Ψ x * laplaceSol 0 s (x - 0)) ∧
    (∀ α x s, α ≠ 0 → (∀ k : ℕ, s ≠ Φ (x - (k : ℝ) * α)) →
      HasSum (laplaceTerm α s x) (laplaceSol α s x) ∧
      s * laplaceSol α s x - 1 = Φ x * laplaceSol α s x + Ψ x * laplaceSol α s (x - α)) ∧
    (∀ α s, s ≠ 0 → laplaceSol α s 0 = s⁻¹) ∧
    /- 2. Cutoff-free inverse Laplace series (term-by-term, α = 0, lattice x = n * α, half-plane t ≤ 0) -/
    (∀ (α x : ℝ) (k : ℕ) (s : ℝ), (∀ j ≤ k, Φ (x - (j : ℝ) * α) < s) →
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * invTerm α t x k) = laplaceTerm α s x k) ∧
    (∀ t x, HasSum (invTerm 0 t x) (Real.exp ((Φ x + Ψ x) * t)) ∧
      invSol 0 t x = Real.exp ((Real.exp x - 1) * t)) ∧
    (∀ x s, Φ x + Ψ x < s →
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * invSol 0 t x) = laplaceSol 0 s x) ∧
    (∀ α : ℝ, ∀ n : ℕ,
      (∀ t, HasSum (invTerm α t ((n : ℝ) * α)) (invSol α t ((n : ℝ) * α))) ∧
      invSol α 0 ((n : ℝ) * α) = 1 ∧
      (∀ t, HasDerivAt (fun u => invSol α u ((n : ℝ) * α))
        (Φ ((n : ℝ) * α) * invSol α t ((n : ℝ) * α) +
          Ψ ((n : ℝ) * α) * invSol α t ((n : ℝ) * α - α)) t) ∧
      (∀ s, Φ ((n : ℝ) * α) < s →
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * invSol α t ((n : ℝ) * α)) =
          laplaceSol α s ((n : ℝ) * α))) ∧
    (∀ α x,
      (∀ t ≤ 0, HasSum (invTerm α t x) (invSol α t x)) ∧
      invSol α 0 x = 1 ∧
      (∀ t, invSol α t 0 = 1) ∧
      (∀ t < 0, HasDerivAt (fun u => invSol α u x)
        (Φ x * invSol α t x + Ψ x * invSol α t (x - α)) t)) ∧
    /- 3. Explicit global solution on ℝ × ℝ for all α ∈ ℝ with explicit formulas in every regime -/
    (∀ α x, globalSol α 0 x = 1) ∧
    (∀ α t, globalSol α t 0 = 1) ∧
    (∀ α t x, HasDerivAt (fun u => globalSol α u x)
      (Φ x * globalSol α t x + Ψ x * globalSol α t (x - α)) t) ∧
    (∀ t x, globalSol 0 t x = Real.exp ((Real.exp x - 1) * t)) ∧
    (∀ α x, α ≠ 0 → -1 ≤ x / α → x / α < 0 → ∀ t,
      HasSum (fun n => borelTerm (jet α n x) n (borelScale (jet α n x) n) t)
        (globalSol α t x)) ∧
    (∀ α x, α ≠ 0 → 0 ≤ x / α → ∀ t,
      globalSol α t x = advance x (fun u => globalSol α u (x - α)) t) ∧
    (∀ α x, α ≠ 0 → x / α < -1 → ∀ t,
      globalSol α t x =
        (deriv (fun u => globalSol α u (x + α)) t - Φ (x + α) * globalSol α t (x + α)) /
          Ψ (x + α)) ∧
    (∀ α : ℝ, ∀ n : ℕ, ∀ t : ℝ, globalSol α t ((n : ℝ) * α) = invSol α t ((n : ℝ) * α)) := by
  sorry

end

end OMA.S_mo_314655_c3
