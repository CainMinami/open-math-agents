-- corrects: mo-460424
import Mathlib

/-!
# Simultaneous computation of the three Weber functions

Henri Cohen, https://mathoverflow.net/questions/460424
The Weber definitions follow the parent statement by @bry789123-star.

We evaluate Dedekind eta by Euler's pentagonal series at τ and τ/2.
The method requires access to the summation loop. In each evaluation we
retain the even and odd subtotals instead of discarding them after addition.
Each signed monomial enters exactly one subtotal. Each iteration uses the
same two complex additions and four complex multiplications as the scalar
recurrence for a pair of terms.

At τ/2 the nome is x = exp(πiτ). Shifting to (τ+1)/2 replaces x by -x,
and the prefactor in f cancels the resulting change in the eta phase.
Thus subtraction of the two subtotals gives the numerator of f, while
addition gives that of f₁. The product identity then gives f₂ without
another series evaluation or a choice of complex root.

The first part certifies the scalar result at every truncation and bounds
the error in the retained subtotals. The second gives both exact recovery
from their limits and convergence of the finite simultaneous algorithm.
The last part supplies a stopping rule for any positive absolute tolerance.
All error bounds concern truncation in exact arithmetic.
-/

namespace OMA.S_mo_460424_c2

open Filter Topology

noncomputable def weberF (τ : ℂ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I) / 24) * ModularForm.eta ((τ + 1) / 2) / ModularForm.eta τ

noncomputable def weberF1 (τ : ℂ) : ℂ :=
  ModularForm.eta (τ / 2) / ModularForm.eta τ

noncomputable def weberF2 (τ : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ) / ModularForm.eta τ

noncomputable def nome (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

noncomputable def phase (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z / 24)

noncomputable def accumulate (p : ℂ × ℂ) (m : ℕ) (w : ℂ) : ℂ × ℂ :=
  if Even m then (p.1 + w, p.2) else (p.1, p.2 + w)

/-- State after k pairs of Euler terms. The next signed powers have exponents
k(3k+1)/2 and (k+1)(3k+2)/2. -/
structure State where
  sums : ℂ × ℂ
  u : ℂ
  v : ℂ
  d : ℂ
  e : ℂ

noncomputable def loop (x c : ℂ) : ℕ → State
  | 0 => ⟨(0, 0), 1, x, -(x^2), -(x^4)⟩
  | k + 1 =>
    let s := loop x c k
    let p := accumulate s.sums (pentagonal (-(k : ℤ))) s.u
    ⟨accumulate p (pentagonal (k + 1 : ℤ)) (-s.v),
      s.u * s.d, s.v * s.e, s.d * c, s.e * c⟩

/-- One eta evaluation retaining the even and odd subtotals. -/
noncomputable def etaRun (z : ℂ) (n : ℕ) : ℂ × ℂ :=
  let x := nome z
  phase z • (loop x (x^3) n).sums

noncomputable def total (p : ℂ × ℂ) : ℂ := p.1 + p.2

noncomputable def errorBound (z : ℂ) (n : ℕ) : ℝ :=
  2 * ‖phase z‖ * ‖nome z‖ ^ pentagonal (-(n : ℤ)) / (1 - ‖nome z‖)

noncomputable def recover (a b : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let f := (b.1 - b.2) / total a
  let f₁ := total b / total a
  (f, f₁, (Real.sqrt 2 : ℂ) / (f * f₁))

/-- Cross-multiplied error test for a quotient with input errors r and s. -/
abbrev quotientOK (x y : ℂ) (r s ε : ℝ) : Prop :=
  s < ‖y‖ ∧ r * ‖y‖ + ‖x‖ * s < ε * (‖y‖ * (‖y‖ - s))

/-- Test the three quotients u/d, v/d and √2 d²/(uv) using only the
two runs and their truncation bounds. No Weber values enter this test. -/
abbrev ready (p q : ℂ × ℂ) (R S ε : ℝ) : Prop :=
  let d := total p
  let u := q.1 - q.2
  let v := total q
  let r := 2 * R
  let s := 2 * S
  let c := (Real.sqrt 2 : ℂ)
  quotientOK u d s r ε ∧ quotientOK v d s r ε ∧
    quotientOK (c * (d * d)) (u * v)
      (‖c‖ * (r * (‖d‖ + ‖d‖ + r))) (s * (‖u‖ + ‖v‖ + s)) ε

/-- Two Euler runs shared between the stopping test and the reconstruction.
An insufficient truncation returns no value. -/
noncomputable def evaluate (τ : ℂ) (n : ℕ) (ε : ℝ) : Option (ℂ × ℂ × ℂ) :=
  let p := etaRun τ n
  let q := etaRun (τ/2) n
  if ready p q (errorBound τ n) (errorBound (τ/2) n) ε then some (recover p q) else none

theorem main :
    (∀ z : ℂ, 0 < z.im →
      (∀ n : ℕ, total (etaRun z n) = phase z * ∑ k ∈ Finset.range n,
        (-1 : ℂ)^k * (nome z ^ pentagonal (-(k : ℤ)) - nome z ^ pentagonal (k + 1 : ℤ))) ∧
      ∃ p : ℂ × ℂ, Tendsto (etaRun z) atTop (𝓝 p) ∧ total p = ModularForm.eta z ∧
        ∀ n : ℕ, ‖etaRun z n - p‖ ≤ errorBound z n) ∧
    (∀ τ : ℂ, 0 < τ.im →
      ∃ a b : ℂ × ℂ, Tendsto (etaRun τ) atTop (𝓝 a) ∧
        Tendsto (etaRun (τ / 2)) atTop (𝓝 b) ∧
        total a = ModularForm.eta τ ∧ total b = ModularForm.eta (τ / 2) ∧
        recover a b = (weberF τ, weberF1 τ, weberF2 τ) ∧
        Tendsto (fun n => recover (etaRun τ n) (etaRun (τ / 2) n)) atTop
          (𝓝 (weberF τ, weberF1 τ, weberF2 τ)) ∧
        ∀ ε : ℝ, 0 < ε →
          (∀ᶠ n in atTop, (evaluate τ n ε).isSome) ∧
          ∀ (n : ℕ) (v : ℂ × ℂ × ℂ), evaluate τ n ε = some v →
            ‖v - (weberF τ, weberF1 τ, weberF2 τ)‖ < ε) := by sorry

end OMA.S_mo_460424_c2
