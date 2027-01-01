-- corrects: mo-248252
import Mathlib

/-!
# Numerically decomposing a function as a sum of non-integer powers

Source https://mathoverflow.net/questions/248252

Use ordered partial sums, allowing conditional convergence. In logarithmic
coordinates a shift multiplies each mode by exp (-Δ). Estimate that multiplier
farther out, at t², before filtering the samples near t. Each finite stage
at t > 1 uses only finitely many evaluations in (0,1). The conclusion is
asymptotic in exact arithmetic, with no uniform precision or stopping bound.

Only terms with nonzero coefficients are observable. The second assertion
exhibits the ambiguity of the unrestricted question even with the entire
function given.
-/

open Filter Topology Real

namespace OMA.S_mo_248252_c2

def Expansion (f : ℝ → ℝ) (a d : ℕ → ℝ) : Prop :=
  StrictMono d ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    Tendsto (fun m => ∑ i ∈ Finset.range m, a i * x ^ d i) atTop (𝓝 (f x))

noncomputable def step (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g (t + 1) - g (t ^ 2 + 1) / g (t ^ 2) * g t

noncomputable def estimate (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let g := step^[n] (fun s => f (exp (-s)));
  -log (g (t + 1) / g t)

theorem main :
    (∀ (f : ℝ → ℝ) (a d : ℕ → ℝ), Expansion f a d →
      ∀ N : ℕ, (∀ i ≤ N, a i ≠ 0) →
        ∀ n ≤ N, Tendsto (estimate f n) atTop (𝓝 (d n))) ∧
    (∃ (f : ℝ → ℝ) (a d e : ℕ → ℝ), Expansion f a d ∧ Expansion f a e ∧
      a 0 = 0 ∧ a 1 ≠ 0 ∧ d 0 ≠ e 0) := by
  sorry

end OMA.S_mo_248252_c2
