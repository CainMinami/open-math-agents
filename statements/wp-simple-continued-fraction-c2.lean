-- corrects: wp-simple-continued-fraction
import Mathlib

/-!
Source https://lefttosolve.com/p/wp-simple-continued-fraction
A moving block characterization for every irrational real.
The logarithmic series for K₀ uses r = k + 1 and natural logarithms.
-/
namespace OMA.S_wp_simple_continued_fraction_c2
open Filter Topology Finset Real
noncomputable section

def logK : ℝ := ∑' k : ℕ, let r := (k : ℝ) + 1
  log (1 + 1 / (r * (r + 2))) * (log r / log 2)

def tail (x : ℝ) : ℕ → ℝ
  | 0 => (Int.fract x)⁻¹
  | n+1 => (Int.fract (tail x n))⁻¹

/-- Index zero denotes a₁. For irrational inputs every complete quotient exceeds one. -/
def digit (x : ℝ) (i : ℕ) : ℝ := ⌊tail x i⌋

theorem main : ∀ x : ℝ, Irrational x →
    (Tendsto (fun n : ℕ => (∏ i ∈ range n, digit x i) ^ (1 / (n : ℝ)))
      atTop (𝓝 (exp logK)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Ico (n / 2) n, (log (digit x i) - logK)| ≤ ε * n) := by sorry

end
end OMA.S_wp_simple_continued_fraction_c2
