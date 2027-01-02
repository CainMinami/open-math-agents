-- corrects: mo-322235
import Mathlib

/-!
For https://mathoverflow.net/questions/322235 use q = exp t, so t → 0 means q → 1.
The common normalization by log q cancels in every Gaussian binomial factor.
The coefficient indexed by j corresponds to i = j + 1 in the question.
-/
namespace OMA.S_mo_322235_c2

open Filter Topology Real
noncomputable section

def bracket (t x : ℝ) : ℝ := if t = 0 then x else (exp (t*x) - 1) / t

def gaussian (t x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => bracket t x * gaussian t (x-1) k / bracket t (k+1 : ℝ)

def coeff (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, j =>
    (exp (t*j) * bracket t ↑(k-j) * coeff t k j +
      (match j with
       | 0 => 1
       | r+1 => exp (-t) * bracket t (r+1 : ℝ) * coeff t k r)) /
      bracket t (k+1 : ℝ)

theorem main : ∀ (k : ℕ) (x : ℝ),
    (∀ t : ℝ, HasDerivAt (fun y => gaussian t y k)
      (exp (t*x) * ∑ j ∈ Finset.range k,
        coeff t k j * gaussian t (x - (j+1 : ℝ)) (k-(j+1))) x) ∧
    (∀ j : ℕ, j < k → Tendsto (fun t => exp (t*x) * coeff t k j)
      (𝓝 0) (𝓝 (1 / (j+1 : ℝ)))) ∧
    Tendsto (fun t => gaussian t x k) (𝓝 0) (𝓝 (Ring.choose x k)) := by sorry

end
end OMA.S_mo_322235_c2
