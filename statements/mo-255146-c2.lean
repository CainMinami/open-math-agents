-- corrects: mo-255146
import Mathlib

/-!
# Leading principal blocks of the Sylvester–Kac matrix

Sihuang Hu, https://mathoverflow.net/questions/255146

We use the entries of the displayed matrix, with n rows in the full matrix.
The question asks for bounds and the author specifically asks in the comments
whether the proposed leading constant for the largest eigenvalue is sharp.
Here a positive real eigenvalue dominates the entire complex spectrum.
The finite bounds give the exact asymptotic constant for every limiting
proportion, including both endpoints.
-/

namespace OMA.S_mo_255146_c2

open Filter Topology

def clement (n r : ℕ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j =>
  if j.val = i.val + 1 then (n : ℂ) - 1 - i.val
  else if i.val = j.val + 1 then i.val else 0

theorem main :
    ∃ ρ : ℕ → ℕ → ℝ,
      (∀ n r : ℕ, 1 < r → 2 * r ≤ n →
        0 < ρ n r ∧
        Module.End.HasEigenvalue (clement n r).toLin' (ρ n r : ℂ) ∧
        (∀ z : ℂ, Module.End.HasEigenvalue (clement n r).toLin' z → ‖z‖ ≤ ρ n r) ∧
        ρ n r ≤ 2 * Real.sqrt ((r : ℝ) * (n - (r : ℝ))) ∧
        ∀ k : ℕ, k < r →
          2 * k * Real.sqrt (((r : ℝ) - k) * (n - (r : ℝ) + k)) ≤
            ((k : ℝ) + 1) * ρ n r) ∧
      (∀ (r : ℕ → ℕ) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) (1 / 2) →
        (∀ᶠ n in atTop, 1 < r n ∧ 2 * r n ≤ n) →
        Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 γ) →
        Tendsto (fun n => ρ n (r n) / n) atTop
          (𝓝 (2 * Real.sqrt (γ * (1 - γ))))) := by sorry

end OMA.S_mo_255146_c2
