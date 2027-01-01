-- corrects: mo-208168
import Mathlib

namespace OMA.S_mo_208168_c2

/-- Can every Lipschitz target on the cube be represented with Lipschitz
outer functions while keeping the inner functions Lipschitz? All constants
are unrestricted, and even the inner functions may depend on the target.
Source https://mathoverflow.net/questions/208168 -/
theorem main : ∀ (n : ℕ) (f : (Fin n → Set.Icc (0 : ℝ) 1) → ℝ),
    (∃ L, LipschitzWith L f) →
    ∃ (Φ : Fin (2*n+1) → ℝ → ℝ)
      (ψ : Fin (2*n+1) → Fin n → Set.Icc (0 : ℝ) 1 → ℝ),
      (∀ q, ∃ K, LipschitzWith K (Φ q)) ∧
      (∀ q p, ∃ K, LipschitzWith K (ψ q p)) ∧
      ∀ x, f x = ∑ q, Φ q (∑ p, ψ q p (x p)) := by sorry

end OMA.S_mo_208168_c2
