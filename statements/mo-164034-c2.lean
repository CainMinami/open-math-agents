-- corrects: mo-164034
import Mathlib

/-!
An exact criterion for injectivity uniformly over all biases, as a condition
on A and B alone. Dimensions follow the displayed composition in
https://mathoverflow.net/questions/164034. Every positive diagonal rescaling
between the two matrices must give a map with trivial kernel.
-/

namespace OMA.S_mo_164034_c2

theorem main : ∀ (n p : ℕ), n < p →
    ∀ (A : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ),
    (∀ b : Fin p → ℝ, Function.Injective (fun x : Fin n → ℝ =>
      B.mulVec (fun i => Real.sigmoid (A.mulVec x i + b i)))) ↔
    (∀ (d : Fin p → ℝ), (∀ i, 0 < d i) → ∀ x : Fin n → ℝ,
      B.mulVec (fun i => d i * A.mulVec x i) = 0 → x = 0) := by sorry

end OMA.S_mo_164034_c2
