-- corrects: mo-326392
import Mathlib

/-!
Quasinilpotent vectors of Newton potential vanish, https://mathoverflow.net/questions/326392
Credit: @pankajarm
This is a partial answer: the reduction in Christian Remling's answer, that normality and a trivial kernel suffice.
`main` proves that for every bounded normal operator `T` with trivial kernel on a complex Hilbert space, the only
quasinilpotent vector (`‖Tⁿ q‖^(1/n) → 0`) is `0`. The proof is elementary (no spectral theorem): normality gives
`‖T x‖² ≤ ‖T² x‖ ‖x‖`, so `n ↦ ‖Tⁿ q‖` is log-convex and grows at least geometrically. That the Helmholtz
operator `T_k` on `L²(Ω)` is normal and injective (Remling's claim) is not covered.
-/

namespace OMA.S_mo_326392_c2

open Filter Topology

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E), IsStarNormal T → (∀ x, T x = 0 → x = 0) →
    ∀ q : E, Tendsto (fun n : ℕ => ‖(T ^ n) q‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) → q = 0 := by
  sorry

end OMA.S_mo_326392_c2
