-- corrects: mo-488551
import Mathlib

/-!
Separability of a product map, https://mathoverflow.net/questions/488551
Credit: @pankajarm
Partial answer: for `G = SL₂` over any field `K`, with `U` the upper and `L` the lower unitriangular matrices,
the number and order of the factors matter: (1) the product map `U × L × U × L → SL₂(K)` is onto; (2) the
image of `U × L × U` is exactly `{g : det g = 1, g₁₀ ≠ 0 or g₀₀ = 1}`. This complements Will Sawin's comment
(`U × U × L` is not onto).
Separability of the product map, and groups other than `SL₂`, are not covered.
-/

namespace OMA.S_mo_488551_c2

theorem main : ∀ (K : Type) [Field K],
    Set.range (fun t : K × K × K × K =>
        !![1, t.1; 0, 1] * !![1, 0; t.2.1, 1] * !![1, t.2.2.1; 0, 1] * !![1, 0; t.2.2.2, 1]) =
      {g : Matrix (Fin 2) (Fin 2) K | g.det = 1} ∧
    Set.range (fun t : K × K × K =>
        !![1, t.1; 0, 1] * !![1, 0; t.2.1, 1] * !![1, t.2.2; 0, 1]) =
      {g : Matrix (Fin 2) (Fin 2) K | g.det = 1 ∧ (g 1 0 ≠ 0 ∨ g 0 0 = 1)} := by
  sorry

end OMA.S_mo_488551_c2
