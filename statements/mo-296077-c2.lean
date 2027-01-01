-- corrects: mo-296077
import Mathlib

/-!
MathOverflow 296077. Derive Artin–Rees from the Krull intersection identity
for the same module and ideal. The intersection starts at the first power.
https://mathoverflow.net/questions/296077
-/

namespace OMA.S_mo_296077_c2

theorem main : ∀ (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R),
    I • (⨅ j : ℕ, I ^ (j + 1) • ⊤ : Submodule R M) =
      (⨅ j : ℕ, I ^ (j + 1) • ⊤ : Submodule R M) →
    ∀ N : Submodule R M, ∃ k : ℕ, 1 ≤ k ∧ ∀ n ≥ k,
      I ^ n • ⊤ ⊓ N = I ^ (n - k) • (I ^ k • ⊤ ⊓ N) := by
  sorry

end OMA.S_mo_296077_c2
