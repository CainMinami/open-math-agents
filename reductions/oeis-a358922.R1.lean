import OMAStatements.S_oeis_a358922
import Mathlib

/-!
# Reduction R1 for oeis-a358922

Credit: @svengeboers

Reduces the infinitude of `a358922Set` to the OEIS quadratic Bunyakovsky family
`(3 * x ^ 2 - 11, 3 * x ^ 2 - 5, 3 * x ^ 2 + 5, 3 * x ^ 2 + 11)` with even `x ≥ 4`:
- `H1`: membership of `3 * x ^ 2 - 11` in `a358922Set` under the four-prime / four-composite conditions.
- `H2`: infinitude of such `x`.
-/

namespace OMA.R_oeis_a358922_R1

open OMA.S_oeis_a358922

def H1 : Prop :=
  ∀ x : ℕ, 4 ≤ x → Even x →
    (3 * x ^ 2 - 11).Prime → (3 * x ^ 2 - 5).Prime →
    (3 * x ^ 2 + 5).Prime → (3 * x ^ 2 + 11).Prime →
    ¬ (3 * x ^ 2 - 7).Prime → ¬ (3 * x ^ 2 - 1).Prime →
    ¬ (3 * x ^ 2 + 1).Prime → ¬ (3 * x ^ 2 + 7).Prime →
    3 * x ^ 2 - 11 ∈ a358922Set

def H2 : Prop :=
  Set.Infinite {x : ℕ | 4 ≤ x ∧ Even x ∧
    (3 * x ^ 2 - 11).Prime ∧ (3 * x ^ 2 - 5).Prime ∧
    (3 * x ^ 2 + 5).Prime ∧ (3 * x ^ 2 + 11).Prime ∧
    ¬ (3 * x ^ 2 - 7).Prime ∧ ¬ (3 * x ^ 2 - 1).Prime ∧
    ¬ (3 * x ^ 2 + 1).Prime ∧ ¬ (3 * x ^ 2 + 7).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358922.main := by
  intro h1 h2
  set S : Set ℕ := {x : ℕ | 4 ≤ x ∧ Even x ∧
    (3 * x ^ 2 - 11).Prime ∧ (3 * x ^ 2 - 5).Prime ∧
    (3 * x ^ 2 + 5).Prime ∧ (3 * x ^ 2 + 11).Prime ∧
    ¬ (3 * x ^ 2 - 7).Prime ∧ ¬ (3 * x ^ 2 - 1).Prime ∧
    ¬ (3 * x ^ 2 + 1).Prime ∧ ¬ (3 * x ^ 2 + 7).Prime}
  have hinj : Set.InjOn (fun x : ℕ => 3 * x ^ 2 - 11) S := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx4 : 4 ≤ x := hx.1
    have hy4 : 4 ≤ y := hy.1
    have hx11 : 11 ≤ 3 * x ^ 2 := by nlinarith
    have hy11 : 11 ≤ 3 * y ^ 2 := by nlinarith
    have hsq : 3 * x ^ 2 = 3 * y ^ 2 := by omega
    nlinarith
  have himg : ((fun x : ℕ => 3 * x ^ 2 - 11) '' S).Infinite := h2.image hinj
  refine himg.mono ?_
  rintro _ ⟨x, ⟨hx4, hxe, hp1, hp2, hp3, hp4, hc1, hc2, hc3, hc4⟩, rfl⟩
  exact h1 x hx4 hxe hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4

end OMA.R_oeis_a358922_R1
