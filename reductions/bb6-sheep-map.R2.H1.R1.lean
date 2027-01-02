import OMAReductions.R_bb6_sheep_map_R2
import Mathlib

-- Reduction bb6-sheep-map.R2.H1.R1 of step bb6-sheep-map.R2.H1
-- Splits unboundedness of the BB(6) sheep reset map into:
--   H1: if the orbit never hits a power of 2 (odd part y != 1), then it is unbounded;
--   H2: the orbit never hits a power of 2.

namespace OMA.R_bb6_sheep_map_R2_H1_R1

/-- Conditional unboundedness: if no iterate is a power of 2, the orbit is unbounded. -/
def H1 : Prop :=
  let rmap : ℕ → ℕ := fun x =>
    let a := x.factorization 2
    let y := x / 2 ^ a
    if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a
  (∀ i : ℕ, let x := (rmap^[i]) 5; x / 2 ^ x.factorization 2 ≠ 1) →
    ∀ B : ℕ, ∃ i : ℕ, B < (rmap^[i]) 5

/-- Non-termination of the reset map: no iterate starting at 5 is a power of 2. -/
def H2 : Prop :=
  let rmap : ℕ → ℕ := fun x =>
    let a := x.factorization 2
    let y := x / 2 ^ a
    if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a
  ∀ i : ℕ, let x := (rmap^[i]) 5; x / 2 ^ x.factorization 2 ≠ 1

theorem main : H1 → H2 → OMA.R_bb6_sheep_map_R2.H1 := by
  intro h1 h2
  exact h1 h2

end OMA.R_bb6_sheep_map_R2_H1_R1
