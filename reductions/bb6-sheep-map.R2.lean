import OMAStatements.S_bb6_sheep_map
import Mathlib

-- Reduction bb6-sheep-map.R2 of Two counters that may never fall on one
-- Credit: @TheBeems
-- The shift by three follows Daniel Yuan's analysis on the BBChallenge wiki.

namespace OMA.R_bb6_sheep_map_R2

open OMA.S_bb6_sheep_map

/-- At a reset the raw counters are `(x - 3, 2)`. The odd part `y = 1`
represents the absorbing stop in the scalar model. The other two formulas
describe the proposed next reset. -/
private noncomputable def resetMap (x : ℕ) : ℕ :=
  let a := x.factorization 2
  let y := x / 2 ^ a
  if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a

/-- The absorbed reset orbit starting at the initial counters is unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, B < (resetMap^[i]) 5

/-- A nonstationary scalar step is witnessed by a positive number of raw
steps, starting at the specified reset with no dependence on earlier steps. -/
def H2 : Prop :=
  ∀ x : ℕ, 5 ≤ x → resetMap x ≠ x →
    ∃ t : ℕ, 0 < t ∧
      (fun o : Option (ℕ × ℕ) => o.bind step)^[t] (some (x - 3, 2)) =
        some (resetMap x - 3, 2)

theorem main : H1 → H2 → type_of% @OMA.S_bb6_sheep_map.main := by
  intro h₁ h₂
  have grow (x : ℕ) : x ≤ resetMap x := by
    simp only [resetMap]
    split
    · exact le_rfl
    · split <;> omega
  have increasing : Monotone (fun i : ℕ => (resetMap^[i]) 5) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact grow _
  have moving (i : ℕ) : resetMap ((resetMap^[i]) 5) ≠ (resetMap^[i]) 5 := by
    intro fixed
    obtain ⟨j, hj⟩ := h₁ ((resetMap^[i]) 5)
    by_cases hij : i ≤ j
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Nat.add_comm i s, Function.iterate_add_apply, Function.iterate_fixed fixed] at hj
      exact (lt_irrefl _) hj
    · exact (not_lt_of_ge (increasing (show j ≤ i by omega))) hj
  let advance := fun o : Option (ℕ × ℕ) => o.bind step
  have run_add (t s : ℕ) : run (t + s) = (advance^[s]) (run t) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply']
      change advance (run (t + s)) = advance ((advance^[s]) (run t))
      rw [ih]
  have embed (i : ℕ) : ∃ t : ℕ, i ≤ t ∧ run t = some (((resetMap^[i]) 5) - 3, 2) := by
    induction i with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ i ih =>
      obtain ⟨t, hit, ht⟩ := ih
      have hi : 5 ≤ (resetMap^[i]) 5 := increasing (Nat.zero_le i)
      obtain ⟨s, hs, hstep⟩ := h₂ _ hi (moving i)
      refine ⟨t + s, by omega, ?_⟩
      rw [run_add, ht, Function.iterate_succ_apply']
      exact hstep
  intro n hn
  obtain ⟨t, hnt, ht⟩ := embed n
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hnt
  have hnone : advance (none : Option (ℕ × ℕ)) = none := rfl
  rw [run_add, hn, Function.iterate_fixed hnone] at ht
  contradiction

end OMA.R_bb6_sheep_map_R2
