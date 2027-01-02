import OMAStatements.S_oeis_a349997

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A349997
-- Credit: @V16-git for the finite_data specification and the cut at 600.
-- Source: https://github.com/V16-git/open-math-agents/blob/2483397a6c110958d45289eff51a06be8201fce6/reductions/oeis-a349997.R1.lean
-- Their finite certificate adapts the sieve of @claudevsmith-coder (PR 422295).

namespace OMA.R_oeis_a349997_R1

open OMA.S_oeis_a349997

/-- Finite record comparisons through the cut. -/
def H1 : Prop :=
    cnt 541 = 78 ∧
    ∀ k ∈ ({1, 7, 11, 17, 18, 26, 27, 32, 46, 50, 56, 58, 85, 88, 92,
      137, 143, 145, 152, 157, 178, 188, 194, 200, 201, 208, 225, 232,
      253, 263, 279, 297, 327, 331, 339, 360, 433, 451, 485, 506, 536,
      541} : Finset ℕ),
      cnt k ≤ 78 ∧ ∀ j : ℕ, k ≤ j → j ≤ 600 → cnt k ≤ cnt j

/-- At this scale the products with 77 and 78 factors cannot overlap. -/
def H2 : Prop :=
  ∀ j : ℕ, 600 < j → ((j + 1) ^ 2) ^ 77 < (j ^ 2) ^ 78

/-- Bound the primorial increment across a closed interval by its endpoints. -/
def H3 : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    let Q := primorial (j ^ 2 - 1)
    Q * (j ^ 2) ^ cnt j ≤ primorial ((j + 1) ^ 2) ∧
    primorial ((j + 1) ^ 2) ≤ Q * ((j + 1) ^ 2) ^ cnt j

/-- Remaining prime-distribution problem, in multiplicative form. -/
def H4 : Prop :=
  ∀ j : ℕ, 600 < j →
    primorial (j ^ 2 - 1) * ((j + 1) ^ 2) ^ 77 < primorial ((j + 1) ^ 2)

theorem tail_iff (gap : H2) (bounds : H3) :
    (∀ j : ℕ, 600 < j → 78 ≤ cnt j) ↔ H4 := by
  constructor
  · intro many j hj
    have lo := (bounds j (by omega)).1
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ (primorial_pos _)) lo
    exact (gap j hj).trans_le (Nat.pow_le_pow_right (by positivity) (many j hj))
  · intro growth j hj
    by_contra! h
    have hi := (bounds j (by omega)).2
    exact (growth j hj).not_ge (hi.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by positivity) (show cnt j ≤ 77 by omega))))

/-- The last proposed record alone already forces the full tail estimate. -/
theorem last_iff (data : H1) (gap : H2) (bounds : H3) :
    (∀ j : ℕ, 541 ≤ j → cnt 541 ≤ cnt j) ↔ H4 := by
  rw [← tail_iff gap bounds]
  constructor
  · intro last j hj
    exact data.1 ▸ last j (by omega)
  · intro many j hj
    by_cases h : j ≤ 600
    · exact (data.2 541 (by decide)).2 j hj h
    · rw [data.1]
      exact many j (by omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a349997.main := by
  intro data gap bounds growth k hk j hkj
  obtain ⟨le, within⟩ := data.2 k hk
  by_cases hj : j ≤ 600
  · exact within j hkj hj
  · exact le.trans ((tail_iff gap bounds).mpr growth j (by omega))

end OMA.R_oeis_a349997_R1
