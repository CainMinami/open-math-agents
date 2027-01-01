import OMAStatements.S_sylver_coinage_16
import Mathlib

/-!
# Opening-move divisibility exclusion and terminal position lemma for `sylver-coinage-16`

Reduction `sylver-coinage-16.R1` of `OMA.S_sylver_coinage_16.main`.
- `H1`: basic properties of `Legal` (positivity, non-membership), proof that `16` and all its
  multiples are illegal after opening `16`, and the fact that any position with no non-`1`
  legal move is losing.
- `H2`: the sharpened open claim that every legal reply `n ≠ 1` not divisible by `16` yields a
  winning position `Win (insert n {16})`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_sylver_coinage_16_R1

open OMA.S_sylver_coinage_16

/-- Structural properties of `Legal`, multiples of `16`, and terminal losing positions. -/
def H1 : Prop :=
  (∀ (S : Finset ℕ) (n : ℕ), Legal S n → 0 < n ∧ n ∉ S) ∧
  (∀ m : ℕ, ¬ Legal {16} (16 * m)) ∧
  (∀ n : ℕ, Legal {16} n → ¬ (16 ∣ n)) ∧
  (∀ S : Finset ℕ, (∀ m : ℕ, Legal S m → m = 1) → Lose S)

/-- Sharpened open Sylver coinage obligation excluding all multiples of `16`. -/
def H2 : Prop :=
  ∀ n : ℕ, Legal {16} n → n ≠ 1 → ¬ (16 ∣ n) → Win (insert n {16})

theorem main : H1 → H2 → type_of% @OMA.S_sylver_coinage_16.main := by
  intro h1 h2
  exact Lose.intro {16} fun n hleg hne => h2 n hleg hne (h1.2.2.1 n hleg)

theorem necessary (h1 : H1) (h : type_of% @OMA.S_sylver_coinage_16.main) : H2 := by
  cases h with
  | intro _ hf =>
    exact fun n hleg hne _ => hf n hleg hne

end OMA.R_sylver_coinage_16_R1
