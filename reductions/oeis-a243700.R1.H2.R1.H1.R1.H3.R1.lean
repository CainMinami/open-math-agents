import OMAReductions.R_oeis_a243700_R1_H2_R1_H1_R1

/-!
A count at two scales for A243700.

Let T(n) count values in the first n positions exceeding n. Let F(m)
count those in the first m exceeding 2m. Apart from at most one exception,
each outgoing index has already occurred as a value. Counting separately
the occupied indices below and above m gives
  2 T(n) + m ≤ n + T(m) + F(m) + 1    (2m ≤ n).
The coefficient of T(m) allows a two-pass induction to absorb the finite
initial range. For the last hypothesis it suffices to bound F, which only
counts longer jumps. This estimate would also follow from the excess
bound in the sibling H4 by retaining the terms greater than 2m.
-/

namespace OMA.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1
open OMA.S_oeis_a243700 Filter Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a →
    let T := fun n => ((Icc 1 n).filter fun i => n < a i).card
    let F := fun n => ((Icc 1 n).filter fun i => 2*n < a i).card
    ∀ m n : ℕ, 2*m ≤ n → 2*T n + m ≤ n + T m + F m + 1

def H2 : Prop :=
  ∀ T F : ℕ → ℕ, (∀ m n : ℕ, 2*m ≤ n → 2*T n + m ≤ n + T m + F m + 1) →
    (∀ᶠ m : ℕ in atTop, 6 * F m ≤ m) → ∀ᶠ n : ℕ in atTop, 5 * T n ≤ 2*n

def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ᶠ m : ℕ in atTop,
    6 * ((Icc 1 m).filter fun i => 2*m < a i).card ≤ m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a243700_R1_H2_R1_H1_R1.H3 := by
  intro h l e a ha
  exact l (fun n => ((Icc 1 n).filter fun i => n < a i).card)
    (fun n => ((Icc 1 n).filter fun i => 2*n < a i).card) (h a ha) (e a ha)

end OMA.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1
