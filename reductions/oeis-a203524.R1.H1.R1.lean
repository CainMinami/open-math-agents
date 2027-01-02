import OMAReductions.R_oeis_a203524_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A203524
-- The odd-prime pair count is H1 of the reduction by @para1lel.
-- Count pairs according to their larger index. An index with at
-- least one partner contributes at least one towards the next
-- prefix bound. The initial surplus can cover all later misses.

namespace OMA.R_oeis_a203524_R1_H1_R1

open Finset OMA.S_oeis_a203524

/-- Count each admissible pair in the column of its second index. -/
def H1 : Prop :=
  ∀ (n : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R],
    let s := (Icc 2 (n + 1) ×ˢ Icc 2 (n + 1)).filter fun ij => ij.1 < ij.2
    (s.filter fun ij => R ij.1 ij.2).card =
      ∑ j ∈ Icc 2 (n + 1), ((Ico 2 j).filter fun i => R i j).card

/-- A surplus of b at the cut covers strictly fewer than b empty
columns in the whole remaining interval, hence in every prefix. -/
def H2 : Prop :=
  ∀ (w : ℕ → ℕ) (p b n : ℕ), p ≤ n → n < 2 * p →
    b ≤ (∑ j ∈ Icc 2 (p + 1), w j) →
    ((Icc (p + 2) (2 * p)).filter fun j => w j = 0).card < b →
    n + 1 - p ≤ ∑ j ∈ Icc 2 (n + 1), w j

/-- The initial block of p odd primes supplies at least floor(p/3) pairs. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    p / 3 ≤ ∑ j ∈ Icc 2 (p + 1),
      ((Ico 2 j).filter fun i => p ∣ pr i + pr j).card

/-- Count only the later primes without any earlier opposite residue. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ((Icc (p + 2) (2 * p)).filter fun j =>
      ((Ico 2 j).filter fun i => p ∣ pr i + pr j).card = 0).card < p / 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a203524_R1.H1 := by
  intro columns prefixes initial misses n p hp hne hpn hnp
  let w := fun j : ℕ => ((Ico 2 j).filter fun i => p ∣ pr i + pr j).card
  have eqn := columns n (fun i j => p ∣ pr i + pr j)
  exact (prefixes w p (p / 3) n hpn hnp (initial p hp hne) (misses p hp hne)).trans eqn.ge

end OMA.R_oeis_a203524_R1_H1_R1
