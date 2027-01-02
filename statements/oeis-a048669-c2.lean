-- corrects: oeis-a048669
import Mathlib

/-!
# A048669 : Kanold's bound g(n) <= 2^w for the Jacobsthal function, and related facts

Source: https://oeis.org/A048669
Credit: @pankajarm

## The entry
Name: 'The Jacobsthal function g(n): maximal gap in a list of all the integers relatively prime to
n.' Comments: 'Equivalently, g(n) is the least integer such that among any g(n) consecutive
integers i, i+1, ..., i+g(n)-1 there is at least one which is relatively prime to n.' and 'The
definition refers to all integers, not just those in the range 1..n-1.'
Formulas (N. J. A. Sloane, Apr 19 2017): 'g(n) = g(Rad(n)) (cf. A007947). So in studying g(n) we may
focus on the case when n is a product of w (say) distinct primes.' and 'g(n) <= 2^w for all w
[Kanold].' Example (N. J. A. Sloane, Sep 08 2012): 'a(p) = 2 for any prime p.'

## What is stated
This is BACKGROUND: known facts that the entry itself asserts, proved for all `n ≥ 1` from the
definition in the name. `g n` is the supremum of the differences `y - x` over pairs `x < y` of
integers coprime to `n` with no integer coprime to `n` strictly between them. `main` says, for
every `n ≥ 1`, with `w` the number of distinct primes dividing `n`:
1. `g n` is the greatest such difference (it is attained), and it is also the least `L` such that
   any `L` consecutive integers contain one coprime to `n`; so the two descriptions in the entry agree;
2. `g n = g (rad n)`, where `rad n` is the product of the distinct primes dividing `n`;
3. `g n ≤ 2 ^ w` (Kanold's bound);
4. `w + 1 ≤ g n` (an easy lower bound that is not in the entry).
Then: `g p = 2` for every prime `p`, and the values `g 1 = 1`, `g 6 = 4`, `g 15 = 3` of the entry.

Not covered: the other bounds quoted in the entry (the second bound of Kanold, for `w ≥ e^50`, and
the bounds of Iwaniec) and the remark on primorials (A048670).

## How it is settled
If `m, ..., m + 2^w - 1` all share a factor with `n`, then the function
`f x = ∏ (1 - ζ_p ^ x)`, over the primes `p ∣ n` with `ζ_p` a primitive `p`-th root of unity, vanishes
at these `2^w` consecutive integers. Expanded, `f` is a combination of `2^w` exponentials, and such a
combination that vanishes at `2^w` consecutive integers vanishes everywhere (induction on the number of
terms). But `f 1 ≠ 0`. The lower bound comes from the Chinese remainder theorem: some `w`
consecutive integers are divisible by the `w` primes in turn. Exponential sums of this kind are a
standard tool for covering problems of Crittenden and Vanden Eynden type; no novelty is claimed.

## Earlier work
The parent only says that there is a unique function satisfying the definition, which is mere
well-definedness (review issue 219028 by DreamingOfClouds, confirmed by jswiergo, mradon1337 and
CydeWeys; also issue 335336 by drdedge). The bound in clause 3 is due to Kanold, as the entry says.
-/

namespace OMA.S_oeis_a048669_c2

/-- `d` is the difference of two consecutive members of the list of all integers coprime to `n`. -/
def IsGap (n : ℕ) (d : ℕ) : Prop :=
  ∃ x y : ℤ, x < y ∧ Int.gcd x n = 1 ∧ Int.gcd y n = 1 ∧
    (∀ z : ℤ, x < z → z < y → Int.gcd z n ≠ 1) ∧ y - x = d

/-- The Jacobsthal function: the maximal gap in the list of all integers coprime to `n`. -/
noncomputable def g (n : ℕ) : ℕ := sSup {d : ℕ | IsGap n d}

/-- Any `L` consecutive integers contain one coprime to `n`. -/
def Hits (n L : ℕ) : Prop :=
  ∀ i : ℤ, ∃ j : ℤ, i ≤ j ∧ j < i + L ∧ Int.gcd j n = 1

/-- The two descriptions agree, dependence on the radical only, Kanold's bound, a lower bound,
and values. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      IsGreatest {d : ℕ | IsGap n d} (g n) ∧ IsLeast {L : ℕ | Hits n L} (g n)) ∧
    (∀ n : ℕ, 1 ≤ n → g n = g (∏ p ∈ n.primeFactors, p)) ∧
    (∀ n : ℕ, 1 ≤ n → g n ≤ 2 ^ n.primeFactors.card) ∧
    (∀ n : ℕ, 1 ≤ n → n.primeFactors.card + 1 ≤ g n) ∧
    (∀ p : ℕ, p.Prime → g p = 2) ∧
    (g 1 = 1 ∧ g 6 = 4 ∧ g 15 = 3) := by
  sorry

end OMA.S_oeis_a048669_c2
