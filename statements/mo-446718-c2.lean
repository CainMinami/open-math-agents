-- corrects: mo-446718
import Mathlib.Init

/-!
Natural and shifted prime unit fractions, https://mathoverflow.net/questions/446718
Credit: @pankajarm
Partial answer comparing the two families. In decreasing denominator order we
encode a shifted prime by d = p − 1, tested by primality of d + 1. For every
length at least three the shifted family is a proper subset of the natural
family. We construct an excluded expansion by keeping denominator 3 and
splitting the largest denominator d into d+1 and d(d+1). We do not
estimate the asymptotic ratio.
-/

namespace OMA.S_mo_446718_c2

def reciprocalSum : List Nat → Rat
  | [] => 0
  | d :: ds => 1 / (d : Rat) + reciprocalSum ds

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ k : Nat, k ∣ p → k = 1 ∨ k = p

def E (n : Nat) (ds : List Nat) : Prop :=
  ds.length = n ∧ ds.Pairwise (· > ·) ∧ (∀ d ∈ ds, 0 < d) ∧ reciprocalSum ds = 1

def S (n : Nat) (ds : List Nat) : Prop := E n ds ∧ ∀ d ∈ ds, prime (d+1)

theorem main : ∀ n : Nat, 3 ≤ n →
    (∀ ds, S n ds → E n ds) ∧ (∃ ds, E n ds ∧ ¬ S n ds) := by sorry

end OMA.S_mo_446718_c2
