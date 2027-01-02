-- corrects: mo-206427
import Mathlib

/-!
# A further restriction on speeds in the Lonely Runner Conjecture

Source: https://mathoverflow.net/questions/206427

For every prime k+1 < p ≤ 2(k+1), a counterexample without a multiple of p
must represent every nonzero residue modulo p up to sign. Thus the speeds
must occupy at least (p-1)/2 distinct residue classes in that case.

For example, at k = 8 the speeds {9,10,12,14,15,18,20,32} have gcd one,
minimum 9, and multiples of every integer from 2 to 9 and every even integer
from 10 to 17. They are neither an arithmetic nor a geometric progression
nor a set of primes. Yet modulo 11 they miss 0 and both signs of 5.
The new restriction therefore discards sets even after the listed reductions.

The arbitrary predicate P lets this reduction be added to any previous
restrictions, or used on its own by taking P constantly true.
-/

namespace OMA.S_mo_206427_c2

def Speeds (k : ℕ) (V : Finset ℕ) : Prop :=
  V.card = k ∧ ∀ v ∈ V, 0 < v

def Lonely (k : ℕ) (V : Finset ℕ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ V,
    1 / ((k : ℝ) + 1) ≤ |t * v - (round (t * v) : ℝ)|

def Covers (k : ℕ) (V : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * (k + 1) →
    (∃ v ∈ V, p ∣ v) ∨
      ∀ b : ZMod p, b ≠ 0 → ∃ v ∈ V, (v : ZMod p) = b ∨ (v : ZMod p) = -b

theorem main : ∀ k : ℕ, 1 ≤ k → ∀ P : Finset ℕ → Prop,
    (∀ V, Speeds k V → P V → Covers k V → Lonely k V) ↔
    (∀ V, Speeds k V → P V → Lonely k V) := by
  sorry

end OMA.S_mo_206427_c2
