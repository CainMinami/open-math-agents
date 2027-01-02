-- corrects: oeis-a401236
import Mathlib.Init

/-!
Primorial digits and weighted sums, https://oeis.org/A401236
Credit: @pankajarm
Background for Antti Karttunen's membership assertion. For the primorial
radices, and indeed any radices at least two, the weighted digit sum and
the residual quotient reconstruct the input at every truncation. After m
digits the weighted sum for input m equals m and hence is prime when m is.
This treats the digit calculation only, without identifying the digits
with multiplicities in the prime factorization of the exponential.
-/

namespace OMA.S_oeis_a401236_c2

def weight (P : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => weight P k * P k

def digit (P : Nat → Nat) (m k : Nat) := m / weight P k % P k

def total (P : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total P m k + weight P k * digit P m k

def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem main : ∀ P : Nat → Nat, (∀ k, 2 ≤ P k) → ∀ m : Nat,
    (∀ k, total P m k + weight P k * (m / weight P k) = m) ∧
    total P m m = m ∧ (prime m → prime (total P m m)) := by sorry

end OMA.S_oeis_a401236_c2
