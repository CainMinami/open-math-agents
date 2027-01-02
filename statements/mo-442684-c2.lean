-- corrects: mo-442684
import Mathlib

/-!
# Square-sum divisors (MathOverflow 442684)
The answer is an inclusion-exclusion series. Enumerate pairs by Nat.unpair.
A zero modulus discards an invalid pair. The term at i is the contribution
of multiples of modulus i after excluding all earlier moduli.
-/

namespace OMA.S_mo_442684_c2
open Filter Topology Finset

def SqSum (n : ℕ) : Prop :=
  ∃ a ∈ n.divisors, ∃ b ∈ n.divisors, a < b ∧ IsSquare (a + b)

open scoped Classical in
noncomputable def modulus (i : ℕ) : ℕ :=
  let (a,b) := Nat.unpair i
  if 0 < a ∧ a < b ∧ IsSquare (a+b) then Nat.lcm a b else 0

noncomputable def sieve : ℕ → ℕ → ℝ
  | 0, d => 1 / (d : ℝ)
  | i+1, d => sieve i d - sieve i (Nat.lcm d (modulus i))

open scoped Classical in
noncomputable def f (n : ℕ) : ℕ :=
  ((range n).filter fun j => SqSum (j+1)).card

theorem main :
    Summable (fun i => sieve i (modulus i)) ∧
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (∑' i, sieve i (modulus i))) := by sorry

end OMA.S_mo_442684_c2
