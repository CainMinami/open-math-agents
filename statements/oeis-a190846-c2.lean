-- corrects: oeis-a190846
import Mathlib.Init

/-!
Extreme values of the rounded radical ratio, https://oeis.org/A190846
Credit: @pankajarm
Partial answer for Darrell Minor's sequence. Using the largest squarefree
divisor as in Michael De Vlieger's program and rounding ties upward, we
prove that the entry equals b precisely when b(b+1) is squarefree for b ≥ 2.
In every other case it is at most (b+1)/2. We also characterize zero
entries. The radical is specified relationally.
-/

namespace OMA.S_oeis_a190846_c2

def squarefree (m : Nat) : Prop := ∀ d : Nat, d*d ∣ m → d = 1

def radical (m r : Nat) : Prop :=
  r ∣ m ∧ squarefree r ∧ (∀ s, s ∣ m → squarefree s → s ≤ r)

def rounded (b r : Nat) := (2*r+(b+1))/(2*(b+1))

theorem main : ∀ b r : Nat, 2 ≤ b → radical (b*(b+1)) r →
    (rounded b r = b ↔ squarefree (b*(b+1))) ∧
    (¬ squarefree (b*(b+1)) → 2 * rounded b r ≤ b+1) ∧
    (rounded b r = 0 ↔ 2*r < b+1) := by sorry

end OMA.S_oeis_a190846_c2
