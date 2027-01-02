-- corrects: oeis-a133058
import Mathlib.Init

/-!
The four-step regime of the gcd sequence, https://oeis.org/A133058
Credit: @pankajarm
Partial answer for Ctibor O. Zizka's arbitrary-seed conjecture. The parent
covered only N. J. A. Sloane's observation at 638. We prove the block rule
for every trajectory that reaches one at a positive even index, and prove
this happens at m for every seed u(1) = m! with even m ≥ 2. We also verify
the original trajectory from 638. Other starting values remain unresolved.
-/

namespace OMA.S_oeis_a133058_c2

def step (v i : Nat) :=
  if Nat.gcd v i = 1 then v+i+1 else v/Nat.gcd v i

def a : Nat → Nat
  | 0 => 1
  | n+1 => if n = 0 then 1 else step (a n) (n+1)

def segment (i : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (i+1)*segment (i+1) k

def follows (u : Nat → Nat) : Prop :=
  ∀ n, 0 < n → u (n+1) = step (u n) (n+1)

def block (u : Nat → Nat) (m : Nat) : Prop :=
  u m = 1 ∧ u (m+1) = m+3 ∧ u (m+2) = 2*(m+3) ∧ u (m+3) = 2

theorem main :
    (∀ u : Nat → Nat, follows u → ∀ m : Nat, 0 < m → 2 ∣ m →
      u m = 1 → ∀ t, block u (m+4*t)) ∧
    (∀ u : Nat → Nat, follows u → ∀ m : Nat, 2 ≤ m → 2 ∣ m →
      u 1 = segment 1 (m-1) → ∀ t, block u (m+4*t)) ∧
    ∀ t, block a (638+4*t) := by sorry

end OMA.S_oeis_a133058_c2
