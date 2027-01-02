-- corrects: oeis-a196079
import Mathlib.Init

/-!
Widths of inverse totient fibers, https://oeis.org/A196079
Credit: @pankajarm
Partial answer to Franz Vrabec's entry. We count coprime residues directly
and show that doubling an odd input preserves its totient. Given actual
least and greatest positive inverses, the greatest is even and their
difference has the parity of the least. Carmichael's conjecture implies
positive width. We do not establish existence of extrema here.
-/

namespace OMA.S_oeis_a196079_c2

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

def hit (m i : Nat) : Nat := if Nat.Coprime i m then 1 else 0
def phi (m : Nat) := total (hit m) m

def extrema (t lo hi : Nat) :=
  0 < lo ∧ phi lo = t ∧ 0 < hi ∧ phi hi = t ∧
    ∀ x, 0 < x → phi x = t → lo ≤ x ∧ x ≤ hi

def Carmichael := ∀ x, 0 < x → ∃ y, 0 < y ∧ y ≠ x ∧ phi y = phi x

theorem main : (∀ m : Nat, m%2 = 1 → phi (2*m) = phi m) ∧
    ∀ t lo hi, extrema t lo hi →
      hi%2 = 0 ∧ (hi-lo)%2 = lo%2 ∧ (Carmichael → 0 < hi-lo) := by sorry

end OMA.S_oeis_a196079_c2
