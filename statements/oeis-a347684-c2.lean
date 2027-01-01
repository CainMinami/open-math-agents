-- corrects: oeis-a347684
import Mathlib

/-!
Sloane's conjecture on https://oeis.org/A347684 for all rows n ≥ 2.
The exceptional first row has T(1,1) = 0 and T(1,k) = 1 for k ≥ 2.
A347683 is the triangular restriction and A347687 uses the first block difference.
-/
namespace OMA.S_oeis_a347684_c2

def invMod (u v : ℕ) : ℕ := ((u : ZMod v)⁻¹).val

def redInv (u v : ℕ) : ℕ := min (invMod u v) (v - invMod u v)

def A347684 (n k : ℕ) : ℕ :=
  if Nat.Coprime n k then n * redInv n k + k * redInv k n else 0

def A347683 (n i : ℕ) : ℕ := A347684 n i

def A347687 (n i : ℕ) : ℤ :=
  ((A347684 n (n + i) : ℤ) - A347684 n i) / (2 * n)

theorem main : ∀ n j i : ℕ, 2 ≤ n → 1 ≤ i → i ≤ n →
    (A347684 n (j * n + i) : ℤ) = A347683 n i + 2 * n * j * A347687 n i := by
  sorry

end OMA.S_oeis_a347684_c2
