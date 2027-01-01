-- corrects: mo-182266
import Mathlib

/-!
# Counting cyclic difference sets of prescribed order
Binzhou Xia, https://mathoverflow.net/questions/182266

We count actual subsets, retaining all translates. For each feasible size k,
we count only circular binary words with n runs of ones, as forced by shift one.
With z = v-k and n positive, the two terms are
C(k-1,n-1) C(z,n) and C(k,n) C(z-1,n-1), according to the initial bit.
They count the choices of which occurrences of each bit end a run, with the
last occurrence of the bit opposite the initial bit necessarily ending one.
For example at (v,n) = (13,3), sizes 4 and 9 give 2 * 364 = 728
instead of 2 * 715 from sizes alone. Order zero allows only constant words
when v > 1. For v = 1 the multiplicity condition is empty.
-/

namespace OMA.S_mo_182266_c2

def differenceCount {v : ℕ} (D : Finset (ZMod v)) (b : ZMod v) : ℕ :=
  (D.filter fun a => a + b ∈ D).card

def ofOrder (v n : ℕ) [NeZero v] : Finset (Finset (ZMod v)) :=
  Finset.univ.filter fun D =>
    n ≤ D.card ∧ ∀ b : ZMod v, b ≠ 0 → differenceCount D b = D.card - n

def runBound (k z n : ℕ) : ℕ :=
  (k - 1).choose (n - 1) * z.choose n + k.choose n * (z - 1).choose (n - 1)

theorem main : ∀ (v n : ℕ) [NeZero v],
    (ofOrder v n).card ≤ if v = 1 ∨ n = 0 then 2 else
      ∑ k ∈ (Finset.range (v + 1)).filter (fun k => k * (v - k) = n * (v - 1)),
        runBound k (v - k) n := by sorry

end OMA.S_mo_182266_c2
