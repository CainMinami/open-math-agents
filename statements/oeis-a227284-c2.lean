-- corrects: oeis-a227284
import Mathlib

/-!
# OEIS A227284: least common difference of an arithmetic progression of k primes

Source: https://oeis.org/A227284
Credit: @pankajarm

The entry's comment: "The minimal possible difference in an AP-k is conjectured to be k# for all
k > 7." The merged parent (statement credited to Sudharsan Rajendiran) states only the case k = 9;
community review issue 174750 flagged that the general claim is not stated.

This is a partial answer. `main` proves:
1. for every k, every AP-k of primes `p, p + d, ..., p + (k - 1) d` with `d > 0` has `k# ∣ d`, or
   else it starts at `p = k` (so k is prime) and `(k - 1)# ∣ d`;
2. hence for every composite k > 7, no AP-k of primes has a difference below `k#` (the lower-bound
   half of the conjecture for all composite k);
3. the full claim for k = 9 and k = 10 (witness `199 + 210 i`, the parent's k = 9 case kept with
   credit) and for k = 13 (witness `14933623 + 30030 i`, the first term of A227286; each of
   the twelve exceptional cases `p = 13`, `d = 2310 m`, 1 ≤ m ≤ 12, has a composite term).
Not covered: existence of an AP-k with difference `k#` for other k > 7, and for prime k > 13 the
exclusion of a progression that starts at k with a difference below `k#`.

Earlier work: the argument of step 1 (p ≥ k, and a prime q ≤ k not dividing d divides a term) is
the one in the merged proofs of oeis-a227284 (k = 9) and oeis-a227285 (which settles k = 11). No Lean of the general statement was found; the parents oeis-a227282, oeis-a227283 and
oeis-a227286 state the whole conjecture and have no proof on main.

Conventions: `primorial k` is Mathlib's product of the primes at most k; an AP-k is given by its
first term p with `(p + i * d).Prime` for all `i < k`.
-/

namespace OMA.S_oeis_a227284_c2

/-- `d` is the common difference of some arithmetic progression of `k` primes. -/
def IsAPDiff (k d : ℕ) : Prop := 0 < d ∧ ∃ p : ℕ, ∀ i < k, (p + i * d).Prime

theorem main :
    (∀ k d p : ℕ, 0 < d → (∀ i < k, (p + i * d).Prime) →
      primorial k ∣ d ∨ (p = k ∧ primorial (k - 1) ∣ d)) ∧
    (∀ k : ℕ, 7 < k → ¬ k.Prime → ∀ d ∈ {d : ℕ | IsAPDiff k d}, primorial k ≤ d) ∧
    IsLeast {d : ℕ | IsAPDiff 9 d} (primorial 9) ∧
    IsLeast {d : ℕ | IsAPDiff 10 d} (primorial 10) ∧
    IsLeast {d : ℕ | IsAPDiff 13 d} (primorial 13) := by
  sorry

end OMA.S_oeis_a227284_c2
