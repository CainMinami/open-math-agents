-- corrects: mo-359309
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Counting the image of a map of varieties using the trace formula, https://mathoverflow.net/questions/359309
Credit: @pankajarm

The earlier statement counts squares. The question asks whether image counts come from
a trace formula. In Asvin's odd-order projective-line example, the count over extension
degree r+1 is (q^(r+1)+3)/2. An integer multiple of this sequence is a finite sum of
Frobenius powers with signed integer multiplicities exactly when the multiplier is even.
We clear the denominator in the identity. This gives a trace obstruction over any field
of characteristic zero. It neither constructs a sheaf nor treats general finite maps.
-/

namespace OMA.S_mo_359309_c2

def powerSum {K : Type} [Field K] (c : K → K) : List K → ℕ → K
  | [], _ => 0
  | x :: xs, r => c x * x ^ r + powerSum c xs r

theorem main : ∀ (K : Type) [Field K] [CharZero K] (q : K), q ≠ 0 → q ≠ 1 →
    ∀ d : ℤ, (∃ (L : List K) (m : K → ℤ), ∀ r : ℕ,
      powerSum (fun x => 2 * (m x : K)) L (r+1) = (d : K) * (q^(r+1) + 3)) ↔
      ∃ e : ℤ, d = 2 * e := by sorry

end OMA.S_mo_359309_c2
