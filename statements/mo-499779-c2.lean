-- corrects: mo-499779
import Mathlib

/-!
Why did D. H. Lehmer skip d=3?, https://mathoverflow.net/questions/499779
Credit: @pankajarm
Partial answer: the complete list of pairs `(N, N + 3)` of `{2, 3}`-smooth positive integers (both of the form
`2^a * 3^b`): `N ∈ {1, 3, 6, 9, 24}`. The proof reduces to consecutive `{2, 3}`-smooth pairs (Størmer's case
`d = 1`) and elementary congruences mod 8. Larger prime sets such as `{2, 3, 5}`, and the historical question of why
Lehmer's tables omit `d = 3`, are not covered.
-/

namespace OMA.S_mo_499779_c2

/-- `n` is `{2, 3}`-smooth: `n = 2^a * 3^b` for some `a b`. -/
def Smooth23 (n : ℕ) : Prop := ∃ a b : ℕ, n = 2 ^ a * 3 ^ b

theorem main : ∀ N : ℕ, (Smooth23 N ∧ Smooth23 (N + 3)) ↔ N ∈ ({1, 3, 6, 9, 24} : Finset ℕ) := by
  sorry

end OMA.S_mo_499779_c2
