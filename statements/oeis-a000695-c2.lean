-- corrects: oeis-a000695
import Mathlib

/-!
John Tyler Rascoe's construction at https://oeis.org/A000695, following
https://oeis.org/A000695/a000695.jpg for partially occupied vertices.
-/
namespace OMA.S_oeis_a000695_c2

/-- Largest power of two dividing a positive stage number. -/
def width (n : ℕ) : ℕ :=
  if n = 0 ∨ n % 2 = 1 then 1 else 2 * width (n / 2)
termination_by n
decreasing_by omega

/-- Level sizes, deepest first. At odd stages add the root or one child
of a deepest leaf. At even stage t, fill all vacant child slots of old
vertices at depths ≥ t - width t, including those with a child already.
The first w-1 old levels are parents. Replace their child levels with
their full sizes, keeping the cutoff level and all shallower levels. -/
def levels (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let xs := levels k n
    let w := width (n + 1)
    if w = 1 then 1 :: xs
    else (xs.take (w - 1)).map (fun a => (k - 1) * a) ++ xs.drop (w - 2)

theorem main : ∀ k : ℕ, 2 < k → ∀ n : ℕ,
    (levels k n).sum = Nat.ofDigits k (Nat.digits 2 n) := by sorry

end OMA.S_oeis_a000695_c2
