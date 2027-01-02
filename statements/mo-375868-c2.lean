-- corrects: mo-375868
import Mathlib.Init

/-!
Counting good sets for the identity permutation, https://mathoverflow.net/questions/375868
Credit: @pankajarm
Partial answer for all sizes n and the identity permutation. We enumerate the
subsets as binary masks, including the empty set. The scanner starts with no
previous choice. After each selected position it permits a new choice exactly
after an even number of intervening omissions, so consecutive choices differ in
parity. The good-set count is odd exactly when 3 divides n. No claim is made
about the probability over random permutations.
-/

namespace OMA.S_mo_375868_c2

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

def alternating : Option Bool → List Bool → Bool
  | _, [] => true
  | none, false :: xs => alternating none xs
  | some b, false :: xs => alternating (some (!b)) xs
  | some false, true :: _ => false
  | _, true :: xs => alternating (some true) xs

def count (n : Nat) (s : Option Bool) : Nat :=
  ((masks n).filter (alternating s)).length

theorem main : ∀ n : Nat, count n none % 2 = 1 ↔ 3 ∣ n := by sorry

end OMA.S_mo_375868_c2
