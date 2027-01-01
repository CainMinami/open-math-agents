-- corrects: mo-219947
import Mathlib

/-!
MathOverflow 219947. Distribution means the cumulative count of distinct
products at every natural threshold. Differences give all interval counts.
The elementary inclusion-exclusion algorithm uses only integer arithmetic,
without generating the product set. The auxiliary modulus d restricts the
count to multiples of d. Row k ends at k(q-1), and its overlap with earlier
rows imposes the additional divisibility condition k ∣ n.
-/
namespace OMA.S_mo_219947_c2

def prodSet (p q : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 p ×ˢ Finset.Ioo 0 q).image (fun x => x.1 * x.2)

def countRows (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, d, t =>
    let m := Nat.lcm d (k+1)
    let u := min t ((k+1)*(q-1))
    countRows q k d t + u / m - countRows q k m u

theorem main : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q →
    (prodSet p q).card = countRows q (p-1) 1 ((p-1)*(q-1)) ∧
    ∀ t : ℕ, ((prodSet p q).filter (· ≤ t)).card = countRows q (p-1) 1 t := by sorry

end OMA.S_mo_219947_c2
