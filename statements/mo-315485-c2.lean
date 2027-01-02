-- corrects: mo-315485
import Mathlib

/-!
https://mathoverflow.net/questions/315485

We address the algorithmic question by bounding exhaustive search, including
unsuccessful branches. At a node with remaining sum n, charge one visit and
(at positive depth) n trial divisibility tests, scanning 1 through n.
This is a pseudopolynomial search bound, excluding output construction and
bit costs. Counting alone needs only one addition per tree edge and decides
emptiness and nonuniqueness by comparison with zero and one.
-/
namespace OMA.S_mo_315485_c2

def IsPartition (n k : ℕ) (l : List ℕ) : Prop :=
  l.sum = n ∧ l.length = k ∧ (∀ a ∈ l, 0 < a) ∧
    l.Pairwise (fun a b => a < b ∧ a ∣ b)

/-- 'lo' is the least permitted first part. After dividing out the first part
the remaining ones are all strictly greater than one. -/
def partitions (lo : ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 0 then {[]} else ∅
  | k+1, n =>
    (n.divisors.filter (lo ≤ ·)).biUnion fun d =>
      (partitions 2 k (n/d - 1)).image fun l => d :: l.map (d * ·)

def count (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => ∑ d ∈ n.divisors.filter (lo ≤ ·), count 2 k (n/d - 1)

def probes (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => n+1 + ∑ d ∈ n.divisors.filter (lo ≤ ·), probes 2 k (n/d - 1)

theorem main : ∀ n k : ℕ,
    (∀ l, l ∈ partitions 1 k n ↔ IsPartition n k l) ∧
    (partitions 1 k n).card = count 1 k n ∧
    probes 1 k n ≤ 2 * (k+1) * (n+1)^2 := by sorry

end OMA.S_mo_315485_c2
