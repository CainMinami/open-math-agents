-- corrects: mo-78215
import Mathlib

/-!
Michael Hardy, https://mathoverflow.net/questions/78215

The source gives a preference, without a numerical objective. We compute the tradeoff
for every prime ceiling B and every initial size k. Maximize the number of distinct
primes added, counting the initial primes against the ceiling too. Varying B allows
a larger prime when it opens up a better yield. No horizon is specified or imposed
on competitors. The search stops a branch as soon as a prime exceeds B or a step
fails to enlarge the set (e.g. subtracting one from two). True means addition.
-/
namespace OMA.S_mo_78215_c2

abbrev Plan := Finset ℕ × List Bool

def step (s : Finset ℕ) (b : Bool) : Finset ℕ :=
  let n := ∏ p ∈ s, p
  s ∪ (if b then n + 1 else n - 1).primeFactors

def run (s : Finset ℕ) (w : List Bool) := w.foldl step s

def pool (B : ℕ) := (Finset.range (B + 1)).filter Nat.Prime

def yieldCount (a : Plan) := (run a.1 a.2).card - a.1.card

def feasible (B k : ℕ) (a : Plan) : Prop :=
  a.1.card = k ∧ (∀ p ∈ a.1, Nat.Prime p) ∧
    ∀ p ∈ run a.1 a.2, p ≤ B

def paths (P s : Finset ℕ) : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun b : Bool =>
      if s ⊂ step s b ∧ step s b ⊆ P then
        (paths P (step s b) n).image (List.cons b)
      else ∅)

def candidates (B k : ℕ) : Finset Plan :=
  let P := pool B
  (P.powersetCard k).biUnion fun s =>
    (paths P s (P.card - k)).image (Prod.mk s)

def solve (B k : ℕ) : Finset Plan :=
  let C := candidates B k
  let best := C.sup yieldCount
  C.filter fun a => yieldCount a = best

theorem main : ∀ B k : ℕ,
    ((solve B k).Nonempty ↔ k ≤ (pool B).card) ∧
    ∀ a ∈ solve B k, feasible B k a ∧
      ∀ c : Plan, feasible B k c → yieldCount c ≤ yieldCount a := by sorry

end OMA.S_mo_78215_c2
