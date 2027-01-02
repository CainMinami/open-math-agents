-- corrects: oeis-a289072
import Mathlib

/-!
Clark Kimberling, OEIS A289071 and A289072, https://oeis.org/A289072
(OEIS Foundation, CC BY-SA 4.0).

We generate the fixed point from left to right, one replacement block at a time.
The seed pair 00 gives 0010. Each subsequent input pair is already in the
generated prefix. The proof checks this and excludes 11. False denotes zero.
The first prefix containing n zeros ends at the one-based position of zero n.
The strict upper bound in the entry has exactly two exceptions.
-/
namespace OMA.S_oeis_a289072_c2
open Filter Topology

def block : Bool → Bool → List Bool
  | false, false => [false,false,true,false]
  | false, true => [false,true,false]
  | true, false => [true,false,false]
  | true, true => [true,true]

def word : ℕ → List Bool
  | 0 => []
  | 1 => block false false
  | k + 2 =>
    let w := word (k+1)
    w ++ block (w.getD (2*(k+1)) false) (w.getD (2*(k+1)+1) false)

def positions (n : ℕ) : Set ℕ :=
  {m | ∃ k, m ≤ (word k).length ∧ ((word k).take m).count false = n}

noncomputable def a (n : ℕ) := sInf (positions n)

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.sqrt 2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < Real.sqrt 2 - (a n : ℝ) / n ∧
      Real.sqrt 2 - (a n : ℝ) / n ≤ -1 + Real.sqrt 2 ∧
      (Real.sqrt 2 - (a n : ℝ) / n = -1 + Real.sqrt 2 ↔ n ≤ 2) := by sorry

end OMA.S_oeis_a289072_c2
