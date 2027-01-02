-- corrects: mse-5011086
import Mathlib

/-!
https://math.stackexchange.com/questions/5011086

The source counts odd terms including the terminal 1. Thus d updates
give a (d+1)-step chain. Oddness of the next term requires removal
of the entire power of two. The inverse formula uses positive exponents
encoded by k+1, in forward order, evaluating from the terminal end.
The residue test ensures exact division and the strict bound excludes
the self-loop at 1.
-/

namespace OMA.S_mse_5011086_c2

def reaches : ℕ → ℕ → Prop
  | 0, x => x = 1
  | d+1, x => 1 < x ∧ Odd x ∧ ∃ y k : ℕ, Odd y ∧
      3*x + 1 = 2^(k+1)*y ∧ reaches d y

def generate : List ℕ → Option ℕ
  | [] => some 1
  | k :: ks => (generate ks).bind fun y =>
      let t := 2^(k+1)*y
      if 4 < t ∧ t % 3 = 1 then some ((t-1)/3) else none

theorem main : ∀ d x : ℕ, reaches d x ↔
    ∃ ks : List ℕ, ks.length = d ∧ generate ks = some x := by sorry

end OMA.S_mse_5011086_c2
