-- corrects: oeis-a280417
import Mathlib

/-!
OEIS A280417 （https://oeis.org/A280417）给出的完整数表，长度从 0 到 22。
A010051 从正整数 1 开始。偏移量 s 对应起点 s + 1。
取所有偏移量的像，故只出现有限次的块也计入，每个不同的块只计一次。
-/

namespace OMA.S_oeis_a280417_c2

def block : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, s => decide (Nat.Prime (s + 1)) :: block n (s + 1)

noncomputable def complexity (n : ℕ) : ℕ :=
  (Set.range (block n)).ncard

theorem main :
    (List.range 23).map complexity =
      [1, 2, 4, 7, 9, 13, 16, 22, 28, 38, 48, 62, 76, 104, 132, 174,
       216, 273, 330, 435, 540, 700, 860] := by
  sorry

end OMA.S_oeis_a280417_c2
