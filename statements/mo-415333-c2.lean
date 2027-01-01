-- corrects: mo-415333
import Mathlib

/-!
Fastest sine of a large power of 2, https://mathoverflow.net/questions/415333
Credit: @pankajarm
Proved: `sin (2^(n+1)) = sin (2π · fract (2^n / π))`, so `sin (2^(n+1))` depends only on the binary
digits of `1/π` from position `n+1` on; and the error bound behind the method of the comments
(Carlo Beenakker: reduce `2^n` mod `2π`; François Brunault: shift `1/π` and keep the fractional part):
if `r` approximates `1/π`, then `|sin (2π · fract (2^n r)) - sin (2^(n+1))| ≤ 2^(n+1) π |r - 1/π|`.
This is a partial answer: it justifies that algorithm with error analysis; the fastest possible running
time, and any lower bound on it, is not covered.
-/

namespace OMA.S_mo_415333_c2

open Real

theorem main :
    (∀ n : ℕ, Real.sin ((2 : ℝ) ^ (n + 1)) = Real.sin (2 * π * Int.fract ((2 : ℝ) ^ n / π))) ∧
    (∀ (n : ℕ) (r : ℝ),
      |Real.sin (2 * π * Int.fract ((2 : ℝ) ^ n * r)) - Real.sin ((2 : ℝ) ^ (n + 1))|
        ≤ (2 : ℝ) ^ (n + 1) * π * |r - 1 / π|) := by sorry

end OMA.S_mo_415333_c2
