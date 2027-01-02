-- corrects: mo-247422
import Mathlib

/-!
The proposed line interpolates the right limit at zero and the value at one.
The proposed approximation to Gamma nevertheless fails even in relative
asymptotics at infinity, with an explicit exponential bound for all x > 0.

https://mathoverflow.net/questions/247422
-/
namespace OMA.S_mo_247422_c2

open Real Filter Topology

noncomputable def line (x : ℝ) : ℝ :=
  (1 - exp (-eulerMascheroniConstant)) * x + exp (-eulerMascheroniConstant)

theorem main :
    Tendsto (fun x : ℝ => Gamma (x + 1) ^ (1 / x)) (𝓝[>] 0) (𝓝 (line 0)) ∧
    Gamma ((1 : ℝ) + 1) ^ (1 / (1 : ℝ)) = line 1 ∧
    (∀ x : ℝ, 0 < x → Gamma (x + 1) / line x ^ x ≤ 100 * exp (-x / 100)) ∧
    Tendsto (fun x : ℝ => Gamma (x + 1) / line x ^ x) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_247422_c2
