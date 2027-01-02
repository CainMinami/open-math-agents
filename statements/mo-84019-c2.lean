-- corrects: mo-84019
import Mathlib

/-!
What is 'arch' in Vershik-Kerov's 1984 paper?, https://mathoverflow.net/questions/84019
Credit: @pankajarm
Background result on the answer given in the comments (Henry Cohn, Fedor Petrov, KConrad): `arch` is the inverse
hyperbolic cosine, `arch x = log (x + √(x² - 1))` for `x ≥ 1`. Proved: `arch (cosh y) = |y|` for every real `y`;
`arch x = ∫ t in 1..x, 1 / √(t² - 1)` for `x ≥ 1`; and `arch` is strictly increasing on `[1, ∞)`.
That the paper uses this notation is a reading of the text and is not formalized.
-/

namespace OMA.S_mo_84019_c2

/-- The inverse hyperbolic cosine by its logarithmic formula. -/
noncomputable def arch (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))

theorem main :
    (∀ y : ℝ, arch (Real.cosh y) = |y|) ∧
    (∀ x : ℝ, 1 ≤ x → arch x = ∫ t in (1 : ℝ)..x, 1 / Real.sqrt (t ^ 2 - 1)) ∧
    StrictMonoOn arch (Set.Ici 1) := by
  sorry

end OMA.S_mo_84019_c2
