-- corrects: mo-135671
import Mathlib

namespace OMA.S_mo_135671_c2

/-!
令 z = tq。在 |z| < 1 时，原级数的和等于 ₁φ₁(q; zq; q; zq) / (1 - z)。
下式直接写出变换后的级数。对 0 < |z| < 1，原级数的相邻项比值趋于 z，
新级数的相邻项比值为 -z q^(n+1) / (1 - z q^(n+1))，趋于零。
-/

noncomputable def poch (a : ℂ) (q : ℝ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - a * (q : ℂ) ^ j)

theorem main : ∀ (q : ℝ), 0 < q → q < 1 → ∀ (t : ℂ),
    let z := t * (q : ℂ)
    let u := fun n : ℕ => z ^ n * poch q q n
    (Summable u ↔ ‖z‖ < 1) ∧
    (‖z‖ < 1 → ∃ s : ℂ, HasSum u s ∧
      HasSum (fun n : ℕ =>
        (-z) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) / poch z q (n + 1)) s) := by
  sorry

end OMA.S_mo_135671_c2
