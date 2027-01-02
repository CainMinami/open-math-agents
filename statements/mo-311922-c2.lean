-- corrects: mo-311922
import Mathlib

/-!
Relating bordism groups of Spin_c and (Spin × SU(N))/Z_2 to that of U(N), https://mathoverflow.net/questions/311922
Credit: @pankajarm
Background result on the structure group. `π : S → T` stands for `Spin(d) → SO(d)` (any surjective group map
with kernel `{1, ε}`). For even `n`, the map `(s, A) ↦ (π s, det A)` on `S × U(n)` kills the diagonal `(ε, -I)`
(since `det (-A) = det A`), is onto `T × U(1)`, and its kernel is `{(1, B), (ε, -B) : B ∈ SU(n)}`. So
this map exhibits `(Spin × U(n))/Z₂` as an extension of `SO × U(1)` by `SU(n)`. The bordism groups themselves
are not covered.
-/

namespace OMA.S_mo_311922_c2

theorem main : ∀ (S T : Type) [Group S] [Group T] (π : S →* T) (ε : S), Function.Surjective π →
    (∀ s, π s = 1 ↔ s = 1 ∨ s = ε) → ∀ n : ℕ, 0 < n → Even n →
    (∀ A ∈ Matrix.unitaryGroup (Fin n) ℂ, (-A).det = A.det) ∧
    (∀ (t : T) (u : ℂ), ‖u‖ = 1 → ∃ s : S, ∃ A ∈ Matrix.unitaryGroup (Fin n) ℂ, π s = t ∧ A.det = u) ∧
    (∀ (s : S), ∀ A ∈ Matrix.unitaryGroup (Fin n) ℂ, π s = 1 → A.det = 1 →
      ∃ B ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, (s = 1 ∧ A = B) ∨ (s = ε ∧ A = -B)) := by sorry

end OMA.S_mo_311922_c2
