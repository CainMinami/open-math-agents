-- corrects: mo-404499
import Mathlib

/-!
Configuration space of 4 points as an orbifold, https://mathoverflow.net/questions/404499
Credit: @pankajarm
Partial answer: the local groups of the 4-orbifold of the question, which is the space of 4-point subsets `S` of `ℂ`
with sum `0` modulo multiplication by nonzero complex numbers (circle and scaling).
The group of `S` consists of the `w` with `w S = S`. It is the group of `d`-th roots of unity for some `d ≤ 4`, where
`d = 4` exactly for `S = {z | z ^ 4 = a ^ 4}`, `d = 3` exactly for `S = {0} ∪ {z | z ^ 3 = a ^ 3}` (with `a ≠ 0`), and
`d = 2` exactly for `S = {u, -u, v, -v}` with `u, v ≠ 0` and `u ^ 2 ≠ ± v ^ 2`; all other `S` have trivial group.
Filling in the order `p` locus and the finiteness of `B_4 / ⟨Z(B_4), σ₁ ^ p⟩` are not treated.
-/

namespace OMA.S_mo_404499_c2

/-- A configuration of four distinct points of `ℂ` with sum zero. -/
def IsConfig (S : Finset ℂ) : Prop := S.card = 4 ∧ ∑ z ∈ S, z = 0

/-- The complex numbers `w` with `w S = S`. -/
def stab (S : Finset ℂ) : Set ℂ := {w | (fun z => w * z) '' (S : Set ℂ) = S}

theorem main : ∀ S : Finset ℂ, IsConfig S →
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ stab S = {w | w ^ d = 1}) ∧
    (stab S = {w | w ^ 4 = 1} ↔ ∃ a : ℂ, a ≠ 0 ∧ ∀ z, z ∈ S ↔ z ^ 4 = a ^ 4) ∧
    (stab S = {w | w ^ 3 = 1} ↔ ∃ a : ℂ, a ≠ 0 ∧ ∀ z, z ∈ S ↔ z = 0 ∨ z ^ 3 = a ^ 3) ∧
    (stab S = {w | w ^ 2 = 1} ↔
      ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ u ^ 2 ≠ v ^ 2 ∧ u ^ 2 ≠ -v ^ 2 ∧ S = {u, -u, v, -v}) := by sorry

end OMA.S_mo_404499_c2
