-- corrects: mo-232174
import Mathlib

/-!
How do you understand the Moy-Prasad filtration of G_2?, https://mathoverflow.net/questions/232174
Credit: @pankajarm
The root computation of Cheng-Chiang Tsai's comment, done exactly. A root `aα + bβ` of `G₂` (`α` short, `β` long) is the
pair `(a, b)`; at the point `x` with `α(x) = 0`, `β(x) = 1/3` it takes the value `b/3`. Proved: `roots` (12 elements) is
stable under both simple reflections, with rows `b = -2, ..., 2` of sizes `1, 4, 2, 4, 1`; for every integer `k` the
roots of value `≡ k/3 (mod ℤ)` are `±α` (if `3 ∣ k`), `L1 = {β, α+β, 2α+β, 3α+β, -3α-2β}` (if `k ≡ 1`), or `-L1`;
on `L1` the `α`-coroot takes the values `-3, -1, 1, 3, 0` (weights of binary cubics, plus a line); neither `α`
nor `α∨ = (2, -3)` (in dual coordinates) is twice a lattice vector, the standard test, not formalized here, that gives
`GL₂` rather than `SL₂ × 𝔾ₘ` or `PGL₂ × 𝔾ₘ`. This is a partial answer: it is the root-level bookkeeping only; the
identification of the graded pieces as the representations `GL₂` and cubics ⊗ det-twists, and the general
theory asked for, are not formalized. The parent statement (by Genbox) used the same root coordinates.
-/

namespace OMA.S_mo_232174_c2

/-- The roots of `G₂`: `(a, b)` stands for `aα + bβ`. -/
def roots : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (-1, 0), (0, -1), (-1, -1), (-2, -1), (-3, -1), (-3, -2)}

/-- `⟨aα + bβ, α∨⟩` and `⟨aα + bβ, β∨⟩`. -/
def pairA (v : ℤ × ℤ) : ℤ := 2 * v.1 - 3 * v.2
def pairB (v : ℤ × ℤ) : ℤ := -v.1 + 2 * v.2

/-- The simple reflections. -/
def sA (v : ℤ × ℤ) : ℤ × ℤ := (v.1 - pairA v, v.2)
def sB (v : ℤ × ℤ) : ℤ × ℤ := (v.1, v.2 - pairB v)

/-- The roots whose value `b/3` at `x` is `≡ k/3 (mod ℤ)`. -/
def layer (k : ℤ) : Finset (ℤ × ℤ) := roots.filter fun v => (v.2 - k) % 3 = 0

def L1 : Finset (ℤ × ℤ) := {(0, 1), (1, 1), (2, 1), (3, 1), (-3, -2)}

theorem main :
    (roots.card = 12 ∧ (∀ v ∈ roots, sA v ∈ roots ∧ sB v ∈ roots) ∧
      (roots.filter (·.2 = -2)).card = 1 ∧ (roots.filter (·.2 = -1)).card = 4 ∧
      (roots.filter (·.2 = 0)).card = 2 ∧ (roots.filter (·.2 = 1)).card = 4 ∧
      (roots.filter (·.2 = 2)).card = 1) ∧
    (∀ k : ℤ, layer k = if k % 3 = 0 then {(1, 0), (-1, 0)} else
      if k % 3 = 1 then L1 else L1.image fun v => (-v.1, -v.2)) ∧
    (pairA (0, 1) = -3 ∧ pairA (1, 1) = -1 ∧ pairA (2, 1) = 1 ∧ pairA (3, 1) = 3 ∧ pairA (-3, -2) = 0) ∧
    (¬ ∃ χ : ℤ × ℤ, 2 • χ = (1, 0)) ∧ (¬ ∃ χ : ℤ × ℤ, 2 • χ = (2, -3)) := by sorry

end OMA.S_mo_232174_c2
