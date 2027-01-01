-- corrects: mo-266591
import Mathlib

/-!
Efficient algorithm to construct path augmented graphs with smallest diameter?, https://mathoverflow.net/questions/266591
Credit: @pankajarm
Background result: the sharp Moore bound behind Gerhard Paseman's `Ω(log n)` comment. In a finite graph with
all degrees `≤ 3` (e.g. a path `Pₙ` plus a perfect matching), if every vertex is reached from a vertex `v` by a
walk of length `≤ D`, then `n + 2 ≤ 3 · 2^D`. Hence any such augmented path of diameter `D` has
`D ≥ log₂ ((n + 2) / 3)`. Not covered: the question itself (fastest algorithm for an optimal matching, and
its complexity), and whether the bound is attained by augmented paths.
-/

namespace OMA.S_mo_266591_c2

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ) (v : V), (∀ w, G.degree w ≤ 3) → (∀ w, ∃ p : G.Walk v w, p.length ≤ D) →
        Fintype.card V + 2 ≤ 3 * 2 ^ D := by sorry

end OMA.S_mo_266591_c2
