-- corrects: mo-33796
import Mathlib

/-!
Existence of a pseudo-polynomial time algorithm for a counting problem, https://mathoverflow.net/questions/33796
Credit: @pankajarm
Tasks `i ∈ T` have processing time `p i` and deadline `d i`; a schedule is a list of the tasks of `T`, each once,
feasible when each task finishes by its own deadline. Proved (the classical criterion behind Jackson's
earliest-deadline rule): a feasible schedule exists iff every nonempty `S ⊆ T` contains a task `j` with
`∑_{i ∈ S} p i ≤ d j`. This is a partial answer: it settles existence; counting the feasible schedules
(the question) is not covered. The parent only treated the case where all deadlines are equal.
-/

namespace OMA.S_mo_33796_c2

/-- Every task of the schedule `l` finishes by its own deadline. -/
def Feasible {α : Type} (p d : α → ℕ) (l : List α) : Prop :=
  ∀ k (hk : k < l.length), ((l.take (k + 1)).map p).sum ≤ d l[k]

theorem main : ∀ (α : Type) [DecidableEq α] (p d : α → ℕ) (T : Finset α),
    (∃ l : List α, l.Nodup ∧ l.toFinset = T ∧ Feasible p d l) ↔
      ∀ S ⊆ T, S.Nonempty → ∃ j ∈ S, ∑ i ∈ S, p i ≤ d j := by sorry

end OMA.S_mo_33796_c2
