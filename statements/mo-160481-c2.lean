-- corrects: mo-160481
import Mathlib

/-!
Cycle removal process, https://mathoverflow.net/questions/160481
Credit: @pankajarm
`Step G H`: `H` is `G` with all edges of some cycle of `G` deleted; `Run t G`: `G` is reached from `K_n`
in exactly `t` steps (every outcome of the random process is a run). `main` proves deterministic bounds on
the stopping time: if a run of `t` steps ends in a forest, then `C(n,2) ≤ n * t + (n - 1)`, and for even `n`
also `3 * t + n / 2 ≤ C(n,2)` (the final forest has all degrees odd). So `τ` always lies between about `n/2`
and `n^2/6`. This is a partial answer: the typical value of `τ`, the expected number of components and the
giant component question are not covered.
-/

namespace OMA.S_mo_160481_c2

/-- One step of the process: delete all edges of a cycle of `G`. -/
def Step {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ (u : Fin n) (C : G.Walk u u), C.IsCycle ∧ H = G.deleteEdges {e | e ∈ C.edges}

/-- `Run t G`: `G` is obtained from the complete graph by exactly `t` steps. -/
inductive Run {n : ℕ} : ℕ → SimpleGraph (Fin n) → Prop
  | start : Run 0 ⊤
  | step {t : ℕ} {G H : SimpleGraph (Fin n)} : Run t G → Step G H → Run (t + 1) H

theorem main :
    ∀ (n t : ℕ) (G : SimpleGraph (Fin n)), Run t G → G.IsAcyclic →
      n.choose 2 ≤ n * t + (n - 1) ∧ (Even n → 3 * t + n / 2 ≤ n.choose 2) := by sorry

end OMA.S_mo_160481_c2
