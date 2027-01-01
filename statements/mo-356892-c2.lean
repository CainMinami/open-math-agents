-- corrects: mo-356892
import Mathlib

/-!
# Transfinite algorithms — traversal of the two-way infinite path

https://mathoverflow.net/questions/356892

Start with any connected visited interval containing vertex 0 in the integer
path. Its state records the lengths of the visited prefixes on the negative
and positive rays. An infinite length means the whole ray has been visited.
Visit either adjacent unvisited vertex, taking the only available one if
forced. The goal is to visit every vertex. After completion we pad by idling.

At a limit take the union of the visited intervals (coordinatewise supremum).
We use two successive blocks of length ω, with independent arbitrary choices.
The theorem proves convergence from every state, completion by the second
limit and attainment of this bound as a first completion time.
-/

namespace OMA.S_mo_356892_c2

open Filter Topology Ordinal

abbrev State := ℕ∞ × ℕ∞

noncomputable def step (s : State) (left : Bool) : State :=
  if s.1 = ⊤ then (⊤, s.2 + 1)
  else if s.2 = ⊤ then (s.1 + 1, ⊤)
  else if left then (s.1 + 1, s.2) else (s.1, s.2 + 1)

noncomputable def walk (s : State) (c : ℕ → Bool) : ℕ → State
  | 0 => s
  | n + 1 => step (walk s c n) (c n)

noncomputable def limitState (s : State) (c : ℕ → Bool) : State :=
  (⨆ n, (walk s c n).1, ⨆ n, (walk s c n).2)

def finished (s : State) (c d : ℕ → Bool) : Set Ordinal.{0} :=
  {t | (∃ n : ℕ, t = ↑n ∧ walk s c n = ⊤) ∨
       (∃ n : ℕ, t = ω + ↑n ∧ walk (limitState s c) d n = ⊤) ∨
       (t = ω + ω ∧ limitState (limitState s c) d = ⊤)}

theorem main :
    (∀ s : State, s.1 ≠ ⊤ → s.2 ≠ ⊤ → step s true ≠ step s false) ∧
    (∀ s c, Tendsto (walk s c) atTop (𝓝 (limitState s c))) ∧
    (∀ s c d, limitState (limitState s c) d = ⊤ ∧
      ∃ t, IsLeast (finished s c d) t ∧ t ≤ ω + ω) ∧
    (∃ c d, limitState (0, 0) c ≠ ⊤ ∧
      IsLeast (finished (0, 0) c d) (ω + ω)) := by
  sorry

end OMA.S_mo_356892_c2
