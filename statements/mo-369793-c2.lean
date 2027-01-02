-- corrects: mo-369793
import Mathlib

/-!
MathOverflow 369793 asks whether one can improve on direct iteration.
Reindexing the equation for y gives simultaneous updates of the pair.
With no regularity or representation specified, consider deterministic
exact black-box search. One call returns both coordinates. A strategy can
choose any real query using all previous answers, with unrestricted
computation between calls. Unused calls can be padded by ignored queries.

Even granting a known bound n on reaching the unique fixed point from
zero, the optimal worst-case budget is exactly n. This rules out uniform
acceleration under mere existence, without addressing structured inputs
or approximate or randomized methods.
-/

namespace OMA.S_mo_369793_c2

abbrev Point := ℝ × ℝ

def update (f g : ℝ → ℝ → ℝ) (p : Point) : Point :=
  (f p.1 p.2, g p.1 p.2)

def Strategy : ℕ → Type
  | 0 => Point
  | k + 1 => Point × (Point → Strategy k)

def run (F : Point → Point) : (k : ℕ) → Strategy k → Point
  | 0, p => p
  | k + 1, a => run F k (a.2 (F a.1))

def iterateFrom : (n : ℕ) → Point → Strategy n
  | 0, p => p
  | n + 1, p => (p, iterateFrom n)

def solves (n k : ℕ) (a : Strategy k) : Prop :=
  ∀ f g : ℝ → ℝ → ℝ, (∃! p : Point, update f g p = p) →
    update f g ((update f g)^[n] 0) = (update f g)^[n] 0 →
    update f g (run (update f g) k a) = run (update f g) k a

theorem main : ∀ n : ℕ, solves n n (iterateFrom n 0) ∧
    ∀ k : ℕ, k < n → ∀ a : Strategy k, ¬ solves n k a := by sorry

end OMA.S_mo_369793_c2
