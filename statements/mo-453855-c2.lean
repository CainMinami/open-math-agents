-- corrects: mo-453855
import Mathlib

/-!
# Expected completion time of the ordered exam queue
MathOverflow 453855, Lucas, https://mathoverflow.net/questions/453855

A task is a (person, exam) pair. Both coordinates must be processed in order.
At each slot all minimal unfinished tasks are tried with independent fair coins.
The tail probability conditions on the first slot, including the all-fail outcome.

The answer is a finite sum over rectangular arrays of batches of successes.
Delete all all-fail slots, then pad on the right with empty batches to length n².
With r available tasks, each particular nonempty batch has conditional probability
1/(2^r - 1), and the mean time to that batch is 2^r/(2^r - 1).
The product gives the array probability and the sum gives its conditional duration.
-/

namespace OMA.S_mo_453855_c2

abbrev Tasks (n : ℕ) := Finset (Fin n × Fin n)

def ready {n : ℕ} (s : Tasks n) : Tasks n :=
  s.filter fun b => ∀ a ∈ s, a ≤ b → b ≤ a

def moves {n : ℕ} (s : Tasks n) : Finset (Tasks n) :=
  (ready s).powerset.erase ∅

noncomputable def survival {n : ℕ} : ℕ → Tasks n → ℝ
  | 0, s => if s = ∅ then 0 else 1
  | t + 1, s => if s = ∅ then 0 else
      (survival t s + ∑ u ∈ moves s, survival t (s \ u)) / (2 : ℝ) ^ (ready s).card

/-- Tasks still outstanding immediately before column i. -/
def remaining {n k : ℕ} (s : Tasks n) (f : Fin k → Tasks n) (i : Fin k) : Tasks n :=
  s.filter fun a => ∀ j, j < i → a ∉ f j

def batches {n : ℕ} (s : Tasks n) : Finset (Tasks n) :=
  if s = ∅ then {∅} else moves s

def weight {n : ℕ} (s u : Tasks n) : ℚ :=
  if u ∈ batches s then 1 / (batches s).card else 0

def duration {n : ℕ} (s : Tasks n) : ℚ :=
  if s = ∅ then 0 else (2 : ℚ) ^ (ready s).card / (moves s).card

def formula {n : ℕ} (s : Tasks n) (k : ℕ) : ℚ :=
  ∑ f : Fin k → Tasks n,
    (∏ i, weight (remaining s f i) (f i)) * (∑ i, duration (remaining s f i))

theorem main : ∀ n : ℕ, HasSum (fun t => survival t (Finset.univ : Tasks n))
    (formula (Finset.univ : Tasks n) (n * n) : ℝ) := by sorry

end OMA.S_mo_453855_c2
