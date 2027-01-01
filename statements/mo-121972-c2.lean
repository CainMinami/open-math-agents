-- corrects: mo-121972
import Mathlib

namespace OMA.S_mo_121972_c2

/-!
MathOverflow 121972. Supervised selection of a teacher-to-student trajectory map.
Resample both timestamped traces on a common regular grid starting at time zero.
A candidate sees the teacher trajectory alone. For example, include timeWarp
with the identity, a fixed delay (truncated subtraction), and half speed.
Candidates may also use spatial information or the entire teacher history.

Score each paired session by the fraction of student positions missed by more
than 50 pixels. Minimize total score over the paired training sessions.
We assume independent identically distributed *sessions* from any finite
population with rational masses. Within-session dependence is unrestricted.
For n sessions (e.g. 40), the mean squared positive excess in fresh-session
miss rate over any fixed candidate is at most the number of candidates / n.
This is a relative guarantee. Absolute accuracy depends on the candidate family.
-/

abbrev Point := ℚ × ℚ
abbrev Trace (m : ℕ) := Fin (m+1) → Point
abbrev Session (m : ℕ) := Trace m × Trace m
abbrev Predictor (m : ℕ) := Trace m → Trace m

variable {m k d : ℕ}

def timeWarp (f : ℕ → ℕ) (hf : ∀ i, f i ≤ i) : Predictor m :=
  fun teacher i => teacher ⟨f i.val, lt_of_le_of_lt (hf _) i.isLt⟩

def miss (x y : Point) : ℚ :=
  if (x.1 - y.1)^2 + (x.2 - y.2)^2 ≤ 50^2 then 0 else 1

def loss (h : Predictor m) (s : Session m) : ℚ :=
  (∑ i, miss (h s.1 i) (s.2 i)) / ((m : ℚ) + 1)

def score (h : Predictor m) (xs : List (Session m)) : ℚ :=
  (xs.map (loss h)).sum

noncomputable def train (H : Fin (k+1) → Predictor m) (xs : List (Session m)) :
    Predictor m :=
  H (Finset.exists_min_image Finset.univ (fun i => score (H i) xs)
    Finset.univ_nonempty).choose

def risk (pop : Fin d → Session m) (p : Fin d → ℚ) (h : Predictor m) : ℚ :=
  ∑ i, p i * loss h (pop i)

/-- Expectation over n independent draws of paired sessions with replacement. -/
def iid (pop : Fin d → Session m) (p : Fin d → ℚ) :
    ℕ → (List (Session m) → ℚ) → ℚ
  | 0, F => F []
  | n+1, F => iid pop p n (fun xs => ∑ i, p i * F (pop i :: xs))

theorem main :
    ∀ (m k d n : ℕ), 0 < n →
    ∀ (pop : Fin d → Session m) (p : Fin d → ℚ), (∀ i, 0 ≤ p i) →
    (∑ i, p i) = 1 → ∀ (H : Fin (k+1) → Predictor m) (j : Fin (k+1)),
      iid pop p n (fun xs =>
        (max 0 (risk pop p (train H xs) - risk pop p (H j)))^2) ≤
        ((k : ℚ) + 1) / n := by sorry

end OMA.S_mo_121972_c2
