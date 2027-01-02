-- corrects: oeis-a165141
import Mathlib

/-!
Sun's limit conjecture from https://oeis.org/A165141.
Take the limit along attained positive counts, so the separate conjecture
that every positive count occurs is unnecessary. The empirical
bound is omitted. All three indices start at zero.
-/

namespace OMA.S_oeis_a165141_c2

/-- The triangular term j(j-1)/2, defined by its ordinary recurrence. -/
def triangle : ℕ → ℕ
  | 0 => 0
  | j+1 => triangle j+j
def value (t : ℕ × ℕ × ℕ) : ℕ :=
  t.1^2 + 3*triangle t.2.1+t.2.1 + 4*triangle t.2.2+t.2.2

noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {v : ℕ × ℕ × ℕ // value v = n}

def attained : Set ℕ := {k | 0 < k ∧ ∃ n : ℕ, 0 < n ∧ count n = k}

noncomputable def first (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 0<n ∧ count n=k then Nat.find h else 0

open Filter

theorem main :
    ∃ c : ℝ, (11:ℝ)/10 < c ∧ c < (6:ℝ)/5 ∧
      Tendsto (fun k : ℕ => (first k : ℝ) / (k : ℝ)^2)
        (atTop ⊓ Filter.principal attained) (nhds c) := by
  sorry

end OMA.S_oeis_a165141_c2
