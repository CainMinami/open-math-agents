-- corrects: mse-4932367
import Mathlib

/-!
Busy Beaver oracle applications and a cross-check between two oracle answers.
https://math.stackexchange.com/questions/4932367

The tape is blank outside the finite set of ones. A machine includes its start
state (equivalently one may rename it to state zero). Halting freezes the tape.
The oracle supplies maximum final numbers of ones, never running times.
-/

namespace OMA.S_mse_4932367_c2

abbrev Machine (n : ℕ) :=
  Fin n × (Fin n → Bool → Bool × Bool × Option (Fin n))

abbrev Config (n : ℕ) := Option (Fin n) × ℤ × Finset ℤ

def move (x : ℤ) (d : Bool) := if d then x + 1 else x - 1

def writeBit (s : Finset ℤ) (x : ℤ) (b : Bool) :=
  if b then insert x s else s.erase x

variable {n : ℕ}

def step (M : Machine n) : Config n → Config n
  | (none, x, s) => (none, x, s)
  | (some q, x, s) =>
    let (b, d, r) := M.2 q (decide (x ∈ s))
    (r, move x d, writeBit s x b)

def run (M : Machine n) : ℕ → Config n
  | 0 => (some M.1, 0, ∅)
  | t + 1 => step M (run M t)

def Halts (M : Machine n) := ∃ t, (run M t).1 = none

noncomputable def score (M : Machine n) : ℕ := by
  classical
  exact if h : Halts M then (run M (Nat.find h)).2.2.card else 0

noncomputable def sigmaBB (n : ℕ) := Finset.univ.sup (score (n := n))

def limit (n k : ℕ) := (n + 1) * ((2*k + 1) * 2^(2*k + 1))

def simulate (M : Machine n) (k : ℕ) := run M (limit n k)

def checkValue (n k : ℕ) :=
  (Finset.univ : Finset (Machine n)).sup fun M =>
    let c := simulate M k
    if c.1 = none then c.2.2.card else 0

/-- One larger query decides blank-tape halting and independently recomputes
the smaller answer by finite simulation. This is a necessary consistency test. -/
theorem main : ∀ oracle : ℕ → ℕ, (∀ n, oracle n = sigmaBB n) →
    ∀ n, (∀ M : Machine n, Halts M ↔ (simulate M (oracle (3*n + 2))).1 = none) ∧
      oracle n = checkValue n (oracle (3*n + 2)) := by sorry

end OMA.S_mse_4932367_c2
