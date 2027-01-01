-- corrects: mo-440614
import Mathlib

/-!
# A finite Neumann series for holonomic recurrences

https://mathoverflow.net/questions/440614 asks for general solution methods.
For order d the equation starts at n = d. Split off the coefficient q
of a(n) and index the remaining polynomials by lags 1 through d.
The seed supplies the first d values and a parameter at each singular row.
At any index n the series terminates after at most n strict backward steps.
The remaining equations constrain only the parameters, including when q
vanishes identically. For nonsingular rows no compatibility test is needed.
-/

namespace OMA.S_mo_440614_c2

noncomputable section
variable {K : Type} [Field K] {d : ℕ}

def tail (p : Fin d → Polynomial K) (a : ℕ → K) (n : ℕ) : K :=
  ∑ i : Fin d, (p i).eval (n : K) * a (n - (i.val + 1))

def step (q : Polynomial K) (p : Fin d → Polynomial K) (a : ℕ → K) (n : ℕ) : K :=
  if n < d then 0 else -(tail p a n) / q.eval (n : K)

open Classical in
def seed (q : Polynomial K) (d : ℕ) (b : ℕ → K) (n : ℕ) : K :=
  if n < d ∨ q.eval (n : K) = 0 then b n else 0

def series (q : Polynomial K) (p : Fin d → Polynomial K) (b : ℕ → K) (n : ℕ) : K :=
  ∑ j ∈ Finset.range (n + 1), ((step q p)^[j] (seed q d b)) n

theorem main : ∀ (K : Type) [Field K] (d : ℕ) (q : Polynomial K)
    (p : Fin d → Polynomial K) (a : ℕ → K),
    (∀ n, d ≤ n → q.eval (n : K) * a n + tail p a n = 0) ↔
    ∃ b : ℕ → K, a = series q p b ∧
      ∀ n, d ≤ n → q.eval (n : K) = 0 → tail p (series q p b) n = 0 := by sorry

end
end OMA.S_mo_440614_c2
