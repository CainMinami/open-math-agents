-- corrects: mo-126546
import Mathlib

/-!
# Parity in the American put tree
https://mathoverflow.net/questions/126546

For fixed maturity the change from m to m+1 steps consists of repricing
the first m levels on the finer mesh and adding the last level. We isolate
the latter contribution exactly. The mesh term need not have a fixed sign.

A strict gain must travel through nodes where holding beats exercise.
For nonnegative rates it originates only in a strip around the strike.
Starting at or above strike, a path with all up moves first avoids early
exercise until it reaches that strip. Thus the strip is sampled at net
down counts j of the same parity as m. At the money only j = 0 works,
so the extra contribution is strictly positive for odd total depth and
zero for even depth. Away from the money the sampled indices can change
as the mesh changes. This is a mechanism for oscillation, not a claim
of universal ordering of adjacent prices.

For each odd m we also compare the actual fixed-maturity prices on an
open neighborhood of zero rate and spot K. In particular the strict
ordering persists at positive rates and off the money.
-/

namespace OMA.S_mo_126546_c2
noncomputable section

def up (σ t : ℝ) (n : ℕ) := Real.exp (σ * Real.sqrt (t / n))
def growth (r t : ℝ) (n : ℕ) := Real.exp (r * t / n)
def prob (u R : ℝ) := (R - 1/u) / (u - 1/u)

def put (K : ℝ) (x : ℝ) := max (K-x) 0

/-- a and b are the two discounted transition probabilities. -/
def tree (K u a b : ℝ) : ℕ → ℝ → ℝ
  | 0, x => put K x
  | m+1, x => max (put K x)
      (a * tree K u a b m (x*u) + b * tree K u a b m (x/u))

def price (K σ r t : ℝ) (n m : ℕ) (s : ℝ) :=
  let u := up σ t n
  let R := growth r t n
  let p := prob u R
  tree K u (p/R) ((1-p)/R) m s

/-- A path to a profitable final extension, with strict continuation
at every earlier node in the extended American tree. -/
def live (K u a b : ℝ) : ℕ → ℝ → Prop
  | 0, x => put K x < a * put K (x*u) + b * put K (x/u)
  | m+1, x => put K x < a * tree K u a b (m+1) (x*u) +
      b * tree K u a b (m+1) (x/u) ∧
      (live K u a b m (x*u) ∨ live K u a b m (x/u))

def strip (K u b x : ℝ) : Prop :=
  K < x*u ∧ x < K*u ∧ K-x < b*(K-x/u)

theorem main :
    ∀ (K s σ r t : ℝ) (m : ℕ), 0 < K → 0 < s → 0 < σ → 0 < t →
    let n := m+1
    let u := up σ t n
    let R := growth r t n
    let p := prob u R
    let V := price K σ r t
    let gain := (V n n s - V m m s) - (V n m s - V m m s)
    (Odd m → ∃ ε : ℝ, 0 < ε ∧ ∀ (ρ y : ℝ), |ρ| < ε → |y-K| < ε →
      0 < y ∧ growth ρ t m ∈ Set.Ioo (1/up σ t m) (up σ t m) ∧
      growth ρ t n ∈ Set.Ioo (1/u) u ∧
      price K σ ρ t n n y < price K σ ρ t m m y) ∧
    (1/u < R → R < u →
    0 ≤ gain ∧
    (0 < gain ↔ live K u (p/R) ((1-p)/R) m s) ∧
    (0 ≤ r →
      (0 < gain → ∃ i j : ℕ, i+j = m ∧ ∃ x : ℝ,
        s*u^i = x*u^j ∧ strip K u ((1-p)/R) x) ∧
      (K ≤ s → (0 < gain ↔ ∃ j k : ℕ, j + 2*k = m ∧ ∃ x : ℝ,
        s = x*u^j ∧ strip K u ((1-p)/R) x)) ∧
      (s = K → (0 < gain ↔ Odd n) ∧ (gain = 0 ↔ Even n)))) := by sorry

end
end OMA.S_mo_126546_c2
