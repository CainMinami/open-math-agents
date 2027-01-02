-- corrects: mo-420673
import Mathlib

/-!
Running maximum/supremum of Brownian motion: add information to make it a Markov process?,
https://mathoverflow.net/questions/420673
Credit: @pankajarm
This is a partial answer: it proves the random-walk analogue. Let S be a nearest-neighbour Markov chain on the integers
which steps from x to x + 1 with probability p(x) and to x - 1 with probability 1 - p(x) (simple random walk is
p = 1/2; a varying p is the discrete form of a general diffusion). Let M_n = max(S_0, ..., S_n) and let the age be the
time since M was last attained. Then X_n = (M_n, age_n) is a time-homogeneous Markov chain: there is a kernel T,
depending only on p, with P(X_0 = x_0, ..., X_(n+1) = x_(n+1)) = P(X_0 = x_0, ..., X_n = x_n) T(x_n, x_(n+1)).
That X is Markov for Brownian motion was stated by Yuval Peres in the comments; Brownian motion itself and the passage
to the limit are not covered.
-/

namespace OMA.S_mo_420673_c2

open MeasureTheory

/-- `M_n = max (s 0, ..., s n)`. -/
def runMax (s : ℕ → ℤ) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one s

/-- The last time `k ≤ n` with `s k = M_n`. -/
def lastMax (s : ℕ → ℤ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => s k = runMax s n) n

/-- `X_n = (M_n, n - last time the running maximum was attained)`. -/
def maxAge (s : ℕ → ℤ) (n : ℕ) : ℤ × ℕ := (runMax s n, n - lastMax s n)

/-- One-step probabilities: up with probability `p x`, down with probability `1 - p x`. -/
noncomputable def step (p : ℤ → ℝ) (x y : ℤ) : ℝ :=
  if y = x + 1 then p x else if y = x - 1 then 1 - p x else 0

/-- `S` is a Markov chain on `ℤ` (with any initial law) with one-step probabilities `step p`. -/
def IsWalk {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : ℤ → ℝ) (S : ℕ → Ω → ℤ) : Prop :=
  (∀ n, Measurable (S n)) ∧ ∀ (n : ℕ) (s : ℕ → ℤ),
    P.real {ω | ∀ i ≤ n + 1, S i ω = s i} = P.real {ω | ∀ i ≤ n, S i ω = s i} * step p (s n) (s (n + 1))

theorem main : ∀ p : ℤ → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ 1) →
    ∃ T : ℤ × ℕ → ℤ × ℕ → ℝ, (∀ x y, 0 ≤ T x y) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : ℕ → Ω → ℤ),
        IsWalk P p S → ∀ (n : ℕ) (x : ℕ → ℤ × ℕ),
          P.real {ω | ∀ i ≤ n + 1, maxAge (fun k => S k ω) i = x i} =
            P.real {ω | ∀ i ≤ n, maxAge (fun k => S k ω) i = x i} * T (x n) (x (n + 1)) := by sorry

end OMA.S_mo_420673_c2
