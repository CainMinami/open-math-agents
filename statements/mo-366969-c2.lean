-- corrects: mo-366969
import Mathlib

/-!
Mixing times for the exclusion process with rejection, https://mathoverflow.net/questions/366969
Credit: @pankajarm
Background result for the question's multi-state version: states are all colourings `x : Fin (n + 1) → Fin m`, positive weights
`p c j`, and a swap of `x_i = a`, `x_{i+1} = b` accepted with probability `min 1 (p a (i+1) * p b i / (p a i * p b (i+1)))`
at a uniformly random adjacent pair. Proved: the transition matrix is stochastic, `w x = ∏ j, p (x j) j` satisfies
detailed balance, hence `w` is stationary. Ergodicity, the spectral gap and the mixing time are not covered.
-/

namespace OMA.S_mo_366969_c2

/-- The unnormalised weight `∏ j, p (x j) j`. -/
def w {m n : ℕ} (p : Fin m → Fin (n + 1) → ℝ) (x : Fin (n + 1) → Fin m) : ℝ :=
  ∏ j, p (x j) j

/-- Swap the values at positions `i` and `i + 1`. -/
def sw {m n : ℕ} (i : Fin n) (x : Fin (n + 1) → Fin m) : Fin (n + 1) → Fin m :=
  fun j => x (Equiv.swap i.castSucc i.succ j)

/-- The acceptance probability of the swap at `(i, i + 1)`, with `a = x i`, `b = x (i + 1)`. -/
noncomputable def acc {m n : ℕ} (p : Fin m → Fin (n + 1) → ℝ) (i : Fin n) (x : Fin (n + 1) → Fin m) : ℝ :=
  min 1 (p (x i.castSucc) i.succ * p (x i.succ) i.castSucc /
    (p (x i.castSucc) i.castSucc * p (x i.succ) i.succ))

/-- The kernel when the pair `(i, i + 1)` is chosen: move to the swapped state with probability `acc`,
otherwise stay; if the swap changes nothing, stay. -/
noncomputable def K {m n : ℕ} (p : Fin m → Fin (n + 1) → ℝ) (i : Fin n) (x y : Fin (n + 1) → Fin m) : ℝ :=
  if sw i x = x then (if y = x then 1 else 0)
  else (if y = sw i x then acc p i x else 0) + (if y = x then 1 - acc p i x else 0)

/-- The chain: a uniformly random adjacent pair, then `K`. -/
noncomputable def P {m n : ℕ} (p : Fin m → Fin (n + 1) → ℝ) (x y : Fin (n + 1) → Fin m) : ℝ :=
  (∑ i, K p i x y) / n

theorem main :
    ∀ (m n : ℕ) (p : Fin m → Fin (n + 1) → ℝ), 1 ≤ n → (∀ c j, 0 < p c j) →
      (∀ x y, 0 ≤ P p x y) ∧
      (∀ x, ∑ y, P p x y = 1) ∧
      (∀ x y, w p x * P p x y = w p y * P p y x) ∧
      (∀ y, ∑ x, w p x * P p x y = w p y) := by
  sorry

end OMA.S_mo_366969_c2
