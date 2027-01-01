-- corrects: mo-293360
import Mathlib

/-!
MathOverflow 293360, questions 2 and 3. Even at a feasible regular start,
minimizing the stationarity residual can give a nonconvergent Newton run
while zero initialization converges to a constrained global minimizer.
We use two primal coordinates and one equality constraint.
-/
namespace OMA.S_mo_293360_c2
open Filter Topology
noncomputable section

abbrev State := ℝ × ℝ × ℝ

def dx (f : ℝ × ℝ → ℝ) (x y : ℝ) := deriv (fun t => f (t,y)) x
def dy (f : ℝ × ℝ → ℝ) (x y : ℝ) := deriv (fun t => f (x,t)) y

def kkt (f h : ℝ × ℝ → ℝ) (z : State) : State :=
  let (x,y,m) := z
  (dx f x y + m * dx h x y, dy f x y + m * dy h x y, h (x,y))

def residual (f h : ℝ × ℝ → ℝ) (x y m : ℝ) :=
  let r := kkt f h (x,y,m)
  r.1 ^ 2 + r.2.1 ^ 2

/-- The current residual plus its directional derivative along the proposed step. -/
def lin (r : State → ℝ) (z w : State) :=
  r z + deriv (fun t : ℝ => r (z + t • (w - z))) 0

def step (f h : ℝ × ℝ → ℝ) (z w : State) : Prop :=
  lin (fun p => (kkt f h p).1) z w = 0 ∧
  lin (fun p => (kkt f h p).2.1) z w = 0 ∧
  lin (fun p => (kkt f h p).2.2) z w = 0

def run (f h : ℝ × ℝ → ℝ) (u : ℕ → State) : Prop :=
  ∀ n w, step f h (u n) w ↔ w = u (n+1)

theorem main :
    ∃ (f h : ℝ × ℝ → ℝ) (x y m : ℝ) (u v : ℕ → State) (s : State),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧
      (∀ a b, dy h a b ≠ 0) ∧ h (x,y) = 0 ∧
      (∀ t, t ≠ m → residual f h x y m < residual f h x y t) ∧
      u 0 = (x,y,m) ∧ run f h u ∧ (¬ ∃ p, Tendsto u atTop (𝓝 p)) ∧
      v 0 = (x,y,0) ∧ run f h v ∧ Tendsto v atTop (𝓝 s) ∧
      kkt f h s = 0 ∧
      (∀ a b, h (a,b) = 0 → f (s.1,s.2.1) ≤ f (a,b)) := by
  sorry

end
end OMA.S_mo_293360_c2
