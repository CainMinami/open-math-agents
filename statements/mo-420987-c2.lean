-- corrects: mo-420987
import Mathlib

/-!
The mower's challenge, https://mathoverflow.net/questions/420987
Credit: @pankajarm
This is a partial answer: it finds the exact speed threshold for clearing one intersection by round trips. The minimum
speed on the whole two-square network, where other strategies are allowed, is not determined here; the earlier edition
claimed the value 2 + √5 for it, which is false.
Model: d branches meet at an intersection and carry weeds on lengths x₁, ..., x_d from it, with free space beyond. The
mower has speed v > 1 and weeds spread at speed 1. A round trip on branch i goes out to the moving tip, which takes the
time t with v t = x_i + t, and comes back in the same time; then branch i is clean and each other branch has grown by 2t.
Proved: some order of round trips makes the total weed length tend to 0 if and only if v > 2d - 1. For v > 2d - 1 always
taking a longest branch clears the intersection in total time exactly 2(x₁ + ... + x_d)/(v - (2d - 1)); for v ≤ 2d - 1 no
order ever brings the total below its initial value. For d = 3 (the intersections of the two squares) the threshold is
5 and the time formula is Jukka Kohonen's Lemma 1; d = 3, 4 are the bounds v > 5, v > 7 of Alessandro Della Corte.
-/

namespace OMA.S_mo_420987_c2

open Filter Topology

/-- Duration `t` of the outgoing leg to a weed tip at distance `a`: the solution of `v t = a + t`. -/
noncomputable def leg (v a : ℝ) : ℝ := a / (v - 1)

/-- Weed lengths after one round trip on branch `i`. -/
noncomputable def roundTrip {d : ℕ} (v : ℝ) (x : Fin d → ℝ) (i : Fin d) : Fin d → ℝ :=
  fun j => if j = i then 0 else x j + 2 * leg v (x i)

/-- Weed lengths after `n` round trips on the branches `c 0, c 1, ...`. -/
noncomputable def weeds {d : ℕ} (v : ℝ) (x : Fin d → ℝ) (c : ℕ → Fin d) : ℕ → Fin d → ℝ
  | 0 => x
  | n + 1 => roundTrip v (weeds v x c n) (c n)

/-- Duration of the `n`-th round trip. -/
noncomputable def duration {d : ℕ} (v : ℝ) (x : Fin d → ℝ) (c : ℕ → Fin d) (n : ℕ) : ℝ :=
  2 * leg v (weeds v x c n (c n))

/-- The mower always takes a branch with the most weeds. -/
def Greedy {d : ℕ} (v : ℝ) (x : Fin d → ℝ) (c : ℕ → Fin d) : Prop :=
  ∀ n j, weeds v x c n j ≤ weeds v x c n (c n)

theorem main :
    ∀ (d : ℕ) (v : ℝ) (x : Fin d → ℝ), 1 < v → (∀ j, 0 ≤ x j) → 0 < ∑ j, x j →
      (∀ a t : ℝ, v * t = a + t ↔ t = leg v a) ∧
      ((∃ c : ℕ → Fin d, Tendsto (fun n => ∑ j, weeds v x c n j) atTop (𝓝 0)) ↔ 2 * (d : ℝ) - 1 < v) ∧
      (v ≤ 2 * (d : ℝ) - 1 → ∀ (c : ℕ → Fin d) (n : ℕ), ∑ j, x j ≤ ∑ j, weeds v x c n j) ∧
      (2 * (d : ℝ) - 1 < v → (∃ c : ℕ → Fin d, Greedy v x c) ∧ ∀ c : ℕ → Fin d, Greedy v x c →
        Tendsto (fun n => ∑ j, weeds v x c n j) atTop (𝓝 0) ∧
        HasSum (duration v x c) (2 * (∑ j, x j) / (v - (2 * d - 1)))) := by sorry

end OMA.S_mo_420987_c2
