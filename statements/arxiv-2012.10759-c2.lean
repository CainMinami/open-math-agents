-- corrects: arxiv-2012.10759
import Mathlib

/-!
# The regular n-gon: the starting relative equilibrium of the continuation

Source: https://arxiv.org/abs/2012.10759
Credit: @pankajarm; paper by Renato Calleja, Carlos García-Azpeitia, Jean-Philippe Lessard,
J. D. Mireles James (the conjecture extends one of Marchal).

Background result: the continuation conjectured in the paper starts at the planar regular
`n`-gon. Place unit masses at the points `(cos (2πj/n), sin (2πj/n))`, `0 ≤ j < n`, of the unit
circle (Newtonian constant `1`). For every `n ≥ 2` the gravitational pull on body `0`,
`∑_{j=1}^{n-1} (p_j - p_0) / |p_j - p_0|^3`, equals `(-ω², 0)` with
`ω² = (1/4) ∑_{j=1}^{n-1} 1 / sin (πj/n) > 0`: it points at the centre with the centripetal
size of a uniform rotation of angular speed `ω`, so the rotating `n`-gon is a relative
equilibrium (the other bodies follow by rotational symmetry, which is not formalized here).
The continuation to the figure eight is not covered.
-/

namespace OMA.S_arxiv_2012_10759_c2

/-- The angle `π j / n`; body `j` sits at angle `2 * halfAngle n j`. -/
noncomputable def halfAngle (n j : ℕ) : ℝ := Real.pi * j / n

/-- The vector `p_j - p_0` from body `0` at `(1, 0)` to body `j`, coordinates `0` and `1`. -/
noncomputable def rel (n j : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.cos (2 * halfAngle n j) - 1 else Real.sin (2 * halfAngle n j)

/-- The distance `|p_j - p_0|`. -/
noncomputable def dist0 (n j : ℕ) : ℝ := Real.sqrt (rel n j 0 ^ 2 + rel n j 1 ^ 2)

/-- The Newtonian pull on body `0`: `∑_{j=1}^{n-1} (p_j - p_0) / |p_j - p_0|^3`. -/
noncomputable def pull (n : ℕ) (i : Fin 2) : ℝ :=
  ∑ j ∈ Finset.Ico 1 n, rel n j i / dist0 n j ^ 3

/-- The squared angular speed `(1/4) ∑_{j=1}^{n-1} 1 / sin (π j / n)`. -/
noncomputable def omegaSq (n : ℕ) : ℝ :=
  (1 / 4) * ∑ j ∈ Finset.Ico 1 n, 1 / Real.sin (halfAngle n j)

theorem main : ∀ n : ℕ, 2 ≤ n →
    0 < omegaSq n ∧ pull n 0 = -omegaSq n ∧ pull n 1 = 0 := by
  sorry

end OMA.S_arxiv_2012_10759_c2
