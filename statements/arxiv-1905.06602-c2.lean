-- corrects: arxiv-1905.06602
import Mathlib

/-!
Emergence of Exploitation as Symmetry Breaking in Iterated Prisoner's Dilemma,
https://arxiv.org/abs/1905.06602 , Yuma Fujimoto and Kunihiko Kaneko.
Question (abstract): "it is unknown whether such one-way exploitation is stably established when
both players learn about each other symmetrically and try to optimize their payoffs."
Partial answer: for the paper's symmetric learning dynamics (Eqs. 7-10) of reactive strategies
(xC, xD), (yC, yD), (1) at every interior profile the dynamics is at rest iff the two payoff gaps
uC - uD and vC - vD vanish, i.e. iff the two polynomial conditions of Eq. 15 hold; (2) for the
game (T, R, P, S) = (5, 3, 1, 0) the profile xC = 4/5, xD = 2/5, yC = 3/7, yD = 1/14 is an
interior rest point with cooperation rates xe = 1/2 ≠ ye = 1/4 and payoffs ue = 11/8 < ve = 21/8,
so exploitative rest points of the symmetric dynamics exist; the exploited player still gets more
than mutual defection (P = 1). Not covered: linear stability of such rest points (the paper shows
it numerically and by the linearised analysis of Fig. 4A), and basins of attraction.
Modelling: xe, ye are Eq. 3, ue, ve are Eq. 4, and the gaps uC - uD, vC - vD are taken in the
closed form of Eqs. 8 and 10 (not rederived from the series of Eq. 5).
Both parts are in the paper (Eq. 15, Eq. 16); the explicit point is ours.
The parent only computed the stationary vector of the 4x4 Markov matrix.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1905_06602_c2

/-- Denominator `1 - (xC - xD)(yC - yD)` of Eq. 3. -/
def den (xC xD yC yD : ℝ) : ℝ := 1 - (xC - xD) * (yC - yD)

/-- Equilibrium cooperation rate of player 1, Eq. 3. -/
noncomputable def xe (xC xD yC yD : ℝ) : ℝ := (xD + (xC - xD) * yD) / den xC xD yC yD

/-- Equilibrium cooperation rate of player 2, Eq. 3. -/
noncomputable def ye (xC xD yC yD : ℝ) : ℝ := (yD + (yC - yD) * xD) / den xC xD yC yD

/-- Payoff of player 1 in the repeated-game equilibrium, Eq. 4. -/
noncomputable def ue (T R P S xC xD yC yD : ℝ) : ℝ :=
  let x := xe xC xD yC yD; let y := ye xC xD yC yD
  R * (x * y) + S * (x * (1 - y)) + T * ((1 - x) * y) + P * ((1 - x) * (1 - y))

/-- Payoff of player 2 in the repeated-game equilibrium, Eq. 4. -/
noncomputable def ve (T R P S xC xD yC yD : ℝ) : ℝ :=
  let x := xe xC xD yC yD; let y := ye xC xD yC yD
  R * (x * y) + T * (x * (1 - y)) + S * ((1 - x) * y) + P * ((1 - x) * (1 - y))

/-- Payoff gap `uC - uD` of player 1, Eq. 8. -/
noncomputable def gapU (T R P S xC xD yC yD : ℝ) : ℝ :=
  let x := xe xC xD yC yD; let y := ye xC xD yC yD
  ((yC - yD) * (x * (R - S) + (1 - x) * (T - P)) - (y * (T - R) + (1 - y) * (P - S)))
    / den xC xD yC yD

/-- Payoff gap `vC - vD` of player 2, Eq. 10. -/
noncomputable def gapV (T R P S xC xD yC yD : ℝ) : ℝ :=
  let x := xe xC xD yC yD; let y := ye xC xD yC yD
  ((xC - xD) * (y * (R - S) + (1 - y) * (T - P)) - (x * (T - R) + (1 - x) * (P - S)))
    / den xC xD yC yD

/-- The learning vector field (ẋC, ẋD, ẏC, ẏD) of Eqs. 7, 9, 10. -/
noncomputable def flow (T R P S xC xD yC yD : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let x := xe xC xD yC yD; let y := ye xC xD yC yD
  (y * xC * (1 - xC) * gapU T R P S xC xD yC yD,
   (1 - y) * xD * (1 - xD) * gapU T R P S xC xD yC yD,
   x * yC * (1 - yC) * gapV T R P S xC xD yC yD,
   (1 - x) * yD * (1 - yD) * gapV T R P S xC xD yC yD)

theorem main :
    (∀ T R P S xC xD yC yD : ℝ, xC ∈ Set.Ioo (0 : ℝ) 1 → xD ∈ Set.Ioo (0 : ℝ) 1 →
      yC ∈ Set.Ioo (0 : ℝ) 1 → yD ∈ Set.Ioo (0 : ℝ) 1 →
      (flow T R P S xC xD yC yD = (0, 0, 0, 0) ↔
        ((yC - yD) * (xe xC xD yC yD * (R - S) + (1 - xe xC xD yC yD) * (T - P))
            = ye xC xD yC yD * (T - R) + (1 - ye xC xD yC yD) * (P - S) ∧
         (xC - xD) * (ye xC xD yC yD * (R - S) + (1 - ye xC xD yC yD) * (T - P))
            = xe xC xD yC yD * (T - R) + (1 - xe xC xD yC yD) * (P - S)))) ∧
    (flow 5 3 1 0 (4/5) (2/5) (3/7) (1/14) = (0, 0, 0, 0) ∧
      xe (4/5) (2/5) (3/7) (1/14) = 1/2 ∧ ye (4/5) (2/5) (3/7) (1/14) = 1/4 ∧
      ue 5 3 1 0 (4/5) (2/5) (3/7) (1/14) = 11/8 ∧ ve 5 3 1 0 (4/5) (2/5) (3/7) (1/14) = 21/8) := by
  sorry

end OMA.S_arxiv_1905_06602_c2
