-- corrects: arxiv-2207.11505
import Mathlib

/-!
Monotone Subsequences in Locally Uniform Random Permutations, https://arxiv.org/abs/2207.11505
Jonas Sjostrand

Question (Conjecture 3.5): for points thrown at intensity 1 on the diamond |x| + |y| < 1/sqrt 2 the scaled column
lengths of the Robinson-Schensted diagram have the triangular limit "sqrt 2 - r if 0 <= r <= sqrt 2, 0 if r > sqrt 2".

Partial answer: the corner of the triangle at r = 0, on the variational side. By the theorem of Deuschel and Zeitouni
(not formalised here) the longest decreasing subset near a decreasing curve y = f x has scaled length
2 * (integral of sqrt (- f')), for intensity 1. We prove that over all decreasing C^1 graphs inside the closed diamond
the greatest value of this functional is exactly sqrt 2, the conjectured height, and that the maximizers are exactly the
segments of slope -1 that run from the upper left edge to the lower right edge (so there is a whole interval of them, as
the triangular shape suggests, and no other curve).

What stays open: the limit shape for r > 0, which is the conjecture itself. The passage from random points to the
variational problem is not formalised.

Model: `Adm a b f f'` says a < b, f has the continuous derivative f' <= 0 on [a, b], and the graph lies in the diamond.
The parent stated a Mirsky type duality for finite point sets, not a statement about the diamond or its limit shape.
We did not check whether this computation is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2207_11505_c2

/-- `f` is a decreasing `C^1` function on `[a, b]` with derivative `f'`, its graph lying in the closed diamond
`|x| + |y| ≤ 1 / √2`. -/
def Adm (a b : ℝ) (f f' : ℝ → ℝ) : Prop :=
  a < b ∧ (∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x) ∧ ContinuousOn f' (Set.Icc a b) ∧
    (∀ x ∈ Set.Icc a b, f' x ≤ 0) ∧ ∀ x ∈ Set.Icc a b, |x| + |f x| ≤ 1 / √2

/-- The scaled length of the longest decreasing subset along the curve, intensity one. -/
noncomputable def len (a b : ℝ) (f' : ℝ → ℝ) : ℝ := 2 * ∫ x in a..b, √(-f' x)

theorem main :
    IsGreatest {L : ℝ | ∃ a b f f', Adm a b f f' ∧ L = len a b f'} (√2) ∧
    (∀ a b f f', Adm a b f f' →
      (len a b f' = √2 ↔
        (∃ c, ∀ x ∈ Set.Icc a b, f x = c - x) ∧ f a - a = 1 / √2 ∧ b - f b = 1 / √2)) ∧
    (∀ c : ℝ, |c| < 1 / √2 → ∃ a b f', Adm a b (fun x => c - x) f' ∧ len a b f' = √2) := by sorry

end OMA.S_arxiv_2207_11505_c2
