-- corrects: mo-378802
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Binomial transform of Dirchlet series (2), https://mathoverflow.net/questions/378802
Credit: @pankajarm
The earlier statement proves the finite transform. The question asks what obstructs the
interchange in (A). In the Gregory example even the k = 0 column of the expanded f(s)
has unbounded absolute sums after removing the fixed factor |(1+δ)^s|.
Here w n x = (n+2)|binom(x,n+2)| on [0,1]. We use the usual integral definition of
absolute Gregory coefficients via paired left Riemann sums on the two half intervals.
This rules out joint absolute convergence. It leaves grouped sums, the Perron integral
and the proposed smoothing open.
-/

namespace OMA.S_mo_378802_c2

noncomputable section

def w : ℕ → ℝ → ℝ
  | 0, x => x * (1 - x)
  | n+1, x => w n x * (n + 2 - x) / (n + 2 : ℝ)

def total (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => total a n + a n

def mesh (n N : ℕ) : ℝ :=
  total (fun i => let x := (i : ℝ) / (2 * (N : ℝ))
                  w n x + w n (x + 1/2)) N / (2 * (N : ℝ))

def column (G : ℕ → ℝ) (n : ℕ) := ((n : ℝ) + 2) * G (n + 2)

def GregoryAbs (G : ℕ → ℝ) : Prop :=
  ∀ n (ε : ℝ), 0 < ε → ∃ M : ℕ, ∀ N ≥ M, |mesh n N - column G n| < ε

theorem main : ∀ G : ℕ → ℝ, GregoryAbs G →
    (∀ n : ℕ, 1 ≤ 8 * ((n : ℝ) + 1) * column G n) ∧
    ∀ k : ℕ, ∃ N : ℕ, (k : ℝ) ≤ 16 * total (column G) N := by sorry

end
end OMA.S_mo_378802_c2
