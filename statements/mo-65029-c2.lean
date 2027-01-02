-- corrects: mo-65029
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Exceptional Set in Egoroff's Theorem, https://mathoverflow.net/questions/65029
Credit: @pankajarm

The earlier statement gives Egoroff's theorem. The question asks when exceptional
sets are nested closed intervals with isolated intersection. For the smooth profiles
1/(1+nx) on [0,1] and zero limit representative, we compute the exact tail unions.
With ε=1/(m+1) the threshold 1 has tail {0}, and threshold 1/(k+2) gives an interval
of length ε/2^(k+3). The unions shrink to {0}, and uniform convergence off any E is
equivalent to E containing one such union. No classification of general sequences is given.
-/

namespace OMA.S_mo_65029_c2

noncomputable section

def profile (n : ℕ) (x : ℝ) := 1 / (1 + (n : ℝ) * x)

def start (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (k+1) * (2^k * (8 * (m+1)))

def level (m k : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ ∃ i ≥ start m k, 1 / ((k : ℝ)+1) ≤ profile i x

def exceptional (m : ℕ) (x : ℝ) : Prop := ∃ k, level m k x

def uniformOff (E : ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ¬ E x → |profile i x| < ε

theorem main :
    (∀ (m : ℕ) (x : ℝ), level m 0 x ↔ x = 0) ∧
    (∀ (m k : ℕ) (x : ℝ), level m (k+1) x ↔
      0 ≤ x ∧ x ≤ 1 / (2^k * (8 * ((m : ℝ)+1)))) ∧
    (∀ (m : ℕ) (x : ℝ), exceptional m x ↔ 0 ≤ x ∧ x ≤ 1 / (8 * ((m : ℝ)+1))) ∧
    (∀ x, (∀ m, exceptional m x) ↔ x = 0) ∧
    ∀ E : ℝ → Prop, uniformOff E ↔ ∃ m, ∀ x, exceptional m x → E x := by sorry

end
end OMA.S_mo_65029_c2
