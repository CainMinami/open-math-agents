-- corrects: mo-457091
import Mathlib

/-!
MathOverflow 457091, by Dan. Before term n, the residual is the preceding
partial sum multiplied by (-1)^n. Thus the least positive numerator that
crosses or reaches zero is max 1 (ceil (n * residual)). The new residual
is the chosen fraction minus the old residual. The first numerator is 1.
The block boundaries below extend indefinitely, starting at 51.
-/
namespace OMA.S_mo_457091_c2

def greedy (n : ℕ) (r : ℚ) : ℕ := max 1 ⌈(n : ℚ) * r⌉₊

def residual : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | n + 2 => (greedy (n+1) (residual (n+1)) : ℚ) / (n+1 : ℕ) - residual (n+1)

def u (n : ℕ) : ℕ := greedy n (residual n)

inductive Block where
  | A | B1 | B2

def word : Block → List ℕ
  | .A => [2,1,1,2,2,2,1,1,2,1]
  | .B1 => [1,2,1,1,2,2,2,1,1,2,1]
  | .B2 => [1,2,1,1,2,2,2,1,1,2,2]

theorem main : ∃ (start : ℕ → ℕ) (b : ℕ → Block), start 0 = 51 ∧
    ∀ i, start (i+1) = start i + (word (b i)).length ∧
      (List.range' (start i) (word (b i)).length).map u = word (b i) ∧
      (b (i+1) = .A ↔ b i = .B2) := by sorry

end OMA.S_mo_457091_c2
