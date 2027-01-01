-- corrects: mo-220054
import Mathlib

namespace OMA.S_mo_220054_c2

/-!
R S, https://mathoverflow.net/questions/220054 (CC BY-SA 3.0).

Write a nonempty tuple as a distinguished character a followed by k others c.
The standard moment-cumulant recursion groups partitions by the block
containing a. The answer below only needs the inclusion table of subsets
of the remaining positions whose XOR cancels a. Replace its full-set column
by ones and take the determinant. Repeated characters keep separate positions.
-/
open Finset
noncomputable section
abbrev V (n : ℕ) := Fin n → ZMod 2
variable {n k : ℕ}

def walsh (a x : V n) : ℚ := if ∑ i, a i * x i = 0 then 1 else -1

def moment (a : V n) (c : Fin k → V n) (s : Finset (Fin k)) : ℚ :=
  (∑ x : V n, walsh a x * ∏ i ∈ s, walsh (c i) x) / Fintype.card (V n)

def cumulant (a : V n) (c : Fin k → V n) (s : Finset (Fin k)) : ℚ :=
  moment a c s - ∑ t ∈ s.ssubsets, (if _h : t ⊂ s then
    cumulant a c t * moment 0 c (s \ t) else 0)
termination_by s.card
decreasing_by exact card_lt_card _h

def fiber (a : V n) (c : Fin k → V n) :=
  (univ : Finset (Finset (Fin k))).filter fun s => a + ∑ i ∈ s, c i = 0

def table (a : V n) (c : Fin k → V n) : Matrix ↥(fiber a c) ↥(fiber a c) ℚ :=
  Matrix.of fun s t => if t.val = univ ∨ t.val ⊆ s.val then 1 else 0

theorem main : ∀ {n k : ℕ} (a : V n) (c : Fin k → V n),
    cumulant a c univ = if a + ∑ i, c i = 0 then (table a c).det else 0 := by
  sorry

end
end OMA.S_mo_220054_c2
