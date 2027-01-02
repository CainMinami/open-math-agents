import OMAReductions.R_OeisA7918_conjecture2_R1_H1_R1
import Mathlib

/-!
Use one grid of step sixteen for the entire band of gap thresholds.
A prime-free block forces a factorial divisibility: the large factors
are distinct and the remaining factors fit into a second, smaller factorial.
-/
namespace OMA.R_OeisA7918_conjecture2_R1_H1_R1_H1_R1

/-- The logarithmic hypothesis cuts the search off below 27 times 10^18. -/
def H1 : Prop :=
  ∀ p : ℕ, 27*10^18 ≤ p → (2000:ℝ) < Real.log p ^ 2

/-- Package a block of composite integers as one divisibility. -/
def H2 : Prop :=
  ∀ b : ℕ, 4*10^18 ≤ b → b ≤ 27*10^18+16 →
    (∀ i ∈ Finset.range 1818, ¬ (b+(i+1)).Prime) →
    (b+1818).factorial ∣ b.factorial ^ 2

/-- Finite arithmetic test on the grid, independent of the gap parameter. -/
def H3 : Prop :=
  ∀ t : ℕ, 4*10^18 ≤ 16*t → 16*t ≤ 27*10^18+16 →
    ¬ (16*t+1818).factorial ∣ (16*t).factorial ^ 2

theorem main : H1 → H2 → H3 → OMA.R_OeisA7918_conjecture2_R1_H1_R1.H1 := by
  intro h1 h2 h3 d hd htop p hp _ hlog hg
  have hmax : p < 27*10^18 := by
    by_contra! h
    have hd' : (d : ℝ) ≤ 2000 := by exact_mod_cast htop
    exact (h1 p h).not_ge (hlog.trans hd')
  let t := p/16+1
  have ht : p < 16*t ∧ 16*t ≤ p+16 := by dsimp [t]; omega
  apply h3 t (by omega) (by omega)
  apply h2 _ (by omega) (by omega)
  intro i hi
  have := Finset.mem_range.mp hi
  exact hg.2 _ (by omega) (by omega)

end OMA.R_OeisA7918_conjecture2_R1_H1_R1_H1_R1
