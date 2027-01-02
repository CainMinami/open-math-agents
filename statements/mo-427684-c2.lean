-- corrects: mo-427684
import Mathlib

namespace OMA.S_mo_427684_c2

/-!
MathOverflow 427684 问如何用概率和赔率显式求出 Kelly 方程的解。
依照 David E. Speyer 在回答 440465 中讨论的根式意义，对每个 n ≥ 6
给出反例。即使允许复数中间值和任意次开根，也无法从输入得到最优比例。
反例的赔率依次为 -1, 1, 1/3, 1/5, …，概率均为正实数且总和为 1。
-/

def solvent {n : ℕ} (b : Fin n → ℝ) (f : ℝ) : Prop :=
  ∀ i, 0 < 1 + b i * f

noncomputable def growth {n : ℕ} (p b : Fin n → ℝ) (f : ℝ) : ℝ :=
  ∑ i, p i * Real.log (1 + b i * f)

noncomputable def score {n : ℕ} (p b : Fin n → ℝ) (f : ℝ) : ℝ :=
  ∑ i, p i * b i / (1 + b i * f)

/-- 由所有输入在复数中生成的域，包含有理常数。 -/
noncomputable def inputs {n : ℕ} (p b : Fin n → ℝ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (Set.range (fun i => (p i : ℂ)) ∪ Set.range (fun i => (b i : ℂ)))

theorem main : ∀ n : ℕ, 6 ≤ n →
    ∃ p b : Fin n → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, b i = 1 / (2 * (i.val : ℝ) - 1)) ∧ Function.Injective b ∧
      ∃ f ∈ Set.Ioo (0 : ℝ) 1, solvent b f ∧ score p b f = 0 ∧
        (∀ g : ℝ, solvent b g → g ≠ f → score p b g ≠ 0 ∧ growth p b g < growth p b f) ∧
        (f : ℂ) ∉ solvableByRad (inputs p b) ℂ := by sorry

end OMA.S_mo_427684_c2
