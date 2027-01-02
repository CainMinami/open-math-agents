-- corrects: mo-236203
import Mathlib

/-!
MathOverflow 236203. 按提问者在评论中提出的几乎处处收敛理解，
取未缩放的逐点极限。原题只指定行内联合分布，因此对任意耦合提问。
第 n 行长度为 n+2，略去长度 1 不影响极限。Row 依次存放前两个值和
其余 n 个值，字母用从 0 开始的编号。整行均匀等价于行内独立均匀。
-/
namespace OMA.S_mo_236203_c2
open MeasureTheory Filter Topology
open scoped ContDiff

abbrev Row (n : ℕ) := Fin (n+2) × Fin (n+2) × (Fin n → Fin (n+2))

def word {n : ℕ} (r : Row n) : ℕ → ℕ
  | 1 => r.1.val
  | 2 => r.2.1.val
  | k+3 => if h : k < n then (r.2.2 ⟨k,h⟩).val else 0
  | 0 => 0

def Pos (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun j => f j = f k).card

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ∀ n, Ω → Row n), (∀ n, Measurable (X n)) →
      (∀ n, ProbabilityTheory.HasLaw (X n) (PMF.uniformOfFintype (Row n)).toMeasure P) →
      ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Set.Ici 0) ∧
        ∀ᵐ w ∂P, ∀ k : ℕ, 1 ≤ k →
          Tendsto (fun n => (Pos (Pos (word (X n w))) k : ℝ)) atTop (𝓝 (g k)) := by
  sorry

end OMA.S_mo_236203_c2
