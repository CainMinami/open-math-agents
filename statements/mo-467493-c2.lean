-- corrects: mo-467493
import Mathlib

/-!
MathOverflow 467493, https://mathoverflow.net/questions/467493
对每个 k，仅在 k 个接受点上积分。每段连续拒绝的长度 j 贡献
已覆盖面积的 j 次幂。另给出临界尺度下接受点数的指数下尾界。
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA.S_mo_467493_c2

abbrev Point := ℝ × ℝ

noncomputable def square : Measure Point :=
  volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

def separated (r : ℝ) (x y : Point) : Prop :=
  r ^ 2 ≤ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def Good (r : ℝ) : List Point → Point → Prop
  | [], _ => True
  | y :: s, x => (x ≠ y ∧ separated r x y) ∧ Good r s x

def Samples : ℕ → Type
  | 0 => PUnit
  | n + 1 => Point × Samples n

instance sampleMeasurable : (n : ℕ) → MeasurableSpace (Samples n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace Point (Samples n) inferInstance (sampleMeasurable n)

noncomputable def law (ν : Measure Point) : (n : ℕ) → Measure (Samples n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => ν.prod (law ν n)

noncomputable def count (r : ℝ) : (n : ℕ) → List Point → Samples n → ℕ
  | 0, _, _ => 0
  | n + 1, s, x => by
      classical
      exact if Good r s x.1 then count r n (x.1 :: s) x.2 + 1 else count r n s x.2

noncomputable def covered (r : ℝ) (s : List Point) : ℝ≥0∞ :=
  square {x | ¬ Good r s x}

noncomputable def mass (r : ℝ) : ℕ → ℕ → List Point → ℝ≥0∞
  | 0, n, s => covered r s ^ n
  | k + 1, n, s =>
    ∑ j ∈ Finset.range n, covered r s ^ j *
      ∫⁻ x in {x | Good r s x}, mass r k (n - (j + 1)) (x :: s) ∂square

noncomputable def cutoff (c : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / (16 * (1 + c ^ 2))⌋₊

noncomputable def lowerTail (c : ℝ) (n : ℕ) : ℝ≥0∞ :=
  law square n {x | count (c / Real.sqrt n) n [] x ≤ cutoff c n}

theorem main :
    IsProbabilityMeasure square ∧
    (∀ (r : ℝ), 0 ≤ r → ∀ n k : ℕ,
      law square n {x | count r n [] x = k} = mass r k n []) ∧
    ∀ (c : ℝ), 0 ≤ c →
      (∀ n : ℕ, lowerTail c n ≤ (9 / 10 : ℝ≥0∞) ^ n) ∧
      Tendsto (lowerTail c) atTop (𝓝 0) := by sorry

end OMA.S_mo_467493_c2
