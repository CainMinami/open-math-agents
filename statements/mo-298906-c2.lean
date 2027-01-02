-- corrects: mo-298906
import Mathlib

namespace OMA.S_mo_298906_c2

open NumberField
open scoped nonZeroDivisors

/-- 只计入每个等价类最后出现的元素。 -/
def countDistinct {α : Type} (same : α → α → Bool) : List α → ℕ
  | [] => 0
  | a :: xs => countDistinct same xs + (if xs.any (same a) then 0 else 1)

abbrev Candidate (K : Type) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰

noncomputable def normLimit (K : Type) [Field K] [NumberField K] : ℕ :=
  let n := Module.finrank ℚ K
  ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
    ((n.factorial : ℝ) / (n : ℝ) ^ n * Real.sqrt |(discr K : ℝ)|)⌋₊

def boundedList {K : Type} [Field K] [NumberField K] (xs : List (Candidate K)) : Prop :=
  ∀ I : Candidate K, I ∈ xs ↔
    Ideal.absNorm (I : Ideal (𝓞 K)) ≤ normLimit K

/-- Minkowski 枚举法。输入为有界理想列表和判定两个理想是否相差主分式理想的程序。
列表可以乱序并含有重复项。 -/
theorem main : ∀ (K : Type) [Field K] [NumberField K],
    (∃ xs : List (Candidate K), boundedList xs) ∧
    ∀ (xs : List (Candidate K)), boundedList xs →
    ∀ (same : Candidate K → Candidate K → Bool),
      (∀ I J, same I J = true ↔
        ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
          Ideal.span {x} * (I : Ideal (𝓞 K)) = Ideal.span {y} * (J : Ideal (𝓞 K))) →
      countDistinct same xs = classNumber K := by sorry

end OMA.S_mo_298906_c2
