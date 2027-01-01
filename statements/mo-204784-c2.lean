-- corrects: mo-204784
import Mathlib

/-!
MathOverflow 204784（https://mathoverflow.net/questions/204784）。
“一般”取复 Zariski 意义，即在某个非空主开集上成立。
用仿射坐标表述，张成整个环境空间的不可约闭锥对应非退化射影簇。
距离平方取标准 Hermitian 度量。结论要求任一最近点都避开真子簇 Z。
-/

namespace OMA.S_mo_204784_c2

abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

def Variety {n : ℕ} (X : Set (Point n)) : Prop :=
  X.Nonempty ∧
  (∀ q, q ∉ X → ∃ f : Poly n, (∀ p ∈ X, MvPolynomial.eval p f = 0) ∧
    MvPolynomial.eval q f ≠ 0) ∧
  (∀ f g : Poly n, (∀ p ∈ X, MvPolynomial.eval p (f * g) = 0) →
    (∀ p ∈ X, MvPolynomial.eval p f = 0) ∨ (∀ p ∈ X, MvPolynomial.eval p g = 0))

def distSq {n : ℕ} (q p : Point n) : ℝ :=
  ∑ i, Complex.normSq (q i - p i)

theorem main : ∀ (n : ℕ), 0 < n → ∀ X Z : Set (Point n),
    Variety X → (∀ (c : ℂ) (p : Point n), p ∈ X → c • p ∈ X) →
    Submodule.span ℂ X = ⊤ → Variety Z → Z ⊂ X →
    ∃ f : Poly n, f ≠ 0 ∧ ∀ q : Point n, q ∉ X → MvPolynomial.eval q f ≠ 0 →
      ∀ p ∈ X, (∀ r ∈ X, distSq q p ≤ distSq q r) → p ∉ Z := by sorry

end OMA.S_mo_204784_c2
