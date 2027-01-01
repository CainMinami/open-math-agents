-- corrects: mo-187652
import Mathlib

/-!
MathOverflow 187652. 用每个乘子的总次数上限描述所有可行的次数向量，
并给出最小公共上限的精确下界判据。闭凸包只依赖输入多项式和指定的次数，
其坐标取自次数受限的多项式组空间的任一固定基。
-/

namespace OMA.S_mo_187652_c2
open MvPolynomial
noncomputable section

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

def sphere (n : ℕ) : Set (Point n) :=
  Metric.sphere (WithLp.toLp 2 (fun _ : Fin n => (1 / 2 : ℝ))) (Real.sqrt (n / 4 : ℝ))

variable {n m : ℕ}

def value (f g : Fin m → Poly n) (x : Point n) : ℝ :=
  eval (fun j => x j) (∑ i, f i * g i)

def feasible (f : Fin m → Poly n) (d : Fin m → ℕ) : Prop :=
  ∃ g : Fin m → Poly n, (∀ i, (g i).totalDegree ≤ d i) ∧
    ∀ x ∈ sphere n, value f g x ≠ 0

abbrev Space (n : ℕ) (d : Fin m → ℕ) :=
  (i : Fin m) → restrictTotalDegree (Fin n) ℝ (d i)

abbrev Idx (n : ℕ) (d : Fin m → ℕ) := Fin (Module.finrank ℝ (Space n d))

def feature (f : Fin m → Poly n) (d : Fin m → ℕ) (x : Point n) : Idx n d → ℝ :=
  fun j => value f (fun i => (Module.finBasis ℝ (Space n d) j i).val) x

def obstruction (f : Fin m → Poly n) (d : Fin m → ℕ) : Prop :=
  0 ∈ closure (convexHull ℝ (feature f d '' sphere n))

theorem main :
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ f : Fin m → Poly n,
      (∀ i, ∃ x ∈ sphere n, eval (fun j => x j) (f i) = 0) →
      (∀ d, feasible f d ↔ ¬ obstruction f d) ∧
      ((∀ x ∈ sphere n, ∃ i, eval (fun j => x j) (f i) ≠ 0) →
        feasible f (fun i => (f i).totalDegree) ∧
        ∃ D : ℕ, IsLeast {k : ℕ | feasible f (fun _ => k)} D ∧
          D ≤ Finset.univ.sup (fun i => (f i).totalDegree) ∧
          ∀ k : ℕ, k < D ↔ obstruction f (fun _ => k)) ∧
      ((∃ x ∈ sphere n, ∀ i, eval (fun j => x j) (f i) = 0) →
        ∀ d, ¬ feasible f d) := by sorry

end
end OMA.S_mo_187652_c2
