-- corrects: mo-249566
import Mathlib

/-!
MathOverflow 249566. 对给定的正解分支，给出每个分量的充要条件。
固定维数后，判据是关于 A 的全称多项式不等式，可用实闭域量词消去。
只需检查下解与上解，无需计算隐函数。正解假设排除了零列。
-/
namespace OMA.S_mo_249566_c2
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
def P (n : ℕ) : Set (V n) := {x | ∀ i, 0 < x i}
noncomputable def rhs (A : Fin n → Fin n → ℝ) (x u : V n) (k : Fin n) :=
  x k ^ 2 * ∑ i, A i k * u i

def Test (A : Fin n → Fin n → ℝ) (j : Fin n) : Prop :=
  ∀ x ∈ P n, ∀ y ∈ P n, ∀ u ∈ P n, ∀ v ∈ P n, ∀ w ∈ P n,
    (∀ k, u k ^ 2 ≤ rhs A x u k) →
    (∀ k, v k ^ 2 ≤ rhs A y v k) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (∀ k, rhs A (a • x + b • y) w k ≤ w k ^ 2) →
    ∀ r s : ℝ, 0 < r → 0 < s → r ^ 2 ≤ u j → s ^ 2 ≤ v j → (a * r + b * s) ^ 2 ≤ w j

theorem main : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (hA : ∀ i k, 0 ≤ A i k)
    (f : V n → V n) (hp : ∀ x ∈ P n, f x ∈ P n)
    (he : ∀ x ∈ P n, ∀ k, f x k ^ 2 = rhs A x (f x) k) (j : Fin n),
    (ConcaveOn ℝ (P n) (fun x => Real.log (f x j)) ↔ Test A j) ∧
    (QuasiconcaveOn ℝ (P n) (fun x => f x j) ↔ Test A j) := by sorry
end OMA.S_mo_249566_c2
