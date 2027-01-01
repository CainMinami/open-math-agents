-- corrects: mo-314397
import Mathlib

/-!
MathOverflow 314397  https://mathoverflow.net/questions/314397

充分条件为有限个对角整数平移将 E 无重叠地铺满一个柱体。
柱底 W 可以取有限整阿代尔的 m 次幂，Haar 测度按此归一化。
更一般地只需 W 可测、质量为一且包含所有整数向量的有限分量。
例如可在第一坐标的 2-adic 整数上按奇偶分层，取偶层，用 0 和第一基向量平移。
此时每个实单位格对应的整管都同时遇到 E 和其补集。
-/

open Filter MeasureTheory Set
open scoped Asymptotics Function
namespace OMA.S_mo_314397_c2
noncomputable section

abbrev FiniteAdeles := IsDedekindDomain.FiniteAdeleRing ℤ ℚ
instance : MeasurableSpace FiniteAdeles := borel FiniteAdeles
instance : BorelSpace FiniteAdeles := ⟨rfl⟩
abbrev Base (m : ℕ) := Fin m → FiniteAdeles
abbrev Point (m : ℕ) := (Fin m → ℝ) × Base m
abbrev Lattice (m : ℕ) := Fin m → ℤ

def diag {m : ℕ} : Lattice m →+ Point m where
  toFun z := (fun i ↦ (z i : ℝ), fun i ↦ algebraMap ℤ FiniteAdeles (z i))
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp

def window {m : ℕ} (E : Set (Point m)) (B : ℝ) : Set (Point m) :=
  {x ∈ E | ∀ i, |x.1 i| ≤ B}

theorem main :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (ν : Measure (Base m)) [SFinite ν] [ν.IsAddHaarMeasure],
    ∀ (W : Set (Base m)), MeasurableSet W → ν W = 1 →
    (∀ z : Lattice m, (diag z).2 ∈ W) →
    ∀ (E : Set (Point m)), MeasurableSet E →
    ∀ (n : ℕ), 0 < n → ∀ t : Fin n → Lattice m,
    (⋃ j, (fun x ↦ x + diag (t j)) ⁻¹' E) = univ ×ˢ W →
    Pairwise (Disjoint on fun j ↦ (fun x ↦ x + diag (t j)) ⁻¹' E) →
    (fun B ↦ ((diag ⁻¹' window E B).ncard : ℝ) -
      (volume.prod ν).real (window E B)) =o[atTop]
      (fun B ↦ (volume.prod ν).real (window E B)) := by sorry

end
end OMA.S_mo_314397_c2
