-- corrects: mo-344759
import Mathlib

/-!
Johannes Treutlein, https://mathoverflow.net/questions/344759

在并集上放置带符号的质量。从空配置出发，可在锚点任意增减质量，
也可以在同一集合的一条线段上把质量按重心比例拆到两端，或反向合并。
每一步均可逆。判据要求同一组有限仿射独立锚点能生成每一个单位质量。
每个点只需有限步，允许中间出现负质量。
-/
namespace OMA.S_mo_344759_c2
noncomputable section

abbrev P (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def unitMass (x : P n) : P n →₀ ℝ := Finsupp.single x 1

inductive Reach (A : Set (Set (P n))) (B : Set (P n)) : (P n →₀ ℝ) → Prop
  | start : Reach A B 0
  | pin {w} (h : Reach A B w) {x} (hx : x ∈ B) (c : ℝ) :
      Reach A B (w + c • unitMass x)
  | split {w} (h : Reach A B w) {S} (hs : S ∈ A) {x y} (hx : x ∈ S) (hy : y ∈ S)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (c : ℝ) :
      Reach A B (w + c • (a • unitMass x + b • unitMass y - unitMass (a • x + b • y)))

theorem main : ∀ {n : ℕ} (A : Set (Set (P n))) (_ : ∀ S ∈ A, Convex ℝ S),
    (∀ f : A → P n →ᵃ[ℝ] ℝ,
      (∀ i j : A, ∀ x, x ∈ i.val → x ∈ j.val → f i x = f j x) →
      ∃ g : P n →ᵃ[ℝ] ℝ, ∀ i : A, ∀ x ∈ i.val, g x = f i x) ↔
    ∃ B : Set (P n), B.Finite ∧ B ⊆ ⋃₀ A ∧
      LinearIndependent ℝ (fun x : B => ((1 : ℝ), x.val)) ∧
      ∀ x ∈ ⋃₀ A, Reach A B (unitMass x) := by sorry

end
end OMA.S_mo_344759_c2
