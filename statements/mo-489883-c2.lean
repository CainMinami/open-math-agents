-- corrects: mo-489883
import Mathlib

/-!
原题 https://mathoverflow.net/questions/489883 征求无限积与余积的自同态环形式体系。
这里给出一种具体回答。参见 Positselski 与 Šťovíček，arXiv:1909.12203 中
关于 Add(M) 的讨论。取加性单子 X ↦ Hom(M, M^(X)) 在固定无限元数 ι
上的替换运算，以及对偶运算。下面用保持这些运算的加性自映射重构整个环，
并给出无限情形的单侧逆现象。只用所涉的积或余积，故也适用于有小积和
小余积的三角范畴，无须对 M 作紧性假设。
-/

namespace OMA.S_mo_489883_c2

open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {C : Type 1} [Category.{0} C] [Preadditive C]
    {ι : Type} [Infinite ι] (M : C),
    (∀ [HasCoproduct (fun _ : ι => M)],
      let S := ∐ (fun _ : ι => M)
      let sub := fun (t : M ⟶ S) (x : ι → (M ⟶ S)) =>
        t ≫ Sigma.desc (f := fun _ : ι => M) x
      (∃ ρ : End S →+* AddMonoid.End (M ⟶ S),
        Function.Injective ρ ∧ (∀ a t, ρ a t = t ≫ a) ∧
        ∀ F, F ∈ Set.range ρ ↔ ∀ t x, F (sub t x) = sub t (fun i => F (x i))) ∧
      (𝟙 M ≠ 0 → ∃ a b : End S, a * b = 1 ∧ b * a ≠ 1)) ∧
    (∀ [HasProduct (fun _ : ι => M)],
      let P := ∏ᶜ (fun _ : ι => M)
      let sub := fun (t : P ⟶ M) (x : ι → (P ⟶ M)) =>
        Pi.lift (f := fun _ : ι => M) x ≫ t
      (∃ ρ : (End P)ᵐᵒᵖ →+* AddMonoid.End (P ⟶ M),
        Function.Injective ρ ∧ (∀ a t, ρ a t = a.unop ≫ t) ∧
        ∀ F, F ∈ Set.range ρ ↔ ∀ t x, F (sub t x) = sub t (fun i => F (x i))) ∧
      (𝟙 M ≠ 0 → ∃ a b : End P, a * b = 1 ∧ b * a ≠ 1)) := by sorry

end OMA.S_mo_489883_c2
