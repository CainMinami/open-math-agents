-- corrects: mo-304872
import Mathlib

/-!
https://mathoverflow.net/questions/304872

在 λ = κ 时，给出关于小集合个数上界 μ 的最佳统一保证。
取 μ = κ 即原问题，无额外限制。横截的值由成员条件自动落在并集中。
-/
namespace OMA.S_mo_304872_c2
open Cardinal

def Transversal {I X : Type} (A : I → Set X) : Prop :=
  ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ A i

theorem main : ∀ (κ μ : Cardinal.{0}), κ.IsSingular → μ ≤ κ →
    ((∀ (I X : Type) (A : I → Set X), #I = κ →
      (∀ i, #(A i) ≤ κ) →
      (∀ J : Set I, #J < κ → Transversal (fun j : J => A j.val)) →
      #({i | #(A i) < κ} : Set I) ≤ μ → Transversal A) ↔ μ < κ) := by
  sorry

end OMA.S_mo_304872_c2
