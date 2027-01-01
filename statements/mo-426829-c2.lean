-- corrects: mo-426829
import Mathlib

namespace OMA.S_mo_426829_c2

open FirstOrder FirstOrder.Language

/-!
在每个结构中以满足公式的赋值集解释公式，包含关系就是该结构中的语义蕴涵。
Γ 是原变量集，Δ 是新添的有限变量集（取 Unit 即添加一个变量）。
最后一项说明一般伴随未必来自同一个映射的纤维量化与逆像。
-/

def fStar {A B : Type} (f : A → B) (S : Set A) : Set B :=
  {b | ∀ a, f a = b → a ∈ S}

def models (M : Type) {L : FirstOrder.Language.{0, 0}} [L.Structure M] {Γ : Type}
    (φ : L.Formula Γ) : Set (Γ → M) := {v | φ.Realize v}

def restrictVars {Γ Δ M : Type} (v : Γ ⊕ Δ → M) : Γ → M := v ∘ Sum.inl

theorem main :
    (∀ {A B : Type} (f : A → B),
      GaloisConnection (Set.image f) (Set.preimage f) ∧
      GaloisConnection (Set.preimage f) (fStar f)) ∧
    (∀ (L : FirstOrder.Language.{0, 0}) (M Γ Δ : Type) [L.Structure M] [Finite Δ]
        (φ : L.Formula Γ) (ψ : L.Formula (Γ ⊕ Δ)),
      let p : (Γ ⊕ Δ → M) → (Γ → M) := restrictVars
      let weak : L.Formula (Γ ⊕ Δ) := φ.relabel Sum.inl
      models M weak = Set.preimage p (models M φ) ∧
      models M (ψ.iExs Δ) = Set.image p (models M ψ) ∧
      models M (ψ.iAlls Δ) = fStar p (models M ψ) ∧
      (models M (ψ.iExs Δ) ⊆ models M φ ↔ models M ψ ⊆ models M weak) ∧
      (models M weak ⊆ models M ψ ↔ models M φ ⊆ models M (ψ.iAlls Δ))) ∧
    (∃ l r : Set Unit → Set Unit, GaloisConnection l r ∧
      (∀ f : Unit → Unit, l ≠ Set.image f ∧ r ≠ Set.preimage f) ∧
      (∀ f : Unit → Unit, l ≠ Set.preimage f ∧ r ≠ fStar f)) := by
  sorry

end OMA.S_mo_426829_c2
