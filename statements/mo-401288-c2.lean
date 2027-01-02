-- corrects: mo-401288
import Mathlib

/-!
MathOverflow 401288 问给定一个 sl₂ 三元组的作用后还需要多少信息。
按额外给出的元素的作用算子数计量，恢复指在原空间上唯一确定整个作用。
给出两种精确结论。对任意恢复方法，零个额外算子普遍足够当且仅当
三元组张成整个代数，反例甚至可取在伴随空间上。对只用线性组合和
与已知的 e 取括号的恢复算法，最小数为下述商空间维数，且任意商基的
提升都达到此数。允许任意括号时这个数只是上界。无需正则性假设。
-/

namespace OMA.S_mo_401288_c2
open LieAlgebra Module

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

def Determines (h e f : L) (S : Set L) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V],
    letI : LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing
    ∀ (ρ σ : L →ₗ⁅ℂ⁆ Module.End ℂ V),
    ρ h = σ h → ρ e = σ e → ρ f = σ f → Set.EqOn ρ σ S → ρ = σ

def Reaches (h e f : L) (S : Set L) : Prop :=
  ∀ W : Submodule ℂ L, h ∈ W → e ∈ W → f ∈ W → S ⊆ W →
    (∀ x ∈ W, ⁅e, x⁆ ∈ W) → W = ⊤

noncomputable def known (h e f : L) : Submodule ℂ L :=
  Submodule.span ℂ {e, f, h} ⊔ LinearMap.range (ad ℂ L e)

theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] (h e f : L) (t : IsSl2Triple h e f),
    (Determines h e f ∅ ↔ Submodule.span ℂ ({e, f, h} : Set L) = ⊤) ∧
    (∀ S : Set L, Reaches h e f S ↔
      Submodule.span ℂ ((known h e f).mkQ '' S) = ⊤) ∧
    (∀ S : Set L, Reaches h e f S → Determines h e f S) ∧
    IsLeast {n : ℕ | ∃ s : Fin n → L, Reaches h e f (Set.range s)}
      (finrank ℂ (L ⧸ known h e f)) ∧
    finrank ℂ (L ⧸ known h e f) ≤ finrank ℂ (LinearMap.ker (ad ℂ L e)) := by sorry

end OMA.S_mo_401288_c2
