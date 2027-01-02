-- corrects: mo-108465
import Mathlib

/-!
MathOverflow 108465, https://mathoverflow.net/questions/108465

用线性代数给出可检验的初等证明见证。轨道列保持线性无关，给出次数的上界。
对每个中间域 F，要求构造两组基，分别由互异的限制和逐点固定 F 的自同构组成。
两组基的大小分别为 [F : K] 和 [L : F]。通过自然同构 G ≃ Aut(L/K)
把子群对应写在 Aut(L/K) 上。最后用逐点等式指定限制同态。
-/

namespace OMA.S_mo_108465_c2

open Module IntermediateField

theorem main : ∀ (L : Type) [Field L] (G : Subgroup (RingAut L)) [Finite G],
    let K := FixedPoints.subfield G L
    (∀ s : Finset L, LinearIndepOn K id (s : Set L) →
      LinearIndepOn L (fun x (g : G) => g.val x) (s : Set L)) ∧
    FiniteDimensional K L ∧ finrank K L = Nat.card G ∧
    Function.Bijective (MulSemiringAction.toAlgAut G K L) ∧
    (∀ F : IntermediateField K L,
      (∃ b : Basis ((L ≃ₐ[K] L) ⧸ F.fixingSubgroup) L (F →ₗ[K] L),
        ∀ (σ : L ≃ₐ[K] L) (x : F), b (QuotientGroup.mk σ) x = σ x) ∧
      (∃ c : Basis F.fixingSubgroup L (L →ₗ[F] L),
        ∀ (σ : F.fixingSubgroup) (x : L), c σ x = σ.val x) ∧
      fixedField F.fixingSubgroup = F) ∧
    (∀ H : Subgroup (L ≃ₐ[K] L), (fixedField H).fixingSubgroup = H) ∧
    (∀ F : IntermediateField K L, (∀ (g : G) (x : L), x ∈ F → g.val x ∈ F) →
      ∃ ρ : (L ≃ₐ[K] L) →* (F ≃ₐ[K] F),
        (∀ (σ : L ≃ₐ[K] L) (x : F), (ρ σ x : L) = σ x) ∧
        Function.Surjective ρ ∧ ρ.ker = F.fixingSubgroup) := by
  sorry

end OMA.S_mo_108465_c2
