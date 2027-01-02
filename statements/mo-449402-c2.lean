-- corrects: mo-449402
import Mathlib

/-!
https://mathoverflow.net/questions/449402

按原帖评论中的嵌入问题表述，在 ℂ 中取 ℚ 的代数闭包。固定同构
e : Gal(K/ℚ) ≃* H，要求提升 g 为开核满同态，且 φ ∘ g 等于先限制到 K 再应用 e。
由 Galois 对应，ker g 的不动域 L 是包含 K 的有限 Galois 扩张，
并带有与 φ 相容的 Gal(L/ℚ) ≃* G。反之，给定这样的 L 和同构，限制即给出 g。
-/

namespace OMA.S_mo_449402_c2

theorem main :
    ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H] (φ : G →* H),
      Function.Surjective φ →
      (¬ ∃ σ : H →* G, φ.comp σ = MonoidHom.id H) →
      ∃ (K : IntermediateField ℚ (algebraicClosure ℚ ℂ)) (_ : FiniteDimensional ℚ K)
        (_ : IsGalois ℚ K) (e : Gal(K/ℚ) ≃* H),
        ¬ ∃ g : Gal((algebraicClosure ℚ ℂ)/ℚ) →* G,
          Function.Surjective g ∧ IsOpen (g.ker : Set Gal((algebraicClosure ℚ ℂ)/ℚ)) ∧
          ∀ s, φ (g s) = e (s.restrictNormal K) := by
  sorry

end OMA.S_mo_449402_c2
