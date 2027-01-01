-- corrects: mo-368001
import Mathlib

/-!
原题 https://mathoverflow.net/questions/368001 （harryxo）。

用实直线的序自同构表示保向同胚。判据只比较有理点及其群作用像，
要求扭曲作用在一族稠密标记点上实现同一组严格不等式。
其中至少有一个群元素把一个标记点移过另一个标记点。
-/

namespace OMA.S_mo_368001_c2

def cyclicAction {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    Multiplicative ℤ →* MulAut (FreeGroup (Fin n)) :=
  zpowersHom _ φ

theorem main :
    ∀ (n : ℕ) (φ : MulAut (FreeGroup (Fin n)))
      (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ)), ρ ≠ 1 →
    ((∃ σ : (FreeGroup (Fin n) ⋊[cyclicAction φ] Multiplicative ℤ) →* (ℝ ≃o ℝ),
        σ.comp SemidirectProduct.inl = ρ) ↔
      ∃ y : ℚ → ℝ,
        (∀ a b : ℝ, a < b → ∃ q, a < y q ∧ y q < b) ∧
        (∀ (g : FreeGroup (Fin n)) (q r : ℚ),
          ρ g q < (r : ℝ) ↔ ρ (φ g) (y q) < y r) ∧
        (∃ (g : FreeGroup (Fin n)) (q r : ℚ),
          r < q ∧ ρ (φ g) (y q) < y r)) := by
  sorry

end OMA.S_mo_368001_c2
