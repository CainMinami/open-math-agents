-- corrects: mo-480250
import Mathlib

namespace OMA.S_mo_480250_c2

/-!
采用仿射代数商。B 是实仿射簇的坐标环，S 是不变子环，
商映射在坐标环上对应包含 S → B。自由性在复几何点上表述。
给定正则映射 f（按坐标环反向书写），它有全局正则提升
当且仅当它在源的泛点处的纤维有 ℝ(X₁,…,Xₙ) 有理点。
无需假设 f 占优。
-/
theorem main : ∀ (n : ℕ) (B G : Type) [CommRing B] [Algebra ℝ B]
    [Algebra.FiniteType ℝ B] [IsReduced B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G ℝ B]
    (_free : ∀ (p : B →ₐ[ℝ] ℂ) (g : G), (∀ b, p (g • b) = p b) → g = 1)
    (S : Subalgebra ℝ B) (hS : ∀ b : B, b ∈ S ↔ ∀ g : G, g • b = b)
    (f : S →ₐ[ℝ] MvPolynomial (Fin n) ℝ),
    (∃ F : B →ₐ[ℝ] MvPolynomial (Fin n) ℝ, ∀ s : S, F s = f s) ↔
    (∃ P : B →ₐ[ℝ] FractionRing (MvPolynomial (Fin n) ℝ),
      ∀ s : S, P s = algebraMap (MvPolynomial (Fin n) ℝ)
        (FractionRing (MvPolynomial (Fin n) ℝ)) (f s)) := by
  sorry

end OMA.S_mo_480250_c2
