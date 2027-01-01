-- corrects: mo-190710
import Mathlib

/-!
MathOverflow 190710, Karl Schwede 的回答 190717 所建议的双对偶近似。
对任意理想，在包含映射处取值，取双对偶在环中的像。
整环情形证明该映射单射，并用任意非零理想元素给出两次理想商的计算式。
在有规范化 gcd 的整环中，有限生成理想的上界只需计算生成元的 gcd。
行列式非零的方阵，其余核的零化理想恰好等于这一上界。
-/

namespace OMA.S_mo_190710_c2

def atInclusion {R : Type} [CommRing R] (J : Ideal R) :
    ((J →ₗ[R] R) →ₗ[R] R) →ₗ[R] R where
  toFun F := F J.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hull {R : Type} [CommRing R] (J : Ideal R) : Ideal R :=
  LinearMap.range (atInclusion J)

theorem main :
    ∀ (k R : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R] [IsLocalRing R],
      (∀ J : Ideal R, J ≤ hull J) ∧
      (∀ [IsDomain R], (∀ J : Ideal R, Function.Injective (atInclusion J) ∧
        ∀ a ∈ J, a ≠ 0 →
          let P := Ideal.span ({a} : Set R)
          hull J = P.colon (P.colon (J : Set R) : Set R)) ∧
        (∀ [NormalizedGCDMonoid R] (s : Finset R),
          hull (Ideal.span (s : Set R)) = Ideal.span ({s.gcd id} : Set R)) ∧
        (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), A.det ≠ 0 →
          let I := Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin)
          hull I = I)) := by
  sorry

end OMA.S_mo_190710_c2
