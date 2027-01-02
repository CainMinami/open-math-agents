-- corrects: mo-231449
import Mathlib

/-!
# 有限维半单 Hopf 代数的符号表示

原题 https://mathoverflow.net/questions/231449 询问如何推广，未规定唯一性。
这里给出一种在同构下不变的构造。群状元素在正则模上左乘的行列式是乘法特征。
考虑它在整个代数上的所有中心二次延拓，取它们的卷积积。中心性使乘积与次序无关。
若无延拓，空积为余单位。一般情形在群状元素上的值由延拓数决定。
群代数恰有一个这样的延拓，所得一维表示正好给出原题的左乘置换符号。
-/

namespace OMA.S_mo_231449_c2

noncomputable section

abbrev CentralChar (H : Type) [Ring H] [HopfAlgebra ℂ H] :=
  ↥(Submonoid.center (WithConv (H →ₐ[ℂ] ℂ)))

/-- 卷积平方为余单位、在所有群状元素上等于左乘行列式的中心特征。 -/
def lifts (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] :
    Finset (CentralChar H) := by
  classical
  letI : Finite (WithConv (H →ₐ[ℂ] ℂ)) := Finite.of_injective _ WithConv.ofConv_injective
  letI := Fintype.ofFinite (CentralChar H)
  exact Finset.univ.filter fun χ : CentralChar H =>
    χ ^ 2 = 1 ∧ ∀ x : H, IsGroupLikeElem ℂ x → χ.val x = LinearMap.det (LinearMap.mul ℂ H x)

/-- 所有延拓的卷积积给出一维复表示。 -/
def signRep (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] :
    H →ₐ[ℂ] ℂ :=
  (∏ χ ∈ lifts H, χ).val.ofConv

theorem main :
    (∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H],
      WithConv.toConv (signRep H) ^ 2 = 1 ∧
      ∀ x : H, IsGroupLikeElem ℂ x →
        signRep H x = LinearMap.det (LinearMap.mul ℂ H x) ^ (lifts H).card) ∧
    (∀ (H K : Type) [Ring H] [Ring K] [HopfAlgebra ℂ H] [HopfAlgebra ℂ K]
      [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [IsSemisimpleRing H] [IsSemisimpleRing K]
      (e : H ≃ₐc[ℂ] K) (x : H), signRep K (e x) = signRep H x) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      (lifts (MonoidAlgebra ℂ G)).card = 1 ∧
      ∀ g : G, signRep (MonoidAlgebra ℂ G) (MonoidAlgebra.single g 1) =
        ((Equiv.Perm.sign (Equiv.mulLeft g) : ℤ) : ℂ)) := by sorry

end

end OMA.S_mo_231449_c2
