-- corrects: mo-334514
import Mathlib

/-!
给定 Frobenius 级数及其 Lubin–Tate 形式群律（含形式逆元），
对应的形式群用点函子描述。参见 Lurie, Lecture 24, Lubin-Tate Formal Groups.
系数环采用混合特征完备 DVR 的刻画，求值时给系数环离散一致结构。
测试代数可带非离散拓扑。离散时取幂零元，局部环带极大理想进拓扑时取极大理想。
-/
namespace OMA.S_mo_334514_c2
open MvPowerSeries IsLocalRing Filter Topology

structure LubinTate (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] where
  π : R
  uniformizer : Ideal.span {π} = maximalIdeal R
  φ : MvPowerSeries (Fin 1) R
  origin : constantCoeff φ = 0
  linear : coeff (Finsupp.single 0 1) φ = π
  frobenius : MvPowerSeries.map (residue R) φ = X 0 ^ Nat.card (ResidueField R)
  F : FormalGroup R
  comm : F.IsComm
  inv : MvPowerSeries (Fin 1) R
  inv_zero : constantCoeff inv = 0
  inverse : F.toPowerSeries.subst ![inv, X 0] = 0
  compatible : φ.subst ![F.toPowerSeries] =
    F.toPowerSeries.subst ![φ.subst ![X 0], φ.subst ![X 1]]

abbrev Points (A : Type) [CommRing A] [UniformSpace A] :=
  {x : A // IsTopologicallyNilpotent x}

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
      [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
      [UniformSpace R] [DiscreteUniformity R] (D : LubinTate R)
      (A : Type) [CommRing A] [Algebra R A] [UniformSpace A] [T2Space A]
      [CompleteSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsLinearTopology A A],
    ∃ G : AddCommGroup (Points A),
      letI := G
      (0 : Points A).val = 0 ∧
      (∀ x y : Points A, (x + y).val =
        eval₂ (algebraMap R A) ![x.val, y.val] D.F.toPowerSeries) ∧
      (∀ x : Points A, (-x).val = eval₂ (algebraMap R A) ![x.val] D.inv) ∧
      (∃ e : Points A →+ Points A, ∀ x, (e x).val =
        eval₂ (algebraMap R A) ![x.val] D.φ) ∧
      (∀ (B : Type) [CommRing B] [Algebra R B] [UniformSpace B] [T2Space B]
        [CompleteSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B]
        (f : A →ₐ[R] B), Continuous f →
        (∀ x : Points A, IsTopologicallyNilpotent (f x.val)) ∧ ∀ x y : Points A,
        f (x + y).val = eval₂ (algebraMap R B) ![f x.val, f y.val] D.F.toPowerSeries) ∧
      (∀ [DiscreteTopology A], ∀ x : A, IsTopologicallyNilpotent x ↔ IsNilpotent x) ∧
      (∀ [IsLocalRing A], (𝓝 (0 : A)).HasBasis (fun _ : ℕ => True)
        (fun n => (↑(maximalIdeal A ^ n) : Set A)) →
        ∀ x : A, IsTopologicallyNilpotent x ↔ x ∈ maximalIdeal A) ∧
      (D.F = FormalGroup.𝔾ₘ → ∀ x y : Points A,
        1 + (x + y).val = (1 + x.val) * (1 + y.val)) := by sorry

end OMA.S_mo_334514_c2
