import OMAStatements.S_mo_355197_c2

open OMA.S_mo_355197_c2

namespace OMA.P_mo_355197_c2

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]

private lemma swap_lie {α : L →ₗ[K] L} (hα : IsAntisymmetric α) (X Y : L) :
    ⁅α X, Y⁆ = ⁅α Y, X⁆ := by
  have h := hα X Y
  rw [← lie_skew (α Y) X]
  exact eq_neg_of_add_eq_zero_left h

private lemma part1 (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K L) (hB : IsInvariant B)
    (α : L →ₗ[K] L) (hα : IsAntisymmetric α) (X Y Z : L) : B (α X) ⁅Y, Z⁆ = 0 := by
  set T : L → L → L → K := fun X Y Z => B (α X) ⁅Y, Z⁆ with hT
  have hsym : ∀ X Y Z, T X Y Z = T Y X Z := by
    intro X Y Z
    simp only [hT]
    rw [← hB, swap_lie hα X Y, hB]
  have hanti : ∀ X Y Z, T X Y Z = - T X Z Y := by
    intro X Y Z
    simp only [hT]
    rw [← lie_skew Z Y, map_neg, neg_neg]
  have key : T X Y Z = - T X Y Z := by
    calc T X Y Z = T Y X Z := hsym X Y Z
      _ = - T Y Z X := hanti Y X Z
      _ = - T Z Y X := by rw [hsym Y Z X]
      _ = T Z X Y := by rw [hanti Z Y X, neg_neg]
      _ = T X Z Y := hsym Z X Y
      _ = - T X Y Z := by rw [hanti X Z Y]
  have h2T : (2 : K) * T X Y Z = 0 := by
    rw [two_mul]; nth_rewrite 2 [key]; exact add_neg_cancel _
  exact (mul_eq_zero.mp h2T).resolve_left h2

private lemma part2 (α : L →ₗ[K] L) (h : ∀ X Y : L, ⁅α X, Y⁆ = 0) : IsAntisymmetric α := by
  intro X Y
  rw [h X Y, ← lie_skew X (α Y), h Y X, neg_zero, add_zero]

private lemma part3 (h2 : (2 : K) ≠ 0) (B : LinearMap.BilinForm K L) (hB : IsInvariant B)
    (hnd : ∀ x : L, (∀ y, B x y = 0) → x = 0) (α : L →ₗ[K] L) :
    IsAntisymmetric α ↔ ∀ X Y : L, ⁅α X, Y⁆ = 0 := by
  constructor
  · intro hα X Y
    apply hnd
    intro Z
    rw [hB]
    exact part1 h2 B hB α hα X Y Z
  · exact part2 α

private lemma part4 [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L]
    (α : L →ₗ[K] L) (hα : IsAntisymmetric α) : α = 0 := by
  have hK : LieAlgebra.IsKilling K L := inferInstance
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hB : IsInvariant (killingForm K L) := by
    intro x y z
    exact LieModule.traceForm_apply_lie_apply K L L x y z
  have hnd : ∀ x : L, (∀ y, killingForm K L x y = 0) → x = 0 := by
    intro x hx
    have hker : x ∈ LinearMap.ker (killingForm K L) := by
      rw [LinearMap.mem_ker]; ext y; exact hx y
    rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker
    exact (Submodule.mem_bot K).mp hker
  have hc := (part3 h2 (killingForm K L) hB hnd α).mp hα
  ext X
  have hmem : α X ∈ LieAlgebra.center K L := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro Y
    rw [← lie_skew, hc X Y, neg_zero]
  rw [LieAlgebra.center_eq_bot K L] at hmem
  simpa using hmem

end OMA.P_mo_355197_c2

open OMA.P_mo_355197_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_355197_c2.main :=
  ⟨fun _ _ _ _ _ h2 B hB α hα X Y Z => part1 h2 B hB α hα X Y Z,
    fun _ _ _ _ _ α h => part2 α h,
    fun _ _ _ _ _ h2 B hB hnd α => part3 h2 B hB hnd α,
    fun _ _ _ _ _ _ _ _ α hα => part4 α hα⟩
