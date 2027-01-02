import OMAStatements.S_mo_57550_c2
-- Problem: mo-57550-c2
-- Upstream: open-math-agents statements/mo-57550-c2.lean (declaration OMA.S_mo_57550_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Compactness: `RᵀR = 1` gives `Σ_k R k j² = 1`, so every entry lies in `[-1, 1]`; the rotation set is closed (continuity of `Rᵀ * R` and `det`) inside the compact box `Π Π [-1,1]` (`isCompact_univ_pi`). Maximizer: `R ↦ blockProduct A v R` is continuous (polynomial entries, `fun_prop`), and `M ↦ M.toEuclideanLin.toContinuousLinearMap` is linear on a finite-dimensional space, hence continuous, so the objective is continuous and attains its maximum on the nonempty compact set (`IsCompact.exists_isMaxOn`, `1` is a rotation).
-/

namespace OMA.P575
open OMA.S_mo_57550_c2 Matrix

lemma entry_le (R : Three) (h : Rᵀ * R = 1) (i j : Fin 3) : |R i j| ≤ 1 := by
  have hjj := congrFun (congrFun h j) j
  simp only [mul_apply, transpose_apply, one_apply_eq] at hjj
  have : R i j * R i j ≤ ∑ k, R k j * R k j :=
    Finset.single_le_sum (f := fun k => R k j * R k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [hjj] at this
  rw [abs_le]; constructor <;> nlinarith

lemma compact_rot : IsCompact {R : Three | rotation R} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hK.of_isClosed_subset
  · apply IsClosed.inter
    · exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
    · exact isClosed_eq (continuous_id.matrix_det) continuous_const
  · intro R hR
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i j
    exact abs_le.1 (entry_le R hR.1 i j)

theorem sol_aux :
    IsCompact {R : Three | rotation R} ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n × Fin 3) ℝ) (v : Fin n → Fin 3 → ℝ),
      ∃ R : Three, rotation R ∧ ∀ S : Three, rotation S → objective A v S ≤ objective A v R := by
  refine ⟨compact_rot, fun m n A v => ?_⟩
  have hne : ({R : Three | rotation R}).Nonempty := ⟨1, by simp [S_mo_57550_c2.rotation]⟩
  have hB : Continuous fun R : Three => blockProduct A v R := by
    unfold blockProduct
    fun_prop
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hc : Continuous fun R : Three => objective A v R := by
    have : (fun R : Three => objective A v R) = fun R => ‖L (blockProduct A v R)‖ := rfl
    rw [this]
    exact (hL.comp hB).norm
  obtain ⟨R, hR, hmax⟩ := compact_rot.exists_isMaxOn hne hc.continuousOn
  exact ⟨R, hR, fun S hS => hmax hS⟩

end OMA.P575

theorem OMA.solution : type_of% @OMA.S_mo_57550_c2.main := OMA.P575.sol_aux
