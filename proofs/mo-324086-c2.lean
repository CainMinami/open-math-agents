import OMAStatements.S_mo_324086_c2
import Mathlib

namespace MO324086C2

open MvPolynomial OMA.S_mo_324086_c2

theorem V0_le (n : ℕ) : V0 n ≤ restrictTotalDegree (Fin n) ℚ 1 := by
  unfold V0
  rw [Submodule.span_le]
  rintro p (rfl | ⟨i, rfl⟩)
  · simp [mem_restrictTotalDegree]
  · simp [mem_restrictTotalDegree, totalDegree_X]

theorem reach_le {n k : ℕ} {V : Submodule ℚ (MvPolynomial (Fin n) ℚ)} (h : Reach n k V) :
    V ≤ restrictTotalDegree (Fin n) ℚ (2 ^ k) := by
  induction h with
  | zero => simpa using V0_le n
  | @step k V v w _ hv hw ih =>
    apply sup_le
    · intro p hp
      have := ih hp
      rw [mem_restrictTotalDegree] at this ⊢
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [Submodule.span_le]
      rintro p rfl
      have h1 := ih hv
      have h2 := ih hw
      rw [SetLike.mem_coe, mem_restrictTotalDegree] at *
      calc (v * w).totalDegree ≤ v.totalDegree + w.totalDegree := totalDegree_mul v w
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add h1 h2
        _ = 2 ^ (k + 1) := by ring

theorem deg_two : 2 ≤ (X 0 ^ 2 + X 0 + 1 : MvPolynomial (Fin 1) ℚ).totalDegree := by
  have hmem : (Finsupp.single (0 : Fin 1) 2) ∈ (X 0 ^ 2 + X 0 + 1 : MvPolynomial (Fin 1) ℚ).support := by
    have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
      intro h
      have := congrArg (fun f => f 0) h
      simp at this
    rw [mem_support_iff]
    simp [coeff_X_pow, coeff_X, coeff_one, hne]
  have := le_totalDegree hmem
  simpa using this

end MO324086C2

open MvPolynomial OMA.S_mo_324086_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_324086_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨_, Reach.step (X 0) (X 0 + 1) Reach.zero ?_ ?_, ?_⟩
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    · refine Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
        (Submodule.subset_span (Set.mem_insert _ _))
    · have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ V0 1 ⊔ Submodule.span ℚ {X 0 * (X 0 + 1)} :=
        Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
      have h2 : X 0 * (X 0 + 1) ∈ V0 1 ⊔ Submodule.span ℚ {(X 0 * (X 0 + 1) : MvPolynomial (Fin 1) ℚ)} :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have : (X 0 ^ 2 + X 0 + 1 : MvPolynomial (Fin 1) ℚ) = X 0 * (X 0 + 1) + 1 := by ring
      rw [this]
      exact Submodule.add_mem _ h2 h1
  · rintro ⟨V, hV, hp⟩
    have h := MO324086C2.reach_le hV hp
    rw [mem_restrictTotalDegree] at h
    have := MO324086C2.deg_two
    simp at h
    omega
  · intro n k V h p hp
    exact (mem_restrictTotalDegree _ _ _).1 (MO324086C2.reach_le h hp)
