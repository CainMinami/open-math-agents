import OMAStatements.S_mo_377520_c2
import Mathlib

open Module OMA.S_mo_377520_c2

namespace W2e377520

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem inj (J : E →ₗ[ℝ] E) (hJ : ∀ v, J (J v) = -v) : Function.Injective J := by
  intro x y h
  have := congrArg J h
  rw [hJ, hJ] at this
  exact neg_injective this

theorem rank_map (J : E →ₗ[ℝ] E) (hJ : ∀ v, J (J v) = -v) (P : Submodule ℝ E) :
    finrank ℝ (P.map J) = finrank ℝ P :=
  (Submodule.equivMapOfInjective J (inj J hJ) P).finrank_eq.symm

theorem pr_iff (J : E →ₗ[ℝ] E) (hJ : ∀ v, J (J v) = -v) (P : Submodule ℝ E) :
    PurelyReal J P ↔ P ⊓ P.map J = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_map] at hx
    obtain ⟨hxP, y, hy, rfl⟩ := hx
    rw [h y hy hxP, map_zero]
    exact Submodule.zero_mem _
  · intro h v hv hJv
    have hm : J v ∈ P ⊓ P.map J := Submodule.mem_inf.2 ⟨hJv, Submodule.mem_map_of_mem hv⟩
    rw [h, Submodule.mem_bot] at hm
    exact inj J hJ (by rw [hm, map_zero])

theorem ai_iff (J : E →ₗ[ℝ] E) (P : Submodule ℝ E) :
    AntiInvariant J P ↔ P.map J ≤ Pᗮ := by
  constructor
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [real_inner_comm]
    exact h v hv w hw
  · intro h v hv w hw
    have := h (Submodule.mem_map_of_mem hv)
    rw [Submodule.mem_orthogonal] at this
    rw [real_inner_comm]
    exact this w hw

end W2e377520

open W2e377520 in
theorem OMA.solution : type_of% @OMA.S_mo_377520_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ J hJ P
    refine ⟨?_, pr_iff J hJ P, ?_, ai_iff J P, ?_⟩
    · intro h v hv hJv
      have h0 := h v hv (J v) hJv
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
      exact inj J hJ (by rw [h0, map_zero])
    · intro hd
      rw [pr_iff J hJ P]
      constructor
      · intro hinf
        refine IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq ?_)
        have := Submodule.finrank_sup_add_finrank_inf_eq P (P.map J)
        rw [hinf, finrank_bot, rank_map J hJ P] at this
        omega
      · exact fun h => h.inf_eq_bot
    · intro hd
      rw [ai_iff J P]
      constructor
      · intro hle
        apply Submodule.eq_of_le_of_finrank_eq hle
        have := Submodule.finrank_add_finrank_orthogonal P
        rw [rank_map J hJ P]
        omega
      · exact fun h => h.le
  · intro v
    ext i
    fin_cases i <;> simp [J4]
  · refine ⟨WithLp.toLp 2 ![1, 0, 0, 0], WithLp.toLp 2 ![1, 1, 1, 0], ?_, ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) hst
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) hst
      simp at h0 h1
      constructor <;> linarith
    · intro x hx hJx
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
      obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 hJx
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) hcd
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) hcd
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) hcd
      have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) hcd
      simp [J4] at h0 h1 h2 h3
      have hb : b = 0 := by linarith
      have ha : a = 0 := by linarith
      rw [ha, hb, zero_smul, zero_smul, add_zero]
    · intro h
      have := h _ (Submodule.subset_span (Set.mem_insert _ _)) _
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      simp [J4, PiLp.inner_apply, Fin.sum_univ_four] at this
