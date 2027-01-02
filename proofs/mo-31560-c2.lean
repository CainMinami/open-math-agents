import OMAStatements.S_mo_31560_c2
import Mathlib

open Matrix OMA.S_mo_31560_c2

namespace HypUnion

theorem univ_of_two (n : ℕ) (hn : 2 ≤ n) : M n {a | a ≠ 0} = Set.univ := by
  ext z
  simp only [M, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, exists_prop]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  by_cases hz : z i0 = 0 ∧ z i1 = 0
  · refine ⟨Pi.single i0 1, ?_, ?_⟩
    · intro h; have := congrFun h i0; simp at this
    · rw [single_dotProduct, hz.1, mul_zero]
  · refine ⟨Pi.single i0 (z i1) - Pi.single i1 (z i0), ?_, ?_⟩
    · intro h
      have e0 := congrFun h i0
      have e1 := congrFun h i1
      simp [h01, h01.symm] at e0 e1
      exact hz ⟨e1, e0⟩
    · rw [sub_dotProduct, single_dotProduct, single_dotProduct]; ring

theorem closed_hyp (n : ℕ) (a : Fin n → ℂ) : IsClosed {z : Fin n → ℂ | a ⬝ᵥ z = 0} := by
  apply isClosed_eq _ continuous_const
  unfold dotProduct
  fun_prop

theorem closed_fin (n : ℕ) (S : Finset (Fin n → ℂ)) : IsClosed (M n ↑S) := by
  unfold M
  exact isClosed_biUnion_finset fun a _ => closed_hyp n a

/-- The line through the points `(-r, 1)`. -/
noncomputable def φ (r : ℝ) : Fin 2 → ℂ := ![-(r : ℂ), 1]

theorem φ_cont : Continuous φ := by
  apply continuous_pi
  intro i
  fin_cases i
  · simp only [φ]; exact (Complex.continuous_ofReal.neg)
  · simp only [φ]; exact continuous_const

theorem φ_mem (r : ℝ) : φ r ∈ M 2 S₀ ↔ ∃ q : ℚ, (q : ℝ) = r := by
  simp only [M, S₀, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_range]
  constructor
  · rintro ⟨a, ⟨q, rfl⟩, h⟩
    refine ⟨q, ?_⟩
    simp [φ, dotProduct, Fin.sum_univ_two] at h
    have h' : ((q : ℝ) : ℂ) = (r : ℂ) := by push_cast; linear_combination h
    exact_mod_cast h'
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by simp [φ, dotProduct, Fin.sum_univ_two]⟩

theorem not_closed : ¬ IsClosed (M 2 S₀) := by
  intro hc
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ φ ⁻¹' M 2 S₀ := by
    rintro _ ⟨q, rfl⟩
    exact (φ_mem _).mpr ⟨q, rfl⟩
  have hcl : IsClosed (φ ⁻¹' M 2 S₀) := hc.preimage φ_cont
  have huniv : Set.univ ⊆ φ ⁻¹' M 2 S₀ := by
    rw [← Rat.denseRange_cast.closure_range]
    exact hcl.closure_subset_iff.mpr hsub
  obtain ⟨q, hq⟩ := (φ_mem (Real.sqrt 2)).mp (huniv (Set.mem_univ _))
  exact irrational_sqrt_two ⟨q, hq⟩

end HypUnion

theorem OMA.solution : type_of% @OMA.S_mo_31560_c2.main := by
  refine ⟨HypUnion.univ_of_two, HypUnion.closed_fin, Set.countable_range _, ?_,
    HypUnion.not_closed, fun h => HypUnion.not_closed (isOpen_compl_iff.mp h)⟩
  rintro _ ⟨q, rfl⟩ h
  have := congrFun h 0
  simp at this
