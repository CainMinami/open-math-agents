import OMAStatements.S_mo_382731_c2
import Mathlib

namespace DisphenoidC2

open EuclideanGeometry

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma sss_angle {a b c a' b' c' : E3} (h1 : dist a b = dist a' b') (h2 : dist b c = dist b' c')
    (h3 : dist c a = dist c' a') : ∠ a b c = ∠ a' b' c' := by
  have := angle_eq_of_congruent (side_side_side h1 h2 h3) 0 1 2
  simpa using this

/-- The sum at the vertex `A` of a disphenoid. -/
lemma vertex_sum (A B C D : E3) (hAB : A ≠ B) (h1 : dist A B = dist C D)
    (h2 : dist A C = dist B D) (h3 : dist A D = dist B C) :
    ∠ B A C + ∠ C A D + ∠ D A B = Real.pi := by
  have htri := angle_add_angle_add_angle_eq_pi C hAB
  -- htri : ∠ B A C + ∠ A C B + ∠ C B A = π
  have e1 : ∠ C A D = ∠ A C B := by
    apply sss_angle
    · exact dist_comm C A
    · rw [h3, dist_comm B C]
    · rw [dist_comm D C, ← h1, dist_comm A B]
  have e2 : ∠ D A B = ∠ C B A := by
    apply sss_angle
    · rw [dist_comm D A, h3, dist_comm B C]
    · exact dist_comm A B
    · rw [← h2, dist_comm A C]
  rw [e1, e2]; exact htri

lemma all_defects (A B C D : E3) (hAB : A ≠ B) (h1 : dist A B = dist C D)
    (h2 : dist A C = dist B D) (h3 : dist A D = dist B C) :
    OMA.S_mo_382731_c2.AllDefectsPi A B C D := by
  have hCD : C ≠ D := by
    intro h; rw [h, dist_self] at h1; exact hAB (dist_eq_zero.mp h1)
  refine ⟨vertex_sum A B C D hAB h1 h2 h3, ?_, ?_, ?_⟩
  · have := vertex_sum B A D C hAB.symm (by rw [dist_comm B A, h1, dist_comm C D])
      (by rw [← h2]) (by rw [h3])
    rw [angle_comm A B D, angle_comm D B C, angle_comm C B A] at this
    linarith
  · have := vertex_sum C D A B hCD (by rw [← h1]) (by rw [dist_comm C A, h2, dist_comm B D])
      (by rw [dist_comm C B, ← h3, dist_comm A D])
    linarith
  · have := vertex_sum D C B A hCD.symm (by rw [dist_comm D C, ← h1, dist_comm A B])
      (by rw [dist_comm D B, ← h2, dist_comm A C]) (by rw [dist_comm D A, h3, dist_comm B C])
    rw [angle_comm C D B, angle_comm B D A, angle_comm A D C] at this
    linarith

noncomputable def pA : E3 := WithLp.toLp 2 ![1, 2, 3]
noncomputable def pB : E3 := WithLp.toLp 2 ![1, -2, -3]
noncomputable def pC : E3 := WithLp.toLp 2 ![-1, 2, -3]
noncomputable def pD : E3 := WithLp.toLp 2 ![-1, -2, 3]

lemma dist_calc (x y : Fin 3 → ℝ) :
    dist (WithLp.toLp 2 x : E3) (WithLp.toLp 2 y) =
      Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

lemma dAB : dist pA pB = Real.sqrt 52 := by
  rw [pA, pB, dist_calc]; congr 1; simp; norm_num
lemma dCD : dist pC pD = Real.sqrt 52 := by
  rw [pC, pD, dist_calc]; congr 1; simp; norm_num
lemma dAC : dist pA pC = Real.sqrt 40 := by
  rw [pA, pC, dist_calc]; congr 1; simp; norm_num
lemma dBD : dist pB pD = Real.sqrt 40 := by
  rw [pB, pD, dist_calc]; congr 1; simp; norm_num
lemma dAD : dist pA pD = Real.sqrt 20 := by
  rw [pA, pD, dist_calc]; congr 1; simp; norm_num
lemma dBC : dist pB pC = Real.sqrt 20 := by
  rw [pB, pC, dist_calc]; congr 1; simp; norm_num

lemma indep : AffineIndependent ℝ ![pA, pB, pC, pD] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  have h0 := congrArg (fun v : E3 => v 0) hv
  have h1 := congrArg (fun v : E3 => v 1) hv
  have h2 := congrArg (fun v : E3 => v 2) hv
  simp [Fin.sum_univ_four, pA, pB, pC, pD] at h0 h1 h2
  rw [Fin.sum_univ_four] at hw
  intro i
  fin_cases i <;> simp <;> linarith

end DisphenoidC2

theorem OMA.solution : type_of% @OMA.S_mo_382731_c2.main := by
  refine ⟨fun A B C D hAB h1 h2 h3 => DisphenoidC2.all_defects A B C D hAB h1 h2 h3, ?_⟩
  refine ⟨DisphenoidC2.pA, DisphenoidC2.pB, DisphenoidC2.pC, DisphenoidC2.pD,
    DisphenoidC2.indep, ?_, ?_⟩
  · apply DisphenoidC2.all_defects
    · intro h; have := DisphenoidC2.dAB; rw [h, dist_self] at this
      have h52 : (0 : ℝ) < Real.sqrt 52 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    · rw [DisphenoidC2.dAB, DisphenoidC2.dCD]
    · rw [DisphenoidC2.dAC, DisphenoidC2.dBD]
    · rw [DisphenoidC2.dAD, DisphenoidC2.dBC]
  · rw [DisphenoidC2.dAB, DisphenoidC2.dAC]
    intro h
    have := (Real.sqrt_inj (by norm_num) (by norm_num)).mp h
    norm_num at this
