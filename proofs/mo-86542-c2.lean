import OMAStatements.S_mo_86542_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86542_c2.main := by
  intro E _ _ _ _ _ _ _ X hX hconv hfin
  have hKM := closure_convexHull_extremePoints hX hconv
  have hclosed : IsClosed (convexHull ℝ (X.extremePoints ℝ)) :=
    hfin.isClosed_convexHull ℝ
  have heq : X = convexHull ℝ (X.extremePoints ℝ) := by
    rw [hclosed.closure_eq] at hKM
    exact hKM.symm
  refine ⟨heq, ?_⟩
  rw [heq, hfin.convexHull_eq_image]
  let := hfin.fintype
  -- the standard simplex lives in a finite-dimensional (metrizable) space
  have hsimp : IsSeqCompact (stdSimplex ℝ (X.extremePoints ℝ)) :=
    (isCompact_stdSimplex ℝ _).isSeqCompact
  refine hsimp.image ?_
  exact (LinearMap.continuous_on_pi _).seqContinuous
