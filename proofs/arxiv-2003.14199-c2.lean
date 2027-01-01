import OMAStatements.S_arxiv_2003_14199_c2
import Mathlib

open OMA.S_arxiv_2003_14199_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199_c2.main := by
  intro A N pred distance
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    unfold headwayCost
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun l hl => ?_
    rw [if_pos (hz j i l hl)]
  · intro z hz
    simp only [headwaySet, Set.mem_setOf_eq, not_forall] at hz
    obtain ⟨j, i, l, hl, hlt⟩ := hz
    unfold headwayCost
    rw [ENNReal.sum_eq_top]
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [ENNReal.sum_eq_top]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [ENNReal.sum_eq_top]
    refine ⟨l, hl, ?_⟩
    convert if_neg hlt
  · intro z hz w hw θ η hθ hη hθη j i l hl
    have h1 := hz j i l hl
    have h2 := hw j i l hl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have k : θ * distance + η * distance = distance := by rw [← add_mul, hθη, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 hθ, mul_le_mul_of_nonneg_left h2 hη]
  · have : headwaySet (N := N) pred distance =
        ⋂ j, ⋂ i, ⋂ l ∈ pred i, {z : Positions A N | distance ≤ z l j - z i j} := by
      ext z; simp [headwaySet]
    rw [this]
    refine isClosed_iInter fun j => isClosed_iInter fun i => isClosed_biInter fun l _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
