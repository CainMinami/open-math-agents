import OMAReductions.R_InscribedSquare_inscribed_square_problem_R3
import Mathlib

/-! Normalize a Jordan curve by translating and scaling a marked chord. -/
-- Credit: @sashaMSU
theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R3.H1 := by
  intro unit γ hγ
  have h : (1 : Circle) ≠ -1 := by
    intro he
    have := congrArg (fun z : Circle => (z : ℂ)) he
    norm_num at this
  let d := dist (γ 1) (γ (-1))
  have hd : 0 < d := dist_pos.mpr (hγ.injective.ne h)
  let f := fun x => d⁻¹ • (x - γ 1)
  have hinj : Function.Injective f :=
    fun _ _ he => sub_left_inj.mp (smul_right_injective _ (inv_ne_zero hd.ne') he)
  have emb : Topology.IsEmbedding (fun t => f (γ t)) := by
    have hc : Continuous (fun t => f (γ t)) :=
      by
        have := hγ.continuous
        unfold f
        fun_prop
    exact (hc.isClosedEmbedding (hinj.comp hγ.injective)).isEmbedding
  have scale (x y) : dist (f x) (f y) = d⁻¹ * dist x y := by
    unfold f
    rw [dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_pos.mpr hd).le]
  obtain ⟨i,j,k,l,H⟩ := unit _ emb (by simp [f]) (by rw [scale]; exact inv_mul_cancel₀ hd.ne')
  obtain ⟨hm,he,hij,hjk,hr⟩ := H
  refine ⟨i,j,k,l,?_,?_,fun e => hij (congrArg f e),fun e => hjk (congrArg f e),?_⟩
  · unfold f at hm
    rw [← smul_add, ← smul_add] at hm
    have heq := smul_right_injective _ (inv_ne_zero hd.ne') hm
    rw [sub_add_sub_comm, sub_add_sub_comm (γ j)] at heq
    exact sub_left_inj.mp heq
  · rw [scale,scale] at he
    exact mul_left_cancel₀ (inv_ne_zero hd.ne') he
  · rwa [scale,scale,mul_div_mul_left _ _ (inv_ne_zero hd.ne')] at hr

