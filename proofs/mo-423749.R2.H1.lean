import OMAReductions.R_mo_423749_R2

/-! A sequence agreeing on longer and longer initial segments converges
in the induced Cantor topology. Thus a closed piece missing b must miss
some whole cylinder around b. -/
-- Credit: @sashaMSU
open OMA.S_mo_423749 Set Filter TopologicalSpace
open scoped Topology

theorem OMA.solution : OMA.R_mo_423749_R2.H1 := by
  classical
  intro A hA S
  let code : A → ℕ → Bool := fun a i => decide (i ∈ a.val)
  let : TopologicalSpace A := TopologicalSpace.induced code inferInstance
  have emb : Topology.IsEmbedding code := by
    refine ⟨⟨rfl⟩,fun a b e => Subtype.ext ?_⟩
    ext i
    simpa [code] using congrFun e i
  have hQ : IsQSpace A := by
    by_contra bad
    exact hA.not_ge (csInf_le' (show Cardinal.mk A ∈
      {c : Cardinal | ∃ (X : Type) (t : TopologicalSpace X),
        @MetrizableSpace X t ∧ @SeparableSpace X t ∧ ¬ @IsQSpace X t ∧ Cardinal.mk X = c}
      from ⟨A,inferInstance,emb.metrizableSpace,emb.separableSpace,bad,rfl⟩))
  obtain ⟨U,op,e⟩ := (hQ Sᶜ).eq_iInter_nat
  refine ⟨fun n => (U n)ᶜ,by simpa using congrArg (fun T : Set A => Tᶜ) e,?_⟩
  intro n b hb
  have hb' : b ∈ U n := by simpa using hb
  by_contra! bad
  choose x hx agree using bad
  have lim : Tendsto x atTop (𝓝 b) := by
    apply emb.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with k hk
    simp [code,agree k i hk]
  obtain ⟨k,hk⟩ := (lim.eventually ((op n).eventually_mem hb')).exists
  exact hx k hk

