import OMAStatements.S_mo_337663_c2

open OMA.S_mo_337663_c2
open scoped ContDiff
noncomputable section
variable {d k : ℕ}

private theorem eq_add (G : BallMetric d) {u w : Form d (k+1)}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    equations G (u + w) = equations G u + equations G w := by
  have h := fun x => fderiv_add (hu.differentiable (by simp) x) (hw.differentiable (by simp) x)
  apply Prod.ext <;> funext x v
  · simp [equations, exterior, h, mul_add, Finset.sum_add_distrib]
  · simp [equations, codiff, covariant, h, Finset.sum_add_distrib,
      add_sub_add_comm, mul_add]
    exact add_comm _ _

private theorem eq_smul (G : BallMetric d) {u : Form d (k+1)}
    (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    equations G (c • u) = c • equations G u := by
  have h := fun x => fderiv_const_smul (hu.differentiable (by simp) x) c
  apply Prod.ext <;> funext x v
  · simp [equations, exterior, h, Finset.mul_sum, mul_left_comm]
  · simp [equations, codiff, covariant, h, Finset.mul_sum, mul_left_comm, mul_sub]

private def fullRange (G : BallMetric d) (k : ℕ) : Submodule ℝ (DataPair d k) where
  carrier := {y | ∃ u, solves G y u ∧ normalZero G u}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, ?_, ?_⟩, ?_⟩
    · simp [tangentialZero]
    · apply Prod.ext <;> funext x v <;> simp [equations, exterior, codiff, covariant]
    · simp [normalZero]
  add_mem' := by
    rintro _ _ ⟨u, ⟨hu, tu, rfl⟩, nu⟩ ⟨w, ⟨hw, tw, rfl⟩, nw⟩
    refine ⟨u + w, ⟨hu.add hw, ?_, eq_add G hu hw⟩, ?_⟩
    · intro x hx v hv
      simp [tu x hx v hv, tw x hx v hv]
    · intro x hx v
      simp [nu x hx v, nw x hx v]
  smul_mem' := by
    rintro c _ ⟨u, ⟨hu, tu, rfl⟩, nu⟩
    refine ⟨c • u, ⟨contDiff_const.smul hu, ?_, eq_smul G hu c⟩, ?_⟩
    · intro x hx v hv
      simp [tu x hx v hv]
    · intro x hx v
      simp [nu x hx v]

private theorem separateData {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (y : E)
    (h : ∀ L : Module.Dual ℝ E, (∀ z ∈ S, L z = 0) → L y = 0) : y ∈ S := by
  let B := Module.Free.chooseBasis ℝ (E ⧸ S)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply B.repr.injective
  rw [map_zero]
  ext i
  exact h ((B.coord i).comp S.mkQ) (by
    intro z hz
    change B.coord i (Submodule.Quotient.mk z) = 0
    rw [(Submodule.Quotient.mk_eq_zero S).mpr hz, map_zero])

theorem OMA.solution : type_of% @OMA.S_mo_337663_c2.main := by
  intro d k G α β _ _ _ _ w hw uniq
  constructor
  · intro hn L hL
    rw [← hw.2.2]
    exact hL w hw.1 hw.2.1 hn
  · intro h
    have hy : data α β ∈ fullRange G k := by
      apply separateData
      intro L hL
      apply h L
      intro u hu tu nu
      exact hL _ ⟨u, ⟨hu, tu, rfl⟩, nu⟩
    obtain ⟨u, hu, nu⟩ := hy
    intro x hx v
    rw [← uniq u hu (show x ∈ disk d from hx.le)]
    exact nu x hx v
end
