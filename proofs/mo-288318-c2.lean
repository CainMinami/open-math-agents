import OMAStatements.S_mo_288318_c2

open OMA.S_mo_288318_c2 Polynomial

private theorem extend_eq (p q : ℂ[X])
    (h : ∀ z : ℂ, z ≠ 0 → p.eval z = q.eval z) : p = q := by
  have he : X * p = X * q := by
    apply Polynomial.funext
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · simp [h z hz]
  exact mul_left_cancel₀ X_ne_zero he

private theorem unstable : ¬ Semistable 1 (some 0) := by
  rintro ⟨r, p, q, hr, ⟨glue, invp, _⟩, hn⟩
  have hp : p = C (p.eval 1) := by
    apply extend_eq
    intro z hz
    simpa using invp (Units.mk0 z hz) 1
  have hq : X ^ r * q = C (p.eval 1) := by
    apply extend_eq
    intro w hw
    have hg := glue w⁻¹ (inv_ne_zero hw)
    rw [inv_inv, hp, eval_C] at hg
    rw [eval_mul, eval_pow, eval_X, eval_C, hg, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hw, one_pow, one_mul]
  have hz := congrArg (Polynomial.eval (0 : ℂ)) hq
  simp [zero_pow (show r ≠ 0 by omega)] at hz
  change p.eval 0 ≠ 0 at hn
  apply hn
  rw [hp, eval_C, ← hz]

private theorem avoids : AvoidsZero (some 0) := by
  intro u hu
  let S : Set DualTotal := {(some 0, u)}
  have h₀ : ClosedInChart chart₀ S := by
    refine ⟨{C X, X - C (C u)}, ?_⟩
    intro z v
    simp [chart₀, S, sub_eq_zero]
  have h₁ : ClosedInChart chart₁ S := by
    refine ⟨{1}, ?_⟩
    intro w v
    by_cases hw : w = 0 <;> simp [chart₁, S, hw]
  apply Set.disjoint_left.mpr
  intro y hy hy0
  have he : y ∈ S := hy S h₀ h₁ (by
    rintro _ ⟨t, rfl⟩
    simp [S, dualAction])
  change y = (some 0, u) at he
  subst y
  exact hu hy0

private theorem meets : ¬ AvoidsZero none := by
  intro h
  refine Set.disjoint_left.mp (h 1 one_ne_zero) ?_ (show ((none, 0) : DualTotal) ∈ zeroSection from rfl)
  intro S _ h₁ hsub
  obtain ⟨E, hE⟩ := h₁
  suffices hs : chart₁ 0 0 ∈ S by simpa [chart₁] using hs
  rw [hE]
  intro F hF
  have he : F.map (evalRingHom (0 : ℂ)) = 0 := by
    apply extend_eq
    intro v hv
    have hvS : chart₁ 0 v ∈ S := by
      apply hsub
      refine ⟨(Units.mk0 v hv)⁻¹, ?_⟩
      simp [dualAction, chart₁]
    rw [eval_zero]
    exact (hE 0 v).mp hvS F hF
  rw [he, eval_zero]

theorem OMA.solution : type_of% @OMA.S_mo_288318_c2.main := by
  refine ⟨?_, ⟨unstable, avoids⟩, ⟨?_, meets⟩⟩
  · intro t w v
    by_cases hw : w = 0
    · simp [hw, chart₁, dualAction]
    · simp [chart₁, hw, t.ne_zero, dualAction, div_ne_zero hw t.ne_zero]
      <;> field_simp <;> simp
  · refine ⟨0, 1, 1, le_rfl, ?_, ?_⟩
    · simp [InvariantSection]
    · simp
