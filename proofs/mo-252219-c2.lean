import OMAStatements.S_mo_252219_c2
import Mathlib

open OMA.S_mo_252219_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_252219_c2.main := by
  intro m g hg
  refine ⟨fun φ₁ φ₂ h => ?_, fun φ hφ => hφ.comp contDiff_fst, ?_, fun ψ hψ => ?_⟩
  · funext x
    have := congrFun h (x, 0)
    simpa using this
  · set e : Coord g := EuclideanSpace.single ⟨0, hg⟩ 1
    have he : e ≠ 0 := by
      intro h
      have := congrArg (fun v : Coord g => v ⟨0, hg⟩) h
      simp [e] at this
    refine ⟨fun p => p.2 • e, contDiff_snd.smul contDiff_const, fun φ h => he ?_⟩
    have h0 := congrFun h (0, 0)
    have h1 := congrFun h (0, 1)
    simp only [Function.comp_apply, zero_smul, one_smul] at h0 h1
    rw [← h1, h0]
  · refine ⟨fun q => ψ (q.2.1, (1 - q.1) * q.2.2), ?_, fun p => by simp, fun p => by simp⟩
    refine hψ.comp ?_
    refine (contDiff_fst.comp contDiff_snd).prodMk ?_
    exact (contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd)
