import OMAStatements.S_mo_253665_c2

open OMA.S_mo_253665_c2

theorem OMA.solution : type_of% @OMA.S_mo_253665_c2.main := by
  constructor
  · intro M N A B SA SB evA evB brA brB DA DB φ Φ F forms
      pairing sep d0 d1 a b s t ha hb x
    apply sep
    intro ω hω
    have h := d1 a b s t x (ha x) (hb x) ω hω
    have ht := d0 a s x (ha x) _ (pairing ω hω t)
    have hs := d0 b t x (hb x) _ (pairing ω hω s)
    simp only [differential, ha, hb, Function.comp_def] at h ht hs
    rw [ht, hs] at h
    linarith only [h]
  · refine ⟨fun _ => 1, id, fun _ => 1, fun _ => 0, 0,
      contDiff_const, contDiff_id, contDiff_const, contDiff_const, rfl, rfl, ?_⟩
    simp [tangentBracket]
