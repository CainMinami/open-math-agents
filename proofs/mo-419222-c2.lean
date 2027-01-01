import OMAStatements.S_mo_419222_c2

open Filter OMA.S_mo_419222_c2

theorem OMA.solution : type_of% @OMA.S_mo_419222_c2.main := by
  intro L h
  constructor
  · let f : ℕ → Bounded := fun n =>
      ⟨fun t => if ⌊t⌋₊ = n then 1 else 0, by
        apply memℓp_infty
        refine ⟨1, ?_⟩
        rintro _ ⟨t, rfl⟩
        simp only
        split <;> simp⟩
    have hz (n : ℕ) : L (f n) = 0 := by
      apply h.1
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ((↑(n + 1) : NNReal))] with t ht
      have hn : n + 1 ≤ ⌊t⌋₊ := Nat.le_floor ht
      exact (if_neg (show ⌊t⌋₊ ≠ n by omega)).symm
    have ho : L 1 = 1 := h.1 _ _ tendsto_const_nhds
    have hs : HasSum (fun n => L (f n)) 0 := by simp [hz]
    refine ⟨f, ?_, ?_, hs, fun he => zero_ne_one (hs.unique he |>.trans ho)⟩
    · intro t
      exact hasSum_ite_eq' (⌊t⌋₊) (1 : ℂ)
    · intro t
      change HasSum (fun n => ‖if ⌊t⌋₊ = n then (1 : ℂ) else 0‖) 1
      simpa [apply_ite norm] using (hasSum_ite_eq' (⌊t⌋₊) (1 : ℝ))
  · intro f g hg hb
    have hs : Summable f :=
      Summable.of_norm_bounded hg fun n => lp.norm_le_of_forall_le' _ (hb n)
    refine ⟨_, ?_, hs.hasSum.mapL L⟩
    intro t
    have hc : Continuous (fun x : Bounded => x t) :=
      (lp.lipschitzWith_one_eval _ t).continuous
    simpa only [HasSum, Function.comp_def, lp.coeFn_sum, Finset.sum_apply] using
      (hc.tendsto _).comp hs.hasSum
