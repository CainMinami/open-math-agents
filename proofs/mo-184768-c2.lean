import OMAStatements.S_mo_184768_c2

open Filter Topology OMA.S_mo_184768_c2

private theorem orders_mono {f g : C(ℝ, ℝ)} (e : ⇑f =ᶠ[𝓝 (0 : ℝ)] ⇑g) :
    orders f ⊆ orders g := by
  rintro h ⟨hi, c, hc, hb⟩
  refine ⟨hi, c, hc, ?_⟩
  filter_upwards [e, hb] with x hx hbound
  rwa [← hx, ← e.eq_of_nhds]

private theorem bounded_orders (f : C(ℝ, ℝ)) : BddAbove (orders f) :=
  ⟨1, fun _ hh => hh.1.2⟩

private theorem power_case (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ f : C(ℝ, ℝ), (∀ x : ℝ, f x = |x| ^ a) ∧ f 0 = 0 ∧ exponent f = a := by
  have ha0 := ha.1
  let f : C(ℝ, ℝ) := ⟨fun x => |x| ^ a,
    continuous_abs.rpow_const (fun _ => Or.inr ha0.le)⟩
  have hf (x : ℝ) : f x = |x| ^ a := rfl
  have hz : f 0 = 0 := by rw [hf, abs_zero, Real.zero_rpow ha0.ne']
  refine ⟨f, hf, hz, le_antisymm ?_ ?_⟩
  · have ha' : a ∈ orders f := by
      refine ⟨⟨ha0.le, ha.2⟩, 1, one_pos, Eventually.of_forall fun x => ?_⟩
      rw [hz, sub_zero, hf, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a), one_mul]
    apply csSup_le ⟨a, ha'⟩
    rintro h ⟨_, c, hc, hb⟩
    by_contra! hlt
    have hd : 0 < h - a := sub_pos.mpr hlt
    have cont : Continuous (fun x : ℝ => c * |x| ^ (h - a)) :=
      continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hd.le))
    have small : ∀ᶠ x in 𝓝 (0 : ℝ), c * |x| ^ (h - a) < 1 :=
      cont.continuousAt.eventually (gt_mem_nhds (by
        simp [Real.zero_rpow hd.ne']))
    obtain ⟨x, hx, hbound, hs⟩ := (eventually_mem_nhdsWithin.and
      ((hb.and small).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))).exists
    have hp : 0 < |x| := abs_pos.mpr (ne_of_gt (show 0 < x from hx))
    rw [hz, sub_zero, hf, abs_of_nonneg (Real.rpow_nonneg hp.le a)] at hbound
    have bad := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hp a)
    rw [mul_assoc, ← Real.rpow_add hp, sub_add_cancel, one_mul] at bad
    exact (not_lt_of_ge hbound) bad
  · apply le_csSup (bounded_orders f)
    refine ⟨⟨ha0.le, ha.2⟩, 1, one_pos, Eventually.of_forall fun x => ?_⟩
    rw [hz, sub_zero, hf, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a), one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_184768_c2.main := by
  refine ⟨?_, ?_, power_case, ?_⟩
  · intro f g e
    exact congrArg sSup (Set.Subset.antisymm (orders_mono e) (orders_mono e.symm))
  · intro f
    have hz : (0 : ℝ) ∈ orders f := by
      refine ⟨⟨le_rfl, zero_le_one⟩, 1, one_pos, ?_⟩
      have cont : Continuous (fun x => |f x - f 0|) := by fun_prop
      have ev : ∀ᶠ x in 𝓝 (0 : ℝ), |f x - f 0| < 1 :=
        cont.continuousAt.eventually (gt_mem_nhds (by simp))
      filter_upwards [ev] with x hx
      simpa using hx.le
    exact ⟨le_csSup (bounded_orders f) hz, csSup_le ⟨0, hz⟩ fun _ hh => hh.1.2⟩
  · rintro ⟨F, hF⟩
    obtain ⟨f, _, hf, ef⟩ := power_case 1 (by constructor <;> norm_num)
    obtain ⟨g, _, hg, eg⟩ := power_case (1/2) (by constructor <;> norm_num)
    rw [hF, hf] at ef
    rw [hF, hg] at eg
    linarith
