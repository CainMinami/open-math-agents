import OMAStatements.S_mo_368982_c2

open OMA.S_mo_368982_c2
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_368982_c2.main := by
  intro n _ c u hu hc
  constructor
  · rintro ⟨hd, hb⟩
    have ha : ∀ x, ∃ p : Series n, HasFPowerSeriesAt u p x :=
      fun x => hu x (Set.mem_univ x)
    choose p hp using ha
    have he : constantTerm p = u := funext fun x => (hp x).coeff_zero _
    refine ⟨p, he.symm ▸ hc, ?_, ?_, ?_⟩
    · rw [he]
      intro x
      obtain ⟨r, h⟩ := hp x
      exact ⟨r, h.r_le, h.r_pos, fun _ hy => h.hasSum hy⟩
    · intro x
      have h := hd x
      rw [(hp x).fderiv_eq] at h
      exact h
    · intro m K a
      obtain ⟨C, h⟩ := hb m K a
      refine ⟨C, fun x => ?_⟩
      obtain ⟨r, hr⟩ := hp x
      have hx := h x
      rw [hr.iteratedFDeriv_eq_sum_of_completeSpace] at hx
      exact hx
  · rintro ⟨p, hg, hs, hd, hb⟩
    have hp : ∀ x, HasFPowerSeriesAt (constantTerm p) (p x) x := by
      intro x
      obtain ⟨r, hr, hpos, h⟩ := hs x
      exact ⟨r, hr, hpos, fun {_} hy => h _ hy⟩
    have ha : AnalyticOnNhd ℝ (constantTerm p) Set.univ :=
      fun x _ => ⟨p x, hp x⟩
    have he : u = constantTerm p := by
      apply hu.eq_of_eventuallyEq ha (z₀ := 0)
      unfold germ at hc hg
      filter_upwards [hc, hg] with x hx hy
      exact funext fun i => (hx i).unique (hy i)
    rw [he]
    constructor
    · intro x
      rw [(hp x).fderiv_eq]
      exact hd x
    · intro m K a
      obtain ⟨C, h⟩ := hb m K a
      refine ⟨C, fun x => ?_⟩
      obtain ⟨r, hr⟩ := hp x
      rw [hr.iteratedFDeriv_eq_sum_of_completeSpace]
      exact h x
