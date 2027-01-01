import OMAStatements.S_mo_110147_c2

open OMA.S_mo_110147_c2 MeasureTheory

private theorem formula (t : ℝ) (ht : 0 ≤ t) :
    density t = t^2*(1-t)/(2*(1+t)*(1+t^2)) := by
  have d := hasDerivAt_id' t
  have u := (((d.pow 2).const_add 1).div_const 4)
  have v := ((d.const_add 1).div_const 4)
  have w := (hasDerivAt_const t (1:ℝ)).div (u.const_mul 8) (by dsimp; positivity)
  have z := (hasDerivAt_const t (1:ℝ)).div (v.const_mul 8) (by dsimp; positivity)
  have k := (v.const_sub 1).sub z
  unfold density sweep
  dsimp only [p,q,r,arc]
  erw [u.deriv, w.deriv, v.deriv, k.deriv]
  simp only [Pi.pow_apply]
  field_simp
  <;> ring

private theorem series (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => layer n t) (density t) := by
  rw [formula t h.1]
  rcases h.2.eq_or_lt with e|e
  · subst t
    simp [layer]
  have ht := h.1
  have hp : t^4 < 1 := pow_lt_one₀ ht e (by decide)
  have hs := (hasSum_geometric_of_lt_one (by positivity) hp).mul_right (t^2*(1-t)^2/2)
  convert hs using 1 <;> try rfl
  · ext n
    unfold layer
    rw [pow_add, pow_mul]
    ring
  · have hn : 0 < 1-t^4 := by linarith
    field_simp
    <;> ring

private theorem moment (n : ℕ) :
    (∫ t in (0:ℝ)..1, layer n t) = term n := by
  have he : layer n = fun t => (t^(4*n+2) - 2*t^(4*n+3) + t^(4*n+4))/2 := by
    ext t
    unfold layer
    ring
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow]
  · unfold term
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    field_simp
    <;> ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem total : HasSum term (∫ t in (0:ℝ)..1, density t) := by
  rw [← funext moment]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (F := layer) layer
  · intro n
    exact (show Continuous (layer n) by unfold layer; fun_prop).aestronglyMeasurable
  · intro n
    apply Filter.Eventually.of_forall
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h := ht.1
    rw [Real.norm_of_nonneg (show 0 ≤ layer n t by unfold layer; positivity)]
  · apply Filter.Eventually.of_forall
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (series t ⟨ht.1.le, ht.2⟩).summable
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    apply ContinuousOn.congr (f := fun t : ℝ => t^2*(1-t)/(2*(1+t)*(1+t^2)))
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t ht
      have h := ht.1
      positivity
    · intro t ht
      exact (series t ht).tsum_eq.trans (formula t ht.1)
  · apply Filter.Eventually.of_forall
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact series t ⟨ht.1.le, ht.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_110147_c2.main := by
  refine ⟨?_, ?_, ?_, series, moment, total⟩
  · intro a b ha ha' hb hb'
    constructor
    · intro h
      exact ⟨⟨by nlinarith, ha'⟩, (eq_div_iff (by positivity)).2 (by nlinarith)⟩
    · rintro ⟨_, rfl⟩
      field_simp
      <;> ring
  · intro a ha x y
    have h : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
    have hd : deriv (cut x y) a = 4*a*y-1 := by
      unfold cut
      erw [((((((hasDerivAt_id' a).pow 2).const_mul 2).mul_const y).const_add x).sub
        (hasDerivAt_id' a)).deriv]
      ring
    rw [hd]
    unfold cut arc
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨e,f⟩
      constructor
      · nlinarith [congrArg (fun s : ℝ => a*s) f]
      · field_simp
        <;> nlinarith
    · rintro ⟨rfl,rfl⟩
      constructor <;> field_simp <;> ring
  · norm_num [p,q,r,arc]
