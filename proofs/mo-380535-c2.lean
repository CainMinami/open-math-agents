import OMAStatements.S_mo_380535_c2

open OMA.S_mo_380535_c2 Filter
open scoped ContDiff Topology

namespace TranslationObstruction

variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra K ℂ] {n : ℕ}

/-- On a half-space, sum along a ray pointing out of the support.
The sum is locally finite, even if the section grows arbitrarily fast. -/
private theorem difference (f : sections K n) (a : Base n) (h : Base n → ℝ)
    (hc : Continuous h) (step : ∀ x, h (x + a) = h x - 1)
    (hz : ∀ x, h x ≤ 0 → f.val x = 0) :
    ∃ g : sections K n, f = g - translate a g := by
  let F (k : ℕ) (x : Base n) := f.val (x + k • a)
  have shift (k : ℕ) (x : Base n) : h (x + k • a) = h x - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc, step, ih, Nat.cast_succ]
      ring
  have tail (x : Base n) (N : ℕ) (hx : h x < N) :
      ∀ k ∉ Finset.range N, F k x = 0 := by
    intro k hk
    have hn : (N : ℝ) ≤ k := by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hk))
    apply hz
    rw [shift]
    exact sub_nonpos.mpr (hx.le.trans hn)
  let G (x : Base n) := ∑' k, F k x
  have smooth : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (h x)
    have hs : ContDiff ℝ ∞ (fun y => ∑ k ∈ Finset.range N, F k y) := by
      apply ContDiff.sum
      intro k _
      exact (show ContDiff ℝ ∞ f.val from f.property).comp
        (contDiff_id.add (contDiff_const (c := k • a)))
    apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt (gt_mem_nhds hN)] with y hy
    exact tsum_eq_sum (tail y N hy)
  refine ⟨⟨G, smooth⟩, Subtype.ext (funext fun x => ?_)⟩
  change f.val x = G x - G (x + a)
  obtain ⟨N, hN⟩ := exists_nat_gt (h x)
  have hs : Summable (fun k => F k x) := summable_of_ne_finset_zero (tail x N hN)
  have next (k : ℕ) : F (k + 1) x = F k (x + a) := by
    simp only [F, succ_nsmul, add_right_comm x (k • a) a, ← add_assoc]
  apply eq_sub_iff_add_eq.mpr
  unfold G
  exact (hs.tsum_eq_zero_add.trans (by simp only [next, F, zero_smul, add_zero])).symm

private theorem kills (B : LinearMap.BilinForm K (sections K n))
    (inv : ∀ (a : Base n) (f g : sections K n), B (translate a f) (translate a g) = B f g)
    (u : sections K n) (hu : ∀ a, translate a u = u) (f : sections K n) :
    B u f = 0 := by
  have aux (a : Base n) (g : sections K n) : B u (g - translate a g) = 0 := by
    have e := inv a u g
    rw [hu] at e
    rw [map_sub, e, sub_self]
  let r (x : Base n) := (x 0).re
  have hr : ContDiff ℝ ∞ r :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin (n + 1)))
  let p : sections K n := ⟨fun x => (Real.smoothTransition (r x) : ℂ) * f.val x,
    (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp hr)).mul
      (show ContDiff ℝ ∞ f.val from f.property)⟩
  have hp : ∀ x, r x ≤ 0 → p.val x = 0 := by
    intro x hx
    simp [p, Real.smoothTransition.zero_of_nonpos hx]
  have hq : ∀ x, 1 - r x ≤ 0 → (f - p).val x = 0 := by
    intro x hx
    change f.val x - (Real.smoothTransition (r x) : ℂ) * f.val x = 0
    simp [Real.smoothTransition.one_of_one_le (sub_nonpos.mp hx)]
  obtain ⟨g, hg⟩ := difference p (-1) r hr.continuous
    (by intro x; simp [r, sub_eq_add_neg]) hp
  obtain ⟨j, hj⟩ := difference (f - p) 1 (fun x => 1 - r x)
    (continuous_const.sub hr.continuous) (by intro x; simp [r]) hq
  calc
    B u f = B u (f - p) + B u p := by rw [← map_add, sub_add_cancel]
    _ = 0 := by rw [hj, hg, aux, aux, add_zero]

end TranslationObstruction

theorem OMA.solution : type_of% @OMA.S_mo_380535_c2.main := by
  intro K _ _ n
  rintro ⟨B, _, hB, inv⟩
  let u : sections K n := ⟨fun _ => 1, show ContDiff ℝ ∞ (fun _ : Base n => (1 : ℂ))
    from contDiff_const⟩
  have hu : u = 0 := hB.1 u (TranslationObstruction.kills B inv u (fun _ => rfl))
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg (fun v : sections K n => v.val 0) hu)
