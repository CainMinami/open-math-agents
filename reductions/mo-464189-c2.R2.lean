import OMAStatements.S_mo_464189_c2
import Mathlib

/-! A local reciprocal Taylor test. The square root in the chart avoids
the real axis altogether. Boundary zeros may have arbitrary multiplicity. -/
-- Credit: @kumagi
namespace OMA.R_mo_464189_c2_R2
open Complex Metric Filter OMA.S_mo_464189_c2
open scoped ComplexConjugate Topology NNReal ENNReal


/-- A zero-free disk is detected by bounds on a single reciprocal germ. -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → f 0 ≠ 0 →
    ((∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) ↔
      ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ n : ℕ,
        ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w => (f w)⁻¹) 0‖ * r^n ≤ C)

lemma forward {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ * r^n ≤ C := by
  have mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, Real.norm_eq_abs, abs_of_pos hr] using hr'
  have lim := (Complex.hasSum_taylorSeries_on_ball hg mem).summable.tendsto_atTop_zero.norm
  obtain ⟨C,hC⟩ := lim.bddAbove_range
  refine ⟨C, fun n => ?_⟩
  have b := hC (Set.mem_range_self n)
  simpa only [sub_zero, norm_smul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_assoc, mul_comm, mul_left_comm] using b

lemma reciprocal_disk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 ≠ 0)
    (r : ℝ≥0) (hr : 0 < r) (hr' : (r : ℝ) < 1) (C : ℝ)
    (hc : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w => (f w)⁻¹) 0‖ *
      (r : ℝ)^n ≤ C) : ∀ z ∈ ball (0 : ℂ) (r : ℝ), f z ≠ 0 := by
  let g := fun w => (f w)⁻¹
  let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have rad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    rw [show ‖p n‖ = ‖a n‖ from FormalMultilinearSeries.ofScalars_norm ℂ a n]
    exact hc n
  have rp : (0 : ℝ≥0∞) < r := by exact_mod_cast hr
  have ap : AnalyticOnNhd ℂ p.sum (ball 0 (r : ℝ)) := by
    rw [← Metric.eball_coe]
    exact (p.hasFPowerSeriesOnBall (rp.trans_le rad)).analyticOnNhd.mono
      (eball_subset_eball rad)
  have af := hf.analyticOnNhd isOpen_ball
  have mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ev := (af 0 mem).continuousAt.eventually_ne h0
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds mem) ev)
  have dg : DifferentiableOn ℂ g (ball 0 δ) :=
    (hf.mono (fun _ h => (sub h).1)).inv (fun _ h => (sub h).2)
  have eq : (fun w => f w * p.sum w) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with w hw
    have e : p.sum w = g w := by
      change FormalMultilinearSeries.ofScalarsSum a w = _
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      simpa only [a,smul_eq_mul,sub_zero] using Complex.taylorSeries_eq_on_ball' hw dg
    rw [e]
    exact mul_inv_cancel₀ (sub hw).2
  have ap' : AnalyticOnNhd ℂ (fun w => f w * p.sum w) (ball 0 (r : ℝ)) :=
    (af.mono (ball_subset_ball hr'.le)).mul ap
  have all := ap'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_ball (mem_ball_self (show 0 < (r : ℝ) from hr)) eq
  intro z hz bad
  have a1 : f z * p.sum z = 1 := all hz
  simp [bad] at a1

theorem germ_test : H1 := by
  intro f hf h0
  constructor
  · exact fun h _ hr hr' => forward (hf.inv h) hr hr'
  intro h z hz
  obtain ⟨r,hz',hr⟩ := exists_between (mem_ball.mp hz)
  have pos := lt_of_le_of_lt dist_nonneg hz'
  obtain ⟨C,hC⟩ := h r pos hr
  exact reciprocal_disk f hf h0 ⟨r,pos.le⟩ pos hr C hC z (mem_ball.mpr hz')


lemma sqrt_right {u : ℂ} (hu : 0 < u.re) : Complex.sqrt (u^2) = u := by
  have a : (Complex.sqrt (u^2))^2 = u^2 := by simp [Complex.sqrt]
  have b : 0 ≤ (Complex.sqrt (u^2)).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e|e
  · exact e
  rw [e,neg_re] at b
  linarith

lemma upper_root {u : ℂ} (hu : 0 < u.im) :
    0 < (Complex.sqrt u).re ∧ 0 < (Complex.sqrt u).im := by
  have h : (Complex.sqrt u)^2 = u := by simp [Complex.sqrt]
  have p : 0 ≤ (Complex.sqrt u).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have b := congrArg Complex.im h
  rw [pow_two,mul_im] at b
  have m : 0 < (Complex.sqrt u).re * (Complex.sqrt u).im := by linarith
  exact (mul_pos_iff.mp m).resolve_right (fun t => p.not_gt t.1)

lemma den {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1-z ≠ 0 := by
  intro eq
  rw [← sub_eq_zero.mp eq] at hz
  simp [mem_ball] at hz

lemma cayley {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (2*I*(1+z)/(1-z)).im := by
  have l : ‖z‖ < 1 := by simpa [mem_ball] using hz
  have b : z.re*z.re + z.im*z.im < 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [div_im,← sub_div]
  apply div_pos _ (normSq_pos.mpr (den hz))
  simp only [mul_im,mul_re,add_im,add_re,sub_im,sub_re,one_re,one_im,I_im,I_re,
    re_ofNat,im_ofNat]
  linarith

lemma inside {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    let s := 1/2 + Complex.sqrt (2*I*(1+z)/(1-z))
    1/2 < s.re ∧ 0 < s.im := by
  obtain ⟨a,b⟩ := upper_root (cayley hz)
  simp [a,b]

lemma onto {s : ℂ} (hs : 1/2 < s.re) (ht : 0 < s.im) :
    ∃ z ∈ ball (0 : ℂ) 1, 1/2 + Complex.sqrt (2*I*(1+z)/(1-z)) = s ∧
      (1-‖z‖^2)*‖(s-1/2)^2+2*I‖^2 = 16*(s.re-1/2)*s.im := by
  let u := s-1/2
  have a : 0 < u.re := by simp [u]; linarith
  have b : 0 < u.im := by simpa [u]
  let w := u^2
  have c : 0 < w.im := by
    unfold w
    rw [pow_two,mul_im]
    positivity
  have cut : ‖w-2*I‖ < ‖w+2*I‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply]
    simp only [add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,re_ofNat,im_ofNat]
    linarith
  have ne : w+2*I ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt cut)
  let z := (w-2*I)/(w+2*I)
  have m : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [norm_div,div_lt_one (norm_pos_iff.mpr ne)]
    exact cut
  have e : 2*I*(1+z)/(1-z) = w := by
    apply (div_eq_iff (den m)).mpr
    unfold z
    field_simp
    ring
  refine ⟨z,m,?_,?_⟩
  · rw [e,show w = u^2 by rfl,sqrt_right a]
    unfold u
    ring
  change (1-‖(w-2*I)/(w+2*I)‖^2)*‖w+2*I‖^2 = _
  rw [norm_div,div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))]
  have wi : w.im = 2*(s.re-1/2)*s.im := by
    simp [w,u,pow_two,mul_im]
    ring
  rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply]
  simp only [add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,re_ofNat,im_ofNat,wi]
  ring

lemma chart_diff :
    DifferentiableOn ℂ (fun z => riemannZeta (1/2 + Complex.sqrt (2*I*(1+z)/(1-z))))
      (ball 0 1) := by
  intro z hz
  have slit := Complex.mem_slitPlane_iff.mpr (Or.inr (cayley hz).ne')
  have h : 1/2 + Complex.sqrt (2*I*(1+z)/(1-z)) ≠ 1 := by
    intro e
    have b := (inside hz).2
    rw [e,one_im] at b
    exact lt_irrefl _ b
  have d : DifferentiableAt ℂ (fun z => 2*I*(1+z)/(1-z)) z := by
    have ne := den hz
    fun_prop
  exact ((differentiableAt_riemannZeta h).comp z
    (differentiableAt_const _ |>.add ((Complex.differentiableAt_sqrt slit).comp z d))).differentiableWithinAt


lemma center :
    riemannZeta (1/2 + Complex.sqrt (2*I*(1+(0:ℂ))/(1-0))) ≠ 0 := by
  have e : (1+I)^2 = 2*I := by
    rw [add_sq,I_sq]
    ring
  apply riemannZeta_ne_zero_of_one_le_re
  rw [add_zero,sub_zero,mul_one,div_one,← e,sqrt_right (by simp)]
  norm_num

lemma reflect {s : ℂ} (hs : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - conj s) = 0 := by
  have a : 0 < (conj s).re := by simpa
  have b : 0 < (1-conj s).re := by simp; linarith
  have e : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj,hz,map_zero]
  rw [riemannZeta_def_of_ne_zero (by intro eq; simp [eq] at a)] at e
  have z := (div_eq_zero_iff.mp e).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos a)
  rw [riemannZeta_def_of_ne_zero (by intro eq; rw [eq,zero_re] at b; exact lt_irrefl _ b),
    completedRiemannZeta_one_sub,z,zero_div]

theorem quarter_iff :
    (type_of% @OMA.S_mo_464189_c2.main) ↔
      ∀ s : ℂ, 1/2 < s.re → 0 < s.im → riemannZeta s ≠ 0 := by
  constructor
  · intro h s a b hz
    have hi : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
    have lo : 0 < s.re := by linarith
    let z : ZerosAt s.im := ⟨s,lo,hi,rfl,hz⟩
    let w : ZerosAt s.im := ⟨1-conj s,by simp; linarith,by simp; linarith,
      by simp,reflect lo hi hz⟩
    have eq : s = 1-conj s := congrArg Subtype.val (h _ b z w)
    have e := congrArg Complex.re eq
    simp only [sub_re,one_re,conj_re] at e
    linarith
  intro h t ht z w
  have mid (u : ZerosAt t) : u.val.re = 1/2 := by
    obtain ⟨a,b,c,d⟩ := u.property
    rcases lt_trichotomy (u.val.re) (1/2) with l | e | r
    · exact (h _ (by simp; linarith : 1/2 < (1-conj u.val).re)
        (by simp [c,ht]) (reflect a b d)).elim
    · exact e
    exact (h _ r (c.symm ▸ ht) d).elim
  exact Subtype.ext (Complex.ext ((mid z).trans (mid w).symm)
    (z.property.2.2.1.trans w.property.2.2.1.symm))

theorem disk_iff :
    (type_of% @OMA.S_mo_464189_c2.main) ↔
    ∀ z ∈ ball (0 : ℂ) 1, riemannZeta (1/2 + Complex.sqrt (2*I*(1+z)/(1-z))) ≠ 0 := by
  rw [quarter_iff]
  constructor
  · exact fun h z hz => h _ (inside hz).1 (inside hz).2
  intro h s a b
  obtain ⟨z,hz,eq,_⟩ := onto a b
  rw [← eq]
  exact h z hz


/-- It suffices to test the countable sequence of radii 1-1/k.
Only the derivatives of the reciprocal germ at z=0 occur here. -/
def H2 : Prop :=
  let g := fun z : ℂ => (riemannZeta (1/2 + Complex.sqrt (2*I*(1+z)/(1-z))))⁻¹
  ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ n : ℕ,
    ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ * (1-1/(k : ℝ))^n ≤ C

lemma radii {r : ℝ} (hr : r < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ r < 1-1/(k : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  refine ⟨n+2,by omega,?_⟩
  have h : 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  push_cast
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_464189_c2.main := by
  intro h1 h2
  apply disk_iff.mpr
  apply (h1 _ chart_diff center).mpr
  intro r hr hr'
  obtain ⟨k,hk,b⟩ := radii hr'
  obtain ⟨C,hC⟩ := h2 k hk
  exact ⟨C,fun n => le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le b.le n) (norm_nonneg _)) (hC n)⟩

theorem necessary (h : type_of% @OMA.S_mo_464189_c2.main) : H2 := by
  intro k hk
  have a : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  exact (germ_test _ chart_diff center).mp (disk_iff.mp h) _
    (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < k)).mpr a))
    (sub_lt_self _ (by positivity))

theorem criterion : (type_of% @OMA.S_mo_464189_c2.main) ↔ H2 :=
  ⟨necessary,main germ_test⟩

/-- Any individual zero in the upper right quadrant gives a quantitative
obstruction. For every disk containing its preimage, the weighted
Taylor coefficients are unbounded, even after any fixed initial segment. -/
theorem obstruction {z : ℂ}
    (zero : riemannZeta (1/2 + Complex.sqrt (2*I*(1+z)/(1-z))) = 0)
    {r : ℝ} (small : ‖z‖ < r) (large : r < 1) (C : ℝ) (N : ℕ) :
    let g := fun w : ℂ => (riemannZeta (1/2 + Complex.sqrt (2*I*(1+w)/(1-w))))⁻¹
    ∃ n ≥ N, C < ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ * r^n := by
  intro g
  let a := fun n : ℕ => ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ * r^n
  have hr : 0 < r := (norm_nonneg _).trans_lt small
  obtain ⟨B,hB⟩ := (Set.finite_Iio N).image a |>.bddAbove
  by_contra! bad
  have bound (n : ℕ) : a n ≤ max B C := by
    rcases lt_or_ge n N with l|l
    · exact (hB ⟨n,l,rfl⟩).trans (le_max_left _ _)
    · exact (bad n l).trans (le_max_right _ _)
  exact reciprocal_disk _ chart_diff center ⟨r,hr.le⟩ hr large _ bound z
    (by rw [mem_ball,dist_zero_right]; exact small) zero

/-- A single radius bound rules out zeros in an explicit region in
the original coordinates, even if its constant is not effective. -/
theorem exclusion {r : ℝ} (hr : r < 1) (C : ℝ)
    (hc : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w : ℂ =>
      (riemannZeta (1/2 + Complex.sqrt (2*I*(1+w)/(1-w))))⁻¹) 0‖ * r^n ≤ C)
    (rp : 0 < r) {s : ℂ} (a : 1/2 < s.re) (b : 0 < s.im)
    (cut : (1-r^2)*‖(s-1/2)^2+2*I‖^2 < 16*(s.re-1/2)*s.im) :
    riemannZeta s ≠ 0 := by
  obtain ⟨z,_,eq,e⟩ := onto a b
  have small : ‖z‖ < r := by
    rw [← e] at cut
    have p := lt_of_mul_lt_mul_right cut (sq_nonneg _)
    nlinarith [norm_nonneg z]
  intro bad
  rw [← eq] at bad
  obtain ⟨n,_,hn⟩ := obstruction bad small hr C 0
  exact (hc n).not_gt hn

end OMA.R_mo_464189_c2_R2

