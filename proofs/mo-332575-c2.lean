import OMAStatements.S_mo_332575_c2
import Mathlib

namespace ReebHol
open OMA.S_mo_332575_c2 Filter Topology Set

private lemma mono {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a 1)) (hp : ∀ x ∈ Ioo a 1, 0 < deriv f x) :
    StrictMonoOn f (Ioo a 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo a 1) hf.continuousOn (by simpa [interior_Ioo] using hp)

private lemma exist {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a 1)) (hlim : Tendsto f (𝓝[<] 1) atTop) :
    ∃ φ, IsHolonomy f a φ := by
  have key : ∀ x ∈ Ioo a 1, ∃ y, y ∈ Ioo a 1 ∧ f y = f x + 1 := by
    intro x hx
    have h1 : ∀ᶠ z in 𝓝[<] (1:ℝ), f x + 1 ≤ f z := hlim.eventually_ge_atTop _
    have h2 : ∀ᶠ z in 𝓝[<] (1:ℝ), z ∈ Ioo x 1 := Ioo_mem_nhdsLT hx.2
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    have hsub : Icc x z ⊆ Ioo a 1 := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hz2.2⟩
    obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hz2.1.le (hf.continuousOn.mono hsub)
      (show f x + 1 ∈ Icc (f x) (f z) from ⟨by linarith, hz1⟩)
    exact ⟨y, hsub hy, hy'⟩
  choose! φ hφ using key
  refine ⟨fun x => if x = 1 then 1 else φ x, by simp, fun x hx => ?_⟩
  simpa [hx.2.ne] using hφ x hx

private lemma der {f φ : ℝ → ℝ} {a : ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a 1)) (hp : ∀ x ∈ Ioo a 1, 0 < deriv f x)
    (hφ : IsHolonomy f a φ) {x : ℝ} (hx : x ∈ Ioo a 1) :
    HasDerivAt φ (deriv f x / deriv f (φ x)) x := by
  obtain ⟨hy, he⟩ := hφ.2 x hx
  have hc : ContDiffAt ℝ 2 f (φ x) := hf.contDiffAt (isOpen_Ioo.mem_nhds hy)
  have hcx : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hs : HasStrictDerivAt f (deriv f (φ x)) (φ x) := hc.hasStrictDerivAt (by norm_num)
  have hne := (hp _ hy).ne'
  set ψ := hs.localInverse f _ _ hne with hψ
  have hd : HasDerivAt ψ (deriv f (φ x))⁻¹ (f (φ x)) := (hs.to_localInverse hne).hasDerivAt
  have hr : ∀ᶠ s in 𝓝 (f (φ x)), f (ψ s) = s := hs.eventually_right_inverse hne
  have hv : ψ (f (φ x)) = φ x := (hs.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hm : ∀ᶠ s in 𝓝 (f (φ x)), ψ s ∈ Ioo a 1 :=
    hd.continuousAt.eventually (by rw [hv]; exact isOpen_Ioo.mem_nhds hy)
  have ht : Tendsto (fun y => f y + 1) (𝓝 x) (𝓝 (f (φ x))) := by
    rw [he]; exact (hcx.continuousAt).add_const 1
  have hx' : HasDerivAt (fun y => f y + 1) (deriv f x) x :=
    ((hcx.differentiableAt (by norm_num)).hasDerivAt).add_const 1
  have hcomp : HasDerivAt (fun y => ψ (f y + 1)) ((deriv f (φ x))⁻¹ * deriv f x) x := by
    rw [he] at hd; exact hd.comp x hx'
  have hev : φ =ᶠ[𝓝 x] fun y => ψ (f y + 1) := by
    filter_upwards [ht.eventually hr, ht.eventually hm, isOpen_Ioo.mem_nhds hx] with y h1 h2 h3
    obtain ⟨h4, h5⟩ := hφ.2 y h3
    exact (mono hf hp).injOn h4 h2 (by rw [h5, h1])
  rw [div_eq_inv_mul]
  exact hcomp.congr_of_eventuallyEq hev

private lemma bet {f φ : ℝ → ℝ} {a : ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a 1)) (hp : ∀ x ∈ Ioo a 1, 0 < deriv f x)
    (hφ : IsHolonomy f a φ) {x : ℝ} (hx : x ∈ Ioo a 1) : φ x ∈ Ioo x 1 := by
  obtain ⟨hy, he⟩ := hφ.2 x hx
  exact ⟨((mono hf hp).lt_iff_lt hx hy).1 (by linarith), hy.2⟩

private lemma val {f φ : ℝ → ℝ} {a : ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a 1)) (hp : ∀ x ∈ Ioo a 1, 0 < deriv f x)
    (hφ : IsHolonomy f a φ) {x : ℝ} (hx : x ∈ Ioo a 1) :
    ∃ ξ ∈ Ioo x 1, deriv f x / deriv f (φ x) = Real.exp (deriv (fun x => 1 / deriv f x) ξ) := by
  have hb := bet hf hp hφ hx
  obtain ⟨hy, he⟩ := hφ.2 x hx
  have hsub : Icc x (φ x) ⊆ Ioo a 1 := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hdf : ∀ t ∈ Ioo a 1, HasDerivAt f (deriv f t) t := fun t ht =>
    ((hf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hdd : ∀ t ∈ Ioo a 1, DifferentiableAt ℝ (fun x => 1 / deriv f x) t := by
    intro t ht
    have h1 : ContDiffOn ℝ 1 (deriv f) (Ioo a 1) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1 (by simpa [one_add_one_eq_two] using hf)).2.2
    have h2 := (h1.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
    exact (differentiableAt_const _).div h2 (hp t ht).ne'
  have hlog : ∀ t ∈ Ioo a 1, HasDerivAt (fun t => Real.log (1 / deriv f t))
      (deriv (fun x => 1 / deriv f x) t / (1 / deriv f t)) t := fun t ht =>
    (hdd t ht).hasDerivAt.log (one_div_pos.2 (hp t ht)).ne'
  obtain ⟨ξ, hξ, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hb.1
    (hf.continuousOn.mono hsub) (fun t ht => hdf t (hsub (Ioo_subset_Icc_self ht)))
    (fun t => Real.log (1 / deriv f t)) (fun t => deriv (fun x => 1 / deriv f x) t / (1 / deriv f t))
    (fun t ht => (hlog t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hlog t (hsub (Ioo_subset_Icc_self ht)))
  refine ⟨ξ, ⟨hξ.1, hξ.2.trans hb.2⟩, ?_⟩
  have h0 := hp ξ (hsub (Ioo_subset_Icc_self hξ))
  have hx0 := hp x hx
  have hy0 := hp _ hy
  have h' : Real.log (deriv f x) - Real.log (deriv f (φ x)) = deriv (fun x => 1 / deriv f x) ξ := by
    have e1 : f (φ x) - f x = 1 := by linarith
    simp only [e1, one_mul, one_div, Real.log_inv, div_inv_eq_mul] at h
    have := mul_right_cancel₀ h0.ne' h
    simp only [one_div]; linarith
  rw [← h', Real.exp_sub, Real.exp_log hx0, Real.exp_log hy0]

private lemma gen {f φ : ℝ → ℝ} {a L : ℝ} (ha : a < 1) (hf : ContDiffOn ℝ 2 f (Ioo a 1))
    (hp : ∀ x ∈ Ioo a 1, 0 < deriv f x)
    (hL : Tendsto (deriv fun x => 1 / deriv f x) (𝓝[<] 1) (𝓝 L)) (hφ : IsHolonomy f a φ) :
    HasDerivWithinAt φ (Real.exp L) (Iic 1) 1 := by
  have hmem : Ioo a 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT ha
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo a 1)
    (fun x hx => (der hf hp hφ hx).differentiableAt.differentiableWithinAt) ?_ hmem ?_
  · rw [ContinuousWithinAt, hφ.1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := id) (h := fun _ => 1)
      (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using (bet hf hp hφ hx).1.le
    · filter_upwards [self_mem_nhdsWithin] with x hx using (bet hf hp hφ hx).2.le
  · choose! ξ hξ hξ' using fun x (hx : x ∈ Ioo a 1) => val hf hp hφ hx
    have h1 : Tendsto ξ (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := id) (h := fun _ => 1)
          (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_
        · filter_upwards [hmem] with x hx using (hξ x hx).1.le
        · filter_upwards [hmem] with x hx using (hξ x hx).2.le
      · filter_upwards [hmem] with x hx using (hξ x hx).2
    refine ((Real.continuous_exp.tendsto L).comp (hL.comp h1)).congr' ?_
    filter_upwards [hmem] with x hx
    rw [(der hf hp hφ hx).deriv, hξ' x hx]; rfl

private lemma iff {φ : ℝ → ℝ} {L : ℝ} (h : HasDerivWithinAt φ (Real.exp L) (Iic 1) 1) :
    HasDerivWithinAt φ 1 (Iic 1) 1 ↔ L = 0 := by
  constructor
  · intro h1
    have := (uniqueDiffWithinAt_Iic (1:ℝ)).eq_deriv _ h h1
    exact Real.exp_eq_one_iff L |>.1 this
  · rintro rfl; simpa using h

private lemma ex_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv (fun x => -Real.log (1 - x ^ 2)) x = 2 * x / (1 - x ^ 2) := by
  have h : (1 - x ^ 2) ≠ 0 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  refine (h1.log h).neg.deriv.trans ?_; ring

private lemma ex_lim : Tendsto (deriv fun x => 1 / deriv (fun x => -Real.log (1 - x ^ 2)) x) (𝓝[<] 1) (𝓝 (-1)) := by
  have hc : ContinuousAt (fun x : ℝ => -(1 / (2 * x ^ 2)) - 1 / 2) 1 := by
    refine ContinuousAt.sub (ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))) (by fun_prop)
  have ht : Tendsto (fun x : ℝ => -(1 / (2 * x ^ 2)) - 1 / 2) (𝓝[<] 1) (𝓝 (-1)) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    norm_num at this ⊢; exact this
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  have hev : (fun x => 1 / deriv (fun x => -Real.log (1 - x ^ 2)) x) =ᶠ[𝓝 x] fun x => (1 - x ^ 2) / (2 * x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [ex_deriv hy, one_div_div]
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have hx0 := hx.1.ne'
  rw [hev.deriv_eq]; refine Eq.trans ?_ (h1.div h2 (by positivity)).deriv.symm
  field_simp; ring

private lemma ex_top : Tendsto (fun x : ℝ => -Real.log (1 - x ^ 2)) (𝓝[<] 1) atTop := by
  refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun x : ℝ => 1 - x ^ 2 := by fun_prop
    have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    show 0 < 1 - x ^ 2
    nlinarith [hx.1, hx.2]

end ReebHol

open OMA.S_mo_332575_c2 ReebHol Set in
theorem OMA.solution : type_of% @OMA.S_mo_332575_c2.main := by
  refine ⟨fun f a L ha hf hp ht hL => ⟨exist hf ht, fun φ ψ h1 h2 x hx => ?_, fun φ hφ =>
    ⟨gen ha hf hp hL hφ, ReebHol.iff (gen ha hf hp hL hφ)⟩⟩, ?_⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | h
    · rw [h1.1, h2.1]
    · have a1 := h1.2 x ⟨hx.1, h⟩
      have a2 := h2.2 x ⟨hx.1, h⟩
      exact (mono hf hp).injOn a1.1 a2.1 (by rw [a1.2, a2.2])
  · have hf : ContDiffOn ℝ 2 (fun x : ℝ => -Real.log (1 - x ^ 2)) (Ioo 0 1) := by
      refine (ContDiffOn.log (by fun_prop) ?_).neg
      intro x hx; nlinarith [hx.1, hx.2]
    have hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < deriv (fun x : ℝ => -Real.log (1 - x ^ 2)) x := by
      intro x hx
      rw [ex_deriv hx]
      have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have := hx.1
      positivity
    obtain ⟨φ, hφ⟩ := exist hf ex_top
    have h := gen zero_lt_one hf hp ex_lim hφ
    exact ⟨φ, hφ, h, fun h1 => by have := (ReebHol.iff h).1 h1; norm_num at this⟩
