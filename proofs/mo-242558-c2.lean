import OMAStatements.S_mo_242558_c2

open Complex Filter Topology OMA.S_mo_242558_c2
namespace FermatProof
noncomputable section

private lemma root : ω^2 + ω + 1 = 0 := by
  have h : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  unfold ω
  linear_combination (Complex.I^2 / 4) * h + (3 / 4 : ℂ) * Complex.I_sq

private lemma cube : ω^3 = 1 := by
  linear_combination (ω - 1) * root

private lemma curve (x f g : ℂ) (h : Fermat x f g) : f^3 + g^3 = 1 := by
  obtain ⟨a,b,c,ha,hb,hc,hs,_⟩ := h
  have e := congrArg exp hs
  rw [exp_add, exp_add, ha, hb, hc, exp_zero] at e
  linear_combination e - (f+g)*f*g*root - (f+g)*g^2*cube

private lemma origin : Fermat 0 1 0 := by
  exact ⟨0,0,0,by simp,by simp,by simp,by simp,by simp [coord]⟩

private lemma translate {p : ℂ} (h : Fermat p 1 0) : Period p := by
  obtain ⟨a,b,c,ha,hb,hc,hs,hp⟩ := h
  simp only [mul_zero, add_zero] at ha hb hc
  intro x f g
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,ht,hx⟩
    refine ⟨u-a,v-b,w-c,by rw [exp_sub,ha,hu,div_one],
      by rw [exp_sub,hb,hv,div_one],by rw [exp_sub,hc,hw,div_one],?_,?_⟩
    · linear_combination ht - hs
    · unfold coord at *
      linear_combination hx - hp
  · rintro ⟨u,v,w,hu,hv,hw,ht,hx⟩
    refine ⟨u+a,v+b,w+c,by rw [exp_add,ha,hu,mul_one],
      by rw [exp_add,hb,hv,mul_one],by rw [exp_add,hc,hw,mul_one],?_,?_⟩
    · linear_combination ht + hs
    · unfold coord at *
      linear_combination hx + hp

def turn (n : ℤ) : ℂ := n * (2 * Real.pi * I)

private lemma calcShift (n m : ℤ) :
    coord (turn n) (turn m) (-(turn n + turn m)) = shift (n + 2*m) (3*n) := by
  have h : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hr : (↑(Real.sqrt 3) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have d : ↑(Real.pi / Real.sqrt 3) = (Real.pi : ℂ) * ↑(Real.sqrt 3) / 3 := by
    rw [ofReal_div]
    field_simp
    linear_combination -h
  unfold coord shift turn
  rw [d, show ω^2 = -ω-1 by linear_combination root]
  unfold ω
  push_cast
  linear_combination -(↑n + 2 * (m : ℂ)) * ↑Real.pi * ↑(Real.sqrt 3) / 3 * Complex.I_sq

private lemma periods (p : ℂ) : Period p ↔ ∃ n m : ℤ, p = shift (n + 2*m) (3*n) := by
  constructor
  · intro hp
    have e := (hp 0 1 0).mpr origin
    rw [zero_add] at e
    obtain ⟨a,b,c,ha,hb,_,hs,hx⟩ := e
    simp only [mul_zero, add_zero] at ha hb
    obtain ⟨n,rfl⟩ := exp_eq_one_iff.mp ha
    obtain ⟨m,rfl⟩ := exp_eq_one_iff.mp hb
    rw [show c = -(turn n + turn m) by unfold turn; linear_combination hs] at hx
    exact ⟨n,m,hx.symm.trans (calcShift n m)⟩
  · rintro ⟨n,m,rfl⟩
    apply translate
    have he (k : ℤ) : exp (turn k) = 1 := exp_eq_one_iff.mpr ⟨k,rfl⟩
    exact ⟨turn n,turn m,-(turn n + turn m), by simp [he], by simp [he],
      by simp [exp_neg,exp_add,he],by ring,calcShift n m⟩


private lemma grid (k l : ℤ) : Period (shift k l) ↔ ∃ n m : ℤ, k = n + 2*m ∧ l = 3*n := by
  rw [periods]
  constructor
  · rintro ⟨n,m,h⟩
    refine ⟨n,m,?_,?_⟩
    · have e := congrArg Complex.re h
      simp only [shift, add_re, I_re, mul_re, mul_im, intCast_re, intCast_im,
        ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at e
      exact_mod_cast mul_right_cancel₀ (by positivity : Real.pi / Real.sqrt 3 ≠ 0) e
    · have e := congrArg Complex.im h
      simp only [shift, add_im, I_im, mul_one, mul_re, mul_im, intCast_re, intCast_im,
        ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add] at e
      exact_mod_cast mul_right_cancel₀ (by positivity : Real.pi / 3 ≠ 0) e
  · rintro ⟨n,m,rfl,rfl⟩
    exact ⟨n,m,rfl⟩

private lemma logs (z : ℂ) : exp z = -1 ↔ ∃ j : ℤ, z = (2*(j : ℂ)+1) * Real.pi * I := by
  have h : exp z = -1 ↔ exp (z - Real.pi * I) = 1 := by
    rw [exp_sub,exp_pi_mul_I]
    rw [div_eq_iff (by norm_num : (-1 : ℂ) ≠ 0), one_mul]
  rw [h, exp_eq_one_iff]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j, by linear_combination hj⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j, by ring⟩

private lemma phi (j : ℤ) : Period (↑(Real.pi / Real.sqrt 3) -
      (2*(j : ℂ)+1) * Real.pi * I / 3) ↔ 3 ∣ (2*j+1) := by
  rw [show (↑(Real.pi / Real.sqrt 3) - (2*(j : ℂ)+1) * Real.pi * I / 3) =
      shift 1 (-(2*j+1)) by unfold shift; push_cast; ring, grid]
  constructor
  · rintro ⟨n,m,_,hn⟩
    exact ⟨-n,by omega⟩
  · rintro ⟨n,hn⟩
    exact ⟨-n, n-j + n,by omega,by omega⟩

private lemma locally {F : ℂ → ℂ} (h : ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt F 0 x) :
    ∀ᶠ x in 𝓝 (0 : ℂ), F x = F 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  have hd (x) (hx : x ∈ Metric.ball (0 : ℂ) r) : HasDerivAt F 0 x := hs hx
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with x hx
  apply (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℂ) (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    _ hx (Metric.mem_ball_self hr)
  intro y hy
  have he : HasFDerivAt F (0 : ℂ →L[ℂ] ℂ) y := by
    simpa using (hd y hy).hasFDerivAt
  exact he.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hy)

private lemma logDer {f g : ℂ → ℂ} {x u : ℂ}
    (hf : HasDerivAt f (-(g x)^2 / f x) x) (hg : HasDerivAt g (f x) x)
    (hn : f x ≠ 0) (hu : u^3 = 1) (hs : f x + u * g x ∈ slitPlane) :
    HasDerivAt (fun z => log (f z + u * g z)) (u - u^2 * (g x / f x)) x := by
  have e := slitPlane_ne_zero hs
  have hd := (hf.add (hg.const_mul u)).clog hs
  convert! hd using 1
  simp only [Pi.add_apply]
  field_simp
  linear_combination -((g x)^2) * hu

private lemma param (f g : ℂ → ℂ) (hf : f 0 = 1) (hg : g 0 = 0)
    (hd : ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt f (-(g x)^2 / f x) x ∧ HasDerivAt g (f x) x) :
    ∀ᶠ x in 𝓝 (0 : ℂ), Fermat x (f x) (g x) := by
  let L := fun (u z : ℂ) => log (f z + u * g z)
  have h0 := hd.self_of_nhds
  have hn := h0.1.continuousAt.eventually_ne (show f 0 ≠ 0 by simp [hf])
  have slit (u : ℂ) : ∀ᶠ x in 𝓝 (0 : ℂ), f x + u * g x ∈ slitPlane :=
    (h0.1.continuousAt.add (h0.2.continuousAt.const_mul u)).eventually
      (isOpen_slitPlane.eventually_mem (by simp [hf,hg]))
  have dif (u : ℂ) (hu : u^3 = 1) :
      ∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt (L u) (u - u^2 * (g x / f x)) x := by
    filter_upwards [hd, hn, slit u] with x hx hy hz
    exact logDer hx.1 hx.2 hy hu hz
  have da := dif 1 (by norm_num)
  have db := dif ω cube
  have dc := dif (ω^2) (by rw [pow_right_comm, cube, one_pow])
  have h4 : (ω^2)^2 = ω := by linear_combination ω * cube
  have sum := locally (F := fun z => L 1 z + L ω z + L (ω^2) z) (by
    filter_upwards [da,db,dc] with x ha hb hc
    convert! (ha.add hb).add hc using 1
    rw [h4]
    linear_combination (g x / f x - 1) * root)
  have pos := locally (F := fun z => coord (L 1 z) (L ω z) (L (ω^2) z) - z) (by
    filter_upwards [da,db,dc] with x ha hb hc
    convert! (((ha.add (hb.const_mul (ω^2))).add (hc.const_mul ω)).div_const 3).sub
      (hasDerivAt_id' x) using 1
    rw [h4]
    linear_combination (g x / f x / 3) * (root + ω * cube) - (2 / 3 : ℂ) * cube)
  filter_upwards [sum,pos,slit 1,slit ω,slit (ω^2)] with x hs hp h1 h2 h3
  refine ⟨L 1 x,L ω x,L (ω^2) x,?_,exp_log (slitPlane_ne_zero h2),
    exp_log (slitPlane_ne_zero h3),?_,?_⟩
  · simpa only [L,one_mul] using exp_log (slitPlane_ne_zero h1)
  · simpa [L,hf,hg] using hs
  · apply sub_eq_zero.mp
    simpa [L,hf,hg,coord] using hp

private def X (t : ℂ) : ℂ :=
  coord (log (1+t)) (log (1+ω*t)) (log (1+ω^2*t))

private lemma dX : ∀ᶠ t in 𝓝 (0 : ℂ), 1+t^3 ≠ 0 ∧
    HasStrictDerivAt X (1+t^3)⁻¹ t := by
  have slit (u : ℂ) : ∀ᶠ t in 𝓝 (0 : ℂ), 1+u*t ∈ slitPlane :=
    (show ContinuousAt (fun t : ℂ => 1+u*t) 0 by fun_prop).eventually
      (isOpen_slitPlane.eventually_mem (by simp))
  have hn := (show ContinuousAt (fun t : ℂ => 1+t^3) 0 by fun_prop).eventually_ne
    (show 1+(0 : ℂ)^3 ≠ 0 by norm_num)
  filter_upwards [hn,slit 1,slit ω,slit (ω^2)] with t ht h1 h2 h3
  change 1+t^3 ≠ 0 at ht
  refine ⟨ht,?_⟩
  have d (u : ℂ) (hu : u^3 = 1) (hs : 1+u*t ∈ slitPlane) :
      HasStrictDerivAt (fun z => log (1+u*z)) ((u-u^2*t+t^2)/(1+t^3)) t := by
    have hn' := slitPlane_ne_zero hs
    have he : (u-u^2*t+t^2)/(1+t^3) = u/(1+u*t) := by
      rw [div_eq_div_iff ht hn']
      linear_combination -(t^2) * hu
    rw [he]
    simpa using (((hasStrictDerivAt_id t).const_mul u).const_add 1).clog hs
  have a := d 1 (by norm_num) h1
  simp only [one_mul] at a
  have b := d ω cube h2
  have c := d (ω^2) (by rw [pow_right_comm,cube,one_pow]) h3
  convert! ((a.add (b.const_mul (ω^2))).add (c.const_mul ω)).div_const 3 using 1
  rw [show (ω^2)^2 = ω by linear_combination ω * cube]
  field_simp
  linear_combination (t - t^2) * root + (t * ω - 2) * cube

private lemma ratio : ∃ T : ℂ → ℂ, T 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt T (1+(T z)^3) z := by
  have h0 : X 0 = 0 := by simp [X,coord]
  obtain ⟨hn,hd⟩ := dX.self_of_nhds
  let T := HasStrictDerivAt.localInverse _ _ _ hd (inv_ne_zero hn)
  have hl : ∀ᶠ t in 𝓝 (0 : ℂ), T (X t) = t := hd.eventually_left_inverse _
  have hr : ∀ᶠ z in 𝓝 (X 0), X (T z) = z := hd.eventually_right_inverse _
  refine ⟨T, by simpa only [h0] using hl.self_of_nhds, ?_⟩
  have em := hd.map_nhds_eq (inv_ne_zero hn)
  rw [h0] at em hr
  have hr' := hr.eventually_nhds
  rw [← em] at hr' ⊢
  apply eventually_map.mpr
  filter_upwards [dX,hl,hl.eventually_nhds,eventually_map.mp hr'] with t ht hte htl htr
  have hc : ContinuousAt T (X t) := by
    unfold ContinuousAt
    rw [hte, ← ht.2.map_nhds_eq (inv_ne_zero ht.1), tendsto_map'_iff]
    exact tendsto_id.congr' (EventuallyEq.symm htl)
  have e := HasDerivAt.of_local_left_inverse hc
    (show HasDerivAt X (1+t^3)⁻¹ (T (X t)) by rw [hte]; exact ht.2.hasDerivAt)
    (inv_ne_zero ht.1) htr
  rw [hte, ← inv_inv (1+t^3)]
  exact e

private lemma initial : ∃ g, Branch 0 g ∧ g 0 = 0 ∧ deriv g 0 = 1 := by
  obtain ⟨T,h0,dt⟩ := ratio
  let f := fun z => exp (-log (1+(T z)^3) / 3)
  let g := fun z => T z * f z
  have hf : f 0 = 1 := by simp [f,h0]
  have hg : g 0 = 0 := by simp [g,h0]
  have hn (z) : f z ≠ 0 := exp_ne_zero _
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), 1+(T z)^3 ∈ slitPlane :=
    ((dt.self_of_nhds.continuousAt.pow 3).const_add 1).eventually
      (isOpen_slitPlane.eventually_mem (by simp [h0]))
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (-(g z)^2 / f z) z ∧ HasDerivAt g (f z) z := by
    filter_upwards [dt,hs] with z hz he
    have hn' := slitPlane_ne_zero he
    have df : HasDerivAt f (f z * (-(T z)^2)) z := by
      convert! ((((hz.fun_pow 3).const_add 1).clog he).neg.div_const 3).cexp using 1
      unfold f
      norm_num
      field_simp
    constructor
    · convert! df using 1
      unfold g
      have h := hn z
      field_simp
    · convert! hz.mul df using 1
      ring
  refine ⟨g,⟨f,?_⟩,hg,hd.self_of_nhds.2.deriv.trans hf⟩
  filter_upwards [hd,param f g hf hg hd] with z hz hp
  rw [zero_add]
  exact ⟨hp,hn z,hz⟩

private lemma branches (p : ℂ) : Period p ↔ ∀ x g, Branch (x+p) g ↔ Branch x g := by
  constructor
  · intro hp x g
    have h (z a b : ℂ) : Fermat (x+p+z) a b ↔ Fermat (x+z) a b := by
      rw [add_right_comm x p z]
      exact hp _ _ _
    simp only [Branch,h]
  · intro hp
    obtain ⟨g,hg,h0,hd⟩ := initial
    obtain ⟨f,hf⟩ := (hp 0 g).mpr hg
    obtain ⟨h,_,_,d⟩ := hf.self_of_nhds
    rw [zero_add,add_zero,← d.deriv,hd,h0] at h
    exact translate h

end
end FermatProof
open FermatProof

theorem OMA.solution : type_of% @OMA.S_mo_242558_c2.main :=
  ⟨param, curve, initial, branches, periods, grid, logs, phi⟩
