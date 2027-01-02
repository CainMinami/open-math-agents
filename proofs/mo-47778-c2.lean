import OMAStatements.S_mo_47778_c2

open Set Filter Topology

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47778_c2.main) := by
  intro H
  obtain ⟨P,w,u,_,hw,hu,hn,⟨a,b,hab⟩,he,du,dw⟩ :=
    H (fun p => p.1 * p.2 ^ 2) (by fun_prop)
  have mu := monotone_of_deriv_nonneg (hu.differentiable one_ne_zero) du
  have mw (x : ℝ) : Monotone (fun y => w (x,y)) := by
    apply monotone_of_deriv_nonneg _ (dw x)
    exact (hw.differentiable one_ne_zero).comp (f := fun y : ℝ => (x,y)) (by fun_prop)
  have cw := hw.continuous
  have cu := hu.continuous
  let r := fun x => w (x,0) / u x
  have cr : Continuous r := by
    unfold r
    exact Continuous.div (by fun_prop) cu hn
  have e0 (x : ℝ) : u 0 = u x * P (r x) := by
    simpa [r] using he x 0
  have cross (x z : ℝ) (l : w (x,-1) < r z * u x) (h : r z * u x < w (x,1)) :
      ∃ t : ℝ, u (x*t^2) * u z = u 0 * u x := by
    have c : Continuous (fun y : ℝ => w (x,y)) := by fun_prop
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
      c.continuousOn (show r z * u x ∈ Icc _ _ from ⟨l.le,h.le⟩)
    change w (x,t) = _ at ht
    refine ⟨t, ?_⟩
    rw [he x t, ht, mul_div_cancel_right₀ _ (hn x), e0 z]
    ring
  obtain ⟨d,hd⟩ : ∃ d, u d ≠ u 0 := by
    by_cases h : u a = u 0
    · exact ⟨b, fun e => hab (h.trans e.symm)⟩
    exact ⟨a,h⟩
  let S := {x | u x = u d}
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change u x = u d at hx
    have ne : u x ≠ u 0 := fun h => hd (hx.symm.trans h)
    have gap (y : ℝ) (hy : y^2 = 1) : w (x,y) ≠ w (x,0) := by
      intro h
      apply ne
      have e := he x y
      rw [hy,mul_one,h] at e
      exact e.trans (e0 x).symm
    have rx : r x * u x = w (x,0) := div_mul_cancel₀ _ (hn x)
    have L : w (x,-1) < r x * u x := by
      rw [rx]
      exact lt_of_le_of_ne (mw x (by norm_num : (-1:ℝ) ≤ 0)) (gap _ (by norm_num))
    have R : r x * u x < w (x,1) := by
      rw [rx]
      exact lt_of_le_of_ne (mw x zero_le_one) (gap 1 (by norm_num)).symm
    have near (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) (h : f x < g x) :
        ∀ᶠ z in 𝓝 x, f z < g z :=
      (isOpen_lt cf cg).mem_nhds h
    filter_upwards [near (fun _ => w (x,-1)) (fun z => r z * u x) (by fun_prop) (by fun_prop) L,
      near (fun z => r z * u x) (fun _ => w (x,1)) (by fun_prop) (by fun_prop) R,
      near (fun z => w (z,-1)) (fun z => r x * u z) (by fun_prop) (by fun_prop) L,
      near (fun z => r x * u z) (fun z => w (z,1)) (by fun_prop) (by fun_prop) R,
      near (fun _ => 0) (fun z => x*z) (by fun_prop) (by fun_prop)
        (mul_self_pos.mpr (show x ≠ 0 from fun h => ne (congrArg u h))),
      near (fun _ => 0) (fun z => u x*u z) (by fun_prop) (by fun_prop)
        (mul_self_pos.mpr (hn x))] with z l₁ h₁ l₂ h₂ xz uz
    obtain ⟨t,et⟩ := cross x z l₁ h₁
    obtain ⟨s,es⟩ := cross z x l₂ h₂
    change u z = u d
    apply Eq.trans _ hx
    apply mul_left_cancel₀ (hn 0)
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h => ne (congrArg u h)) with X|X
    · have Z : z < 0 := by nlinarith
      have A := mu (mul_nonpos_of_nonpos_of_nonneg X.le (sq_nonneg t))
      have B := mu (mul_nonpos_of_nonpos_of_nonneg Z.le (sq_nonneg s))
      rcases lt_or_gt_of_ne (hn x) with U|U
      · have V : u z < 0 := by nlinarith
        nlinarith [mul_le_mul_of_nonpos_right A V.le, mul_le_mul_of_nonpos_right B U.le]
      · have V : 0 < u z := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right A V.le, mul_le_mul_of_nonneg_right B U.le]
    · have Z : 0 < z := by nlinarith
      have A := mu (mul_nonneg X.le (sq_nonneg t))
      have B := mu (mul_nonneg Z.le (sq_nonneg s))
      rcases lt_or_gt_of_ne (hn x) with U|U
      · have V : u z < 0 := by nlinarith
        nlinarith [mul_le_mul_of_nonpos_right A V.le, mul_le_mul_of_nonpos_right B U.le]
      · have V : 0 < u z := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right A V.le, mul_le_mul_of_nonneg_right B U.le]
  have cl : IsClopen S := ⟨isClosed_eq cu continuous_const, op⟩
  have h0 : (0:ℝ) ∈ S := by rw [cl.eq_univ ⟨d,rfl⟩]; trivial
  exact hd (Eq.symm h0)
