import OMAStatements.S_mo_324387_c2

open OMA.S_mo_324387_c2

set_option maxHeartbeats 1200000 in

private theorem convertChart {F : Type} [Field F] (s t : F)
    (h2 : (2:F) ≠ 0) (hs : s ≠ 0) (ht : 3*t = 1-2*s) :
    chart (s^2-3*t^2) (2*t^3-s^2*t) 1 (1-4*s) s t := by
  have he (u z : F) (hz : z+s ≠ 0) :
      u^2 + ((z-s)/(z+s))^2 = (1:F)^2*(1+(1-4*s)*u^2*((z-s)/(z+s))^2) ↔
      u^2*(z^2+(1-2*s)*z+s^2) = z := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := u^2*_) (b := z)]
    have h4 : (4:F) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; ring
    conv_rhs => rw [← mul_eq_zero_iff_left (mul_ne_zero h4 hs)]
    field_simp
    constructor <;> intro h <;> linear_combination h
  have hw (z : F) :
      (z+t)^3 + (s^2-3*t^2)*(z+t) + (2*t^3-s^2*t) =
      z*(z^2+(1-2*s)*z+s^2) := by rw [← ht]; ring
  constructor
  · intro u v hu hv hn h
    let z := s*(1+v)/(1-v)
    have hm := sub_ne_zero.mpr (Ne.symm hv)
    have hp : 1+v ≠ 0 := by
      intro e
      apply hn
      linear_combination e
    have hz : z ≠ 0 := div_ne_zero (mul_ne_zero hs hp) hm
    have hzs : z+s ≠ 0 := by
      have e : z+s = 2*s/(1-v) := by unfold z; field_simp; ring
      rw [e]
      exact div_ne_zero (mul_ne_zero h2 hs) hm
    have ev : (z-s)/(z+s) = v := by
      apply (div_eq_iff hzs).mpr
      unfold z
      field_simp
      ring
    have e := (he u z hzs).mp (by rw [ev]; exact h)
    change ((z+t-t)/u)^2 = _ ∧ (z+t-t)/((z+t-t)/u) = u ∧
      (z+t-t-s)/(z+t-t+s) = v
    rw [add_sub_cancel_right, hw z]
    refine ⟨?_, by field_simp, ev⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hu)]
    linear_combination -z * e
  · intro x y hy hz hzs h
    generalize hx : x-t = z at *
    have ex : x = z+t := by linear_combination hx
    rw [ex, hw] at h
    rw [ex]
    dsimp only
    refine ⟨(he _ z hzs).mpr ?_, ?_, by field_simp⟩
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hy), h]
      ring
    · have hm : 1-(z-s)/(z+s) ≠ 0 := by
        have e : 1-(z-s)/(z+s) = 2*s/(z+s) := by field_simp; ring
        rw [e]
        exact div_ne_zero (mul_ne_zero h2 hs) hzs
      congr 1
      apply (div_eq_iff hm).mpr
      field_simp
      ring

theorem OMA.solution : type_of% @OMA.S_mo_324387_c2.main := by
  intro F inst fi de q r k
  constructor
  · intro a b c d h
    unfold search at h
    split at h
    · rename_i cond
      obtain ⟨hq,hr,hk,hd,hmin,h2⟩ := cond
      obtain ⟨⟨s,t⟩,hp,eq⟩ := Finset.mem_image.mp h
      obtain ⟨hs,hn,ht,ho⟩ := (Finset.mem_filter.mp hp).2
      dsimp only at hs hn ht ho
      simp only [coeff, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      refine ⟨hq,hr,ho,⟨⟨hk,hd⟩,?_⟩,h2,?_,rfl,hn,?_,s,t,?_⟩
      · intro i hi
        exact le_of_not_gt fun lt => hmin i (Finset.mem_Ico.mpr ⟨hi.1,lt⟩) hi.2
      · have e : 4*(s^2-3*t^2)^3 + 27*(2*t^3-s^2*t)^2 = -(s^4)*(1-4*s) := by
          linear_combination -s^4*(3*t+(1-2*s))*ht
        rw [e]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hs)) hn
      · intro e
        apply mul_ne_zero h2 (mul_ne_zero h2 hs)
        linear_combination -e
      · intro K i f
        have h2' := (map_ne_zero_iff f f.injective).mpr h2
        have ht' := congrArg f ht
        simp only [map_sub, map_mul, map_pow, map_one, map_ofNat] at ht' h2' ⊢
        exact convertChart _ _ h2' ((map_ne_zero_iff f f.injective).mpr hs) ht'
    · simp at h
  · intro s t hq hr hk h2 hs hn ht ho
    unfold search
    rw [if_pos ⟨hq,hr,hk.1.1,hk.1.2,fun i hi hd =>
      (Finset.mem_Ico.mp hi).2.not_ge (hk.2 (show i ∈ _ from ⟨(Finset.mem_Ico.mp hi).1,hd⟩)),h2⟩]
    exact Finset.mem_image.mpr ⟨(s,t), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hs,hn,ht,ho⟩,rfl⟩
