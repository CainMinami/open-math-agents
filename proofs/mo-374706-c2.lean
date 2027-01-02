import OMAStatements.S_mo_374706_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374706_c2.main := by
  intro f
  constructor
  · intro h
    let g : ℝ →+* ℝ :=
      { toFun := fun x => (f x).re
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [Complex.ofReal_mul, map_mul, Complex.mul_re, h x, h y]; ring
        map_zero' := by simp
        map_add' := fun x y => by simp [map_add] }
    have hg : ∀ x : ℝ, (f x).re = x := fun x =>
      congrArg (fun φ : ℝ →+* ℝ => φ x) (Subsingleton.elim g (RingHom.id ℝ))
    have hr : ∀ x : ℝ, f x = x := fun x => Complex.ext (by simpa using hg x) (by simpa using h x)
    have hI : f Complex.I * f Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hI2 : (f Complex.I - Complex.I) * (f Complex.I + Complex.I) = 0 := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hI - this
    have hz : ∀ z : ℂ, f z = z.re + z.im * f Complex.I := by
      intro z
      conv_lhs => rw [← Complex.re_add_im z]
      rw [map_add, map_mul, hr, hr]
    rcases mul_eq_zero.1 hI2 with h1 | h1
    · left
      have : f Complex.I = Complex.I := sub_eq_zero.1 h1
      ext1 z
      rw [hz, this]
      simp [Complex.re_add_im]
    · right
      have : f Complex.I = -Complex.I := eq_neg_of_add_eq_zero_left h1
      ext1 z
      rw [hz, this]
      apply Complex.ext <;> simp
  · rintro (rfl | rfl) x <;> simp
