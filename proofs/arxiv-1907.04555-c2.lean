import OMAStatements.S_arxiv_1907_04555_c2
import Mathlib

namespace W04

open OMA.S_arxiv_1907_04555_c2

lemma anti (m k c : ℝ) (u v : ℝ → ℝ) (hm : 0 < m) (hc : 0 ≤ c)
    (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v ((- c * v t - k * u t) / m) t) :
    Antitone (energy m k u v) := by
  have hE : ∀ t, HasDerivAt (energy m k u v) (- c * v t ^ 2) t := by
    intro t
    have h1 := ((hv t).pow 2).const_mul m
    have h2 := ((hu t).pow 2).const_mul k
    have h3 := (h1.div_const 2).add (h2.div_const 2)
    have hf : energy m k u v = (fun x => m * (v ^ 2) x / 2) + fun x => k * (u ^ 2) x / 2 := by
      funext x; simp [energy]
    rw [hf]
    refine h3.congr_deriv ?_
    have hm' : m ≠ 0 := hm.ne'
    field_simp
    ring
  apply antitone_of_deriv_nonpos
  · intro t; exact (hE t).differentiableAt
  · intro t
    rw [(hE t).deriv]
    have := sq_nonneg (v t)
    nlinarith

end W04

open OMA.S_arxiv_1907_04555_c2 W04 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04555_c2.main := by
  intro m k α β f u₁ v₁ u₂ v₂ hm hk hα hβ hu₁ hv₁ hu₂ hv₂
  have hc : 0 ≤ α * m + β * k := by positivity
  refine ⟨?_, ?_⟩
  · rintro rfl
    apply anti m k _ u₁ v₁ hm hc hu₁
    intro t
    convert hv₁ t using 1
    simp only [Pi.zero_apply]
    ring
  · intro h0 h0'
    set w : ℝ → ℝ := fun t => u₁ t - u₂ t
    set z : ℝ → ℝ := fun t => v₁ t - v₂ t
    have hw : ∀ t, HasDerivAt w (z t) t := fun t => (hu₁ t).sub (hu₂ t)
    have hz : ∀ t, HasDerivAt z ((- (α * m + β * k) * z t - k * w t) / m) t := by
      intro t
      refine ((hv₁ t).sub (hv₂ t)).congr_deriv ?_
      have hm' : m ≠ 0 := hm.ne'
      field_simp
      ring
    have hA := anti m k _ w z hm hc hw hz
    intro t ht
    have hle := hA ht
    have e0 : energy m k w z 0 = 0 := by
      simp [energy, w, z, h0, h0']
    rw [e0] at hle
    unfold energy at hle
    have a1 := sq_nonneg (z t)
    have a2 := sq_nonneg (w t)
    have hz0 : z t ^ 2 = 0 := by nlinarith [mul_nonneg hm.le a1, mul_nonneg hk.le a2]
    have hw0 : w t ^ 2 = 0 := by nlinarith [mul_nonneg hm.le a1, mul_nonneg hk.le a2]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz0
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hw0
    simp only [w, z] at *
    constructor <;> linarith
