import OMAStatements.S_mo_98900_c2
import Mathlib

open HurwitzZeta

theorem OMA.solution : type_of% @OMA.S_mo_98900_c2.main := by
  refine ⟨?_, ?_⟩
  · intro a s hs hs'
    have h1 : ((1 - a : ℝ) : UnitAddCircle) = -(a : UnitAddCircle) := by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
    have e := hurwitzZetaEven_eq a (1 - s)
    have f := hurwitzZetaEven_one_sub a hs hs'
    rw [h1]
    linear_combination (-2 : ℂ) * e + 2 * f
  · intro s hs
    have hsum := Complex.summable_one_div_nat_cpow.mpr hs
    have hζ : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs]; exact hsum.hasSum
    have hE : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℂ) ^ s) (2 ^ (-s) * riemannZeta s) := by
      have hfun : (fun k : ℕ => 1 / ((2 * k : ℕ) : ℂ) ^ s) =
          fun k : ℕ => 2 ^ (-s) * (1 / (k : ℂ) ^ s) := by
        funext k
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, one_div, one_div, mul_inv,
          Complex.cpow_neg]
        norm_num
      rw [hfun]; exact hζ.mul_left _
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro x y h; simp only at h; omega
    have hOs : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s) :=
      hsum.comp_injective hinj
    have h2 := HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℂ) ^ s) hE hOs.hasSum
    have hb := hζ.unique h2
    have hO : HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s)
        (riemannZeta s - 2 ^ (-s) * riemannZeta s) := by
      convert hOs.hasSum using 1
      linear_combination hb
    let g : ℕ → ℂ := fun n => (Real.cos (2 * Real.pi * (1 / 2 : ℝ) * n) : ℂ) / (n : ℂ) ^ s
    have gE : HasSum (fun k => g (2 * k)) (2 ^ (-s) * riemannZeta s) := by
      have hfun : (fun k => g (2 * k)) = fun k : ℕ => 1 / ((2 * k : ℕ) : ℂ) ^ s := by
        funext k
        simp only [g]
        rw [show 2 * Real.pi * (1 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_nat_mul_two_pi]
        simp
      rw [hfun]; exact hE
    have gO : HasSum (fun k => g (2 * k + 1)) (-(riemannZeta s - 2 ^ (-s) * riemannZeta s)) := by
      have hfun : (fun k => g (2 * k + 1)) = fun k : ℕ => -(1 / ((2 * k + 1 : ℕ) : ℂ) ^ s) := by
        funext k
        simp only [g]
        rw [show 2 * Real.pi * (1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) +
          Real.pi by push_cast; ring, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
        simp [neg_div]
      rw [hfun]; exact hO.neg
    have hg := HasSum.even_add_odd gE gO
    have hc := (hasSum_nat_cosZeta (1 / 2 : ℝ) hs).unique hg
    rw [hc, sub_eq_add_neg (1 : ℂ) s, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    ring
