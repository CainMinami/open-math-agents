import OMAStatements.S_arxiv_2301_06318_c2
import Mathlib

namespace KC1Mott

open OMA.S_arxiv_2301_06318_c2

/-- `p y + y^{-p} ≥ p + 1` for `y > 0` (weighted AM-GM). -/
lemma amgm (p y : ℝ) (hp : 0 < p) (hy : 0 < y) : p + 1 ≤ p * y + y ^ (-p) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := p / (p + 1)) (w₂ := 1 / (p + 1))
    (p₁ := y) (p₂ := y ^ (-p)) (by positivity) (by positivity) hy.le (by positivity)
    (by field_simp)
  rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy] at h
  have e : p / (p + 1) + -p * (1 / (p + 1)) = 0 := by field_simp; ring
  rw [e, Real.rpow_zero] at h
  have hp1 : 0 < p + 1 := by linarith
  have : p / (p + 1) * y + 1 / (p + 1) * y ^ (-p) = (p * y + y ^ (-p)) / (p + 1) := by
    field_simp
  rw [this, le_div_iff₀ hp1] at h
  linarith

lemma pow_succ_eq (p B : ℝ) (hp : 0 < p) (hB : 0 < B) :
    ((p * B) ^ (1 / (p + 1))) ^ (p + 1) = p * B := by
  rw [← Real.rpow_mul (by positivity)]
  have : 1 / (p + 1) * (p + 1) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- `B s^{-p} = s / p` at `s = (p B)^{1/(p+1)}`. -/
lemma energy_at (p B : ℝ) (hp : 0 < p) (hB : 0 < B) :
    B * ((p * B) ^ (1 / (p + 1))) ^ (-p) = (p * B) ^ (1 / (p + 1)) / p := by
  have s0 : 0 < (p * B) ^ (1 / (p + 1)) := by positivity
  have e : -p = 1 - (p + 1) := by ring
  rw [e, Real.rpow_sub s0, Real.rpow_one, pow_succ_eq p B hp hB]
  field_simp

end KC1Mott

open OMA.S_arxiv_2301_06318_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06318_c2.main := by
  refine ⟨?_, ?_⟩
  · intro p B hp hB
    have s0 : 0 < (p * B) ^ (1 / (p + 1)) := by positivity
    have hmin : hopCost p B ((p * B) ^ (1 / (p + 1))) = (1 + 1 / p) * (p * B) ^ (1 / (p + 1)) := by
      unfold hopCost
      rw [KC1Mott.energy_at p B hp hB]
      ring
    refine ⟨?_, hmin⟩
    intro r hr
    set s := (p * B) ^ (1 / (p + 1)) with hs
    have hy : 0 < r / s := div_pos hr s0
    have hrs : r = s * (r / s) := by field_simp
    have k := KC1Mott.amgm p (r / s) hp hy
    have hE : B * s ^ (-p) = s / p := KC1Mott.energy_at p B hp hB
    have hcost : hopCost p B r = s / p * (p * (r / s) + (r / s) ^ (-p)) := by
      unfold hopCost
      conv_lhs => rw [hrs]
      rw [Real.mul_rpow s0.le hy.le]
      calc s * (r / s) + B * (s ^ (-p) * (r / s) ^ (-p))
          = s * (r / s) + (B * s ^ (-p)) * (r / s) ^ (-p) := by ring
        _ = s / p * (p * (r / s) + (r / s) ^ (-p)) := by rw [hE]; field_simp
    rw [hmin, hcost]
    have : 0 < s / p := div_pos s0 hp
    calc (1 + 1 / p) * s = s / p * (p + 1) := by field_simp
      _ ≤ s / p * (p * (r / s) + (r / s) ^ (-p)) := mul_le_mul_of_nonneg_left k this.le
  · intro d α b β hd hα hb hβ
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hα1 : 0 < α + 1 := by linarith
    have hp : 0 < (d : ℝ) / (α + 1) := div_pos hd' hα1
    rw [show (d : ℝ) / (α + 1) * (b * β) = ((d : ℝ) / (α + 1) * b) * β by ring,
      Real.mul_rpow (by positivity) hβ.le]
    have e : 1 / ((d : ℝ) / (α + 1) + 1) = (α + 1) / (α + 1 + d) := by
      field_simp
      ring
    rw [e]
    ring
