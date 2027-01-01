import OMAStatements.S_mo_251337_c2
import Mathlib

namespace MO251337Aux

open OMA.S_mo_251337_c2 Filter Topology

noncomputable def g (b r : ℝ) : ℝ := (1 + r ^ 2) ^ (-b)

lemma pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

lemma hg (b r : ℝ) : HasDerivAt (fun r => g b r) (-2 * b * r * g (b + 1) r) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have := h1.rpow_const (p := -b) (Or.inl (pos r).ne')
  unfold g
  convert this using 1
  rw [show -b - 1 = -(b + 1) by ring]
  rw [show -2 * b * r = 2 * r * -b by ring]

lemma hdg (b r : ℝ) : HasDerivAt (fun r => -2 * b * r * g (b + 1) r)
    (-2 * b * (g (b + 1) r - 2 * (b + 1) * r ^ 2 * g (b + 2) r)) r := by
  have h1 : HasDerivAt (fun r : ℝ => -2 * b * r) (-2 * b) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 * b)
  have h2 := hg (b + 1) r
  rw [show b + 1 + 1 = b + 2 by ring] at h2
  refine (h1.fun_mul h2).congr_deriv ?_
  ring

lemma deriv1 (c1 c2 b1 b2 : ℝ) : deriv (fun r => c1 * g b1 r + c2 * g b2 r) =
    fun r => c1 * (-2 * b1 * r * g (b1 + 1) r) + c2 * (-2 * b2 * r * g (b2 + 1) r) := by
  funext r
  exact (((hg b1 r).const_mul c1).add ((hg b2 r).const_mul c2)).deriv

lemma deriv2 (c1 c2 b1 b2 : ℝ) :
    deriv (fun r => c1 * (-2 * b1 * r * g (b1 + 1) r) + c2 * (-2 * b2 * r * g (b2 + 1) r)) =
    fun r => c1 * (-2 * b1 * (g (b1 + 1) r - 2 * (b1 + 1) * r ^ 2 * g (b1 + 2) r)) +
      c2 * (-2 * b2 * (g (b2 + 1) r - 2 * (b2 + 1) * r ^ 2 * g (b2 + 2) r)) := by
  funext r
  exact (((hdg b1 r).const_mul c1).add ((hdg b2 r).const_mul c2)).deriv

lemma sq_g (b r : ℝ) : r ^ 2 * g (b + 2) r = g (b + 1) r - g (b + 2) r := by
  unfold g
  have : (1 + r ^ 2) ^ (-(b + 1)) = (1 + r ^ 2) * (1 + r ^ 2) ^ (-(b + 2)) := by
    rw [show -(b + 1) = 1 + -(b + 2) by ring, Real.rpow_add (pos r), Real.rpow_one]
  rw [this]; ring

def Acoef (n b : ℝ) : ℝ := -2 * b * n + 4 * b * (b + 1)
def Bcoef (b : ℝ) : ℝ := 4 * b * (b + 1)

lemma radLap_comb (n c1 c2 b1 b2 r : ℝ) (hr : r ≠ 0) :
    radLap n (fun r => c1 * g b1 r + c2 * g b2 r) r =
      c1 * (Acoef n b1 * g (b1 + 1) r - Bcoef b1 * g (b1 + 2) r) +
      c2 * (Acoef n b2 * g (b2 + 1) r - Bcoef b2 * g (b2 + 2) r) := by
  unfold radLap
  rw [deriv1, deriv2]
  simp only
  have e1 := sq_g b1 r
  have e2 := sq_g b2 r
  unfold Acoef Bcoef
  have hq : (n - 1) / r * r = n - 1 := div_mul_cancel₀ _ hr
  linear_combination (-2 * c1 * b1 * g (b1 + 1) r - 2 * c2 * b2 * g (b2 + 1) r) * hq
    + (4 * c1 * b1 * (b1 + 1)) * e1 + (4 * c2 * b2 * (b2 + 1)) * e2

lemma radLap_congr (n : ℝ) {f h : ℝ → ℝ} {r : ℝ} (hfh : f =ᶠ[𝓝 r] h) :
    radLap n f r = radLap n h r := by
  unfold radLap
  rw [hfh.deriv_eq, hfh.deriv.deriv_eq]

end MO251337Aux

open MO251337Aux OMA.S_mo_251337_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_251337_c2.main := by
  intro n hn hn4 r hr
  set a : ℝ := ((n : ℝ) - 4) / 2 with ha
  have hu : (fun s : ℝ => (1 + s ^ 2) ^ (-(((n : ℝ) - 4) / 2))) =
      fun s => 1 * g a s + 0 * g a s := by
    funext s; simp [g, ha]
  rw [hu]
  have hev : radLap n (fun s => 1 * g a s + 0 * g a s) =ᶠ[𝓝 r]
      fun s => Acoef n a * g (a + 1) s + (-Bcoef a) * g (a + 2) s := by
    filter_upwards [eventually_ne_nhds hr.ne'] with s hs
    rw [radLap_comb _ _ _ _ _ _ hs]
    ring
  rw [radLap_congr n hev, radLap_comb _ _ _ _ _ _ hr.ne']
  have e4 : g (a + 2 + 2) r = (1 + r ^ 2) ^ (-(((n : ℝ) + 4) / 2)) := by
    unfold g; congr 1; rw [ha]; ring
  rw [show a + 1 + 1 = a + 2 by ring, show a + 1 + 2 = a + 2 + 1 by ring, e4]
  unfold Acoef Bcoef
  rw [ha]
  ring
