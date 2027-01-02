import OMAStatements.S_mo_490333_c2

/-!
Adapted from amtamaddon's proofs/mo-490333.lean, in particular the
square-root Schur function ff and its analytic and norm estimates.
For ff(z²), the Schur parameters alternate between 1/2 and 0.
End every truncation with +1 to match the boundary value at 1.
At -1 the last unpaired step in odd truncations forces the opposite sign.
-/

section
open Filter Set Polynomial
open scoped Topology

namespace MO490333C2

def d (n : ℕ) : ℕ := if n = 0 then 1 else 2

noncomputable def PQ : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 1)
  | n + 1 =>
    let r := PQ (n - 1)
    (C (1/2) * r.2 + X ^ d n * r.1, r.2 + C (1/2) * X ^ d n * r.1)

noncomputable def Bf (n : ℕ) (z : ℂ) : ℂ := (PQ n).1.eval z / (PQ n).2.eval z

noncomputable def ff (z : ℂ) : ℂ := 1 / ((z ^ 2 - z + 1) ^ (1 / 2 : ℂ) + 1 - z)

lemma key (a b : ℂ) :
    ‖b + (1/2) * a‖^2 - ‖(1/2) * b + a‖^2 = (3/4) * (‖b‖^2 - ‖a‖^2) := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma PQ_deg : ∀ n, (PQ n).1.natDegree ≤ n ∧ (PQ n).2.natDegree ≤ n
  | 0 => by simp [PQ]
  | n+1 => by
    obtain ⟨h1, h2⟩ := PQ_deg (n - 1)
    have hX : (X ^ d n * (PQ (n - 1)).1).natDegree ≤ n + 1 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow, d]; split <;> omega)
    rw [PQ]
    exact ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega)) hX,
      natDegree_add_le_of_degree_le (by omega)
        (by rw [mul_assoc]; exact (natDegree_C_mul_le _ _).trans hX)⟩

lemma PQ_inv (z : ℂ) (hz : ‖z‖ ≤ 1) : ∀ n, (PQ n).2.eval z ≠ 0 ∧
    ‖(PQ n).1.eval z‖ ≤ ‖(PQ n).2.eval z‖ ∧ (‖z‖ = 1 → ‖(PQ n).1.eval z‖ = ‖(PQ n).2.eval z‖)
  | 0 => by simp [PQ]
  | n+1 => by
    obtain ⟨hq, hle, heq⟩ := PQ_inv z hz (n - 1)
    simp only [PQ, eval_add, eval_mul, eval_pow, eval_C, eval_X, mul_assoc]
    have hs : ‖z ^ d n * (PQ (n - 1)).1.eval z‖ ≤ ‖(PQ (n - 1)).2.eval z‖ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans hle
    have he : ‖z‖ = 1 → ‖z ^ d n * (PQ (n - 1)).1.eval z‖ = ‖(PQ (n - 1)).2.eval z‖ := fun h => by
      rw [norm_mul, norm_pow, h, one_pow, one_mul, heq h]
    generalize z ^ d n * (PQ (n - 1)).1.eval z = s at *
    generalize (PQ (n - 1)).2.eval z = q at *
    have hk := key s q
    have h4 : ‖(1/2) * q + s‖ ≤ ‖q + (1/2) * s‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith [norm_nonneg s])
    refine ⟨fun h0 => hq ?_, h4, fun h => ?_⟩
    · rw [h0, norm_zero, norm_le_zero_iff] at h4
      linear_combination (4/3 : ℂ) * h0 - (2/3 : ℂ) * h4
    · rw [he h] at hk
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

lemma Bf_le (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖Bf n z‖ ≤ 1 :=
  (norm_div _ _).trans_le (div_le_one_of_le₀ (PQ_inv z hz n).2.1 (norm_nonneg _))

lemma strict (a : ℂ) (ha : ‖a‖ ≤ 1) : 1 + (1/2) * a ≠ 0 := fun h => by
  rw [show a = -2 by linear_combination 2 * h] at ha
  norm_num at ha

lemma Bf_step (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Bf (n+1) z = (1/2 + z ^ d n * Bf (n - 1) z) / (1 + (1/2) * (z ^ d n * Bf (n - 1) z)) := by
  have hq := (PQ_inv z hz (n - 1)).1
  simp only [Bf, PQ, eval_add, eval_mul, eval_pow, eval_C, eval_X, mul_assoc]
  field_simp

lemma Bf_one : ∀ n, Bf n 1 = 1
  | 0 => by simp [Bf, PQ]
  | n+1 => by rw [Bf_step n 1 (by simp), Bf_one (n - 1)]; norm_num

lemma Bf_neg : ∀ k, Bf (2*k+1) (-1) = -1
  | 0 => by rw [Bf_step 0 (-1) (by simp)]; norm_num [Bf, PQ, d]
  | k+1 => by
    rw [Bf_step _ _ (by simp), show 2*(k+1) - 1 = 2*k+1 by omega, Bf_neg k]
    norm_num [d]

lemma Bf_an (n : ℕ) : AnalyticAt ℂ (Bf n) 0 :=
  ((PQ n).1.differentiable.analyticAt 0).div ((PQ n).2.differentiable.analyticAt 0)
    (PQ_inv 0 (by simp) n).1

lemma sq_w (z : ℂ) : ((z ^ 2 - z + 1) ^ (1 / 2 : ℂ)) ^ 2 = z ^ 2 - z + 1 := by
  rw [one_div]; exact Complex.cpow_ofNat_inv_pow _ 2

lemma den_ne (z : ℂ) : (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) + 1 - z ≠ 0 := fun h => by
  have h2 := sq_w z
  rw [show (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) = z - 1 by linear_combination h] at h2
  rw [show z = 0 by linear_combination -h2] at h
  norm_num at h

lemma ff_quad (z : ℂ) : ff z * (1 + (1/2) * (z * ff z)) = 1/2 + z * ff z := by
  have hd := den_ne z
  have h2 := sq_w z
  unfold ff
  generalize (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) = w at *
  field_simp
  linear_combination -h2

lemma slit_disk (z : ℂ) (h : ‖z‖ < 1) : z ^ 2 - z + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have h2 := pow_lt_one₀ (norm_nonneg z) h two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  by_contra! hc
  simp [pow_two] at hc
  obtain ⟨h1, h3⟩ := hc
  have : z.im * (2 * z.re - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · rw [h0] at h1; nlinarith [sq_nonneg (z.re - 1/2)]
  · rw [show z.re = 1/2 by linarith] at h1 h2; nlinarith

lemma slit_near (z : ℂ) (h : ‖z - 1‖ < 1/4) : z ^ 2 - z + 1 ∈ Complex.slitPlane := by
  have : ‖(z - 1) + (z - 1) ^ 2‖ < 1 := (norm_add_le _ _).trans_lt
    (by rw [norm_pow]; nlinarith [norm_nonneg (z - 1)])
  convert Complex.mem_slitPlane_of_norm_lt_one this using 1
  ring

lemma ff_an (z : ℂ) (hz : z ^ 2 - z + 1 ∈ Complex.slitPlane) : AnalyticAt ℂ ff z :=
  analyticAt_const.div (by fun_prop (disch := assumption)) (den_ne z)

lemma ff_le (z : ℂ) (hz : ‖z‖ < 1) : ‖ff z‖ ≤ 1 := by
  by_contra! hc
  obtain ⟨y, hy, h : ‖ff y‖ = 1⟩ := (convex_ball (0:ℂ) 1).isPreconnected.intermediate_value
    (Metric.mem_ball_self one_pos) (mem_ball_zero_iff.2 hz)
    (fun y hy => (ff_an y (slit_disk y (mem_ball_zero_iff.1 hy))).continuousAt.norm.continuousWithinAt)
    (show (1:ℝ) ∈ Icc ‖ff 0‖ ‖ff z‖ from ⟨by norm_num [ff], hc.le⟩)
  have hk := key (y * ff y) 1
  rw [mul_one, norm_one, ← ff_quad, norm_mul (ff y), norm_mul y, h] at hk
  nlinarith [norm_nonneg y, mem_ball_zero_iff.1 hy]

lemma ff_unit (z : ℂ) (hz : ‖z‖ = 1) (hn : ‖z - 1‖ < 1/4) : ‖ff z‖ = 1 := by
  have hN : 7/8 ≤ ‖1 + (1/2) * (z * ff z)‖ := by
    have ht : z * ff z = (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) - 1 + z := by
      rw [ff, mul_one_div, div_eq_iff (den_ne z)]
      linear_combination -(sq_w z)
    have hw : 0 ≤ ((z ^ 2 - z + 1) ^ (1 / 2 : ℂ)).re := by
      rw [one_div, Complex.cpow_inv_two_re]; positivity
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (z - 1)).trans hn.le)).1
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [ht]
    generalize (z ^ 2 - z + 1) ^ (1 / 2 : ℂ) = w at *
    norm_num at h1 ⊢
    linarith
  have hk := key (z * ff z) 1
  rw [mul_one, norm_one, ← ff_quad, norm_mul (ff z), norm_mul z, hz, one_mul] at hk
  have : (‖ff z‖ ^ 2 - 1) * (‖1 + (1/2) * (z * ff z)‖ ^ 2 - 3/4) = 0 := by linear_combination -hk
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (by rcases mul_eq_zero.1 this with h | h <;> nlinarith)

noncomputable def F (z : ℂ) := ff (z ^ 2)

lemma F_an (z : ℂ) (hz : (z ^ 2) ^ 2 - z ^ 2 + 1 ∈ Complex.slitPlane) :
    AnalyticAt ℂ F z :=
  (ff_an _ hz).comp (f := (· ^ 2)) (by fun_prop)

lemma sq_lt (z : ℂ) (hz : ‖z‖ < 1) : ‖z ^ 2‖ < 1 :=
  norm_pow z 2 ▸ pow_lt_one₀ (norm_nonneg _) hz two_ne_zero

lemma diff_fact : ∀ n : ℕ, (n : ℕ∞) ≤ analyticOrderAt (F - Bf n) 0
  | 0 => zero_le
  | n+1 => by
    have hfa := F_an 0 (slit_disk _ (by simp))
    have hba := Bf_an (n - 1)
    have hd : ∀ z : ℂ, ‖z‖ < 1 →
        1 + (1/2) * (z ^ 2 * F z) ≠ 0 ∧ 1 + (1/2) * (z ^ d n * Bf (n - 1) z) ≠ 0 := fun z hz =>
      ⟨strict _ (by rw [norm_mul]; exact mul_le_one₀ (sq_lt z hz).le (norm_nonneg _) (ff_le _ (sq_lt z hz))),
        strict _ (by rw [norm_mul, norm_pow]; exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz.le) (norm_nonneg _) (Bf_le _ _ hz.le))⟩
    have e : F - Bf (n+1) =ᶠ[𝓝 0] (fun z => z ^ 2 * F z - z ^ d n * Bf (n - 1) z) *
        fun z => 3/4 / ((1 + (1/2) * (z ^ 2 * F z)) * (1 + (1/2) * (z ^ d n * Bf (n - 1) z))) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
      rw [mem_ball_zero_iff] at hz
      obtain ⟨d1, d2⟩ := hd z hz
      have eF : F z = (1/2 + z ^ 2 * F z) / (1 + (1/2) * (z ^ 2 * F z)) := (eq_div_iff d1).2 (ff_quad _)
      rw [Pi.sub_apply, Pi.mul_apply, Bf_step n z hz.le]
      generalize z ^ 2 * F z = t at *
      rw [eF, div_sub_div _ _ d1 d2]
      ring
    have h0 := hd 0 (by simp)
    rw [analyticOrderAt_congr e, analyticOrderAt_mul (by fun_prop)
      (by fun_prop (disch := exact mul_ne_zero h0.1 h0.2))]
    refine le_add_right ?_
    have ih := fun m (_ : m < n + 1) => diff_fact m
    obtain _ | m := n
    · rw [show (fun z => z ^ 2 * F z - z ^ d 0 * Bf (0 - 1) z) = id * fun z => z * F z - 1 from
        funext fun z => by simp [d, Bf, PQ]; ring,
        analyticOrderAt_mul analyticAt_id (by fun_prop), analyticOrderAt_id]
      exact le_self_add
    · rw [show (fun z => z ^ 2 * F z - z ^ d (m+1) * Bf (m+1-1) z) = id ^ 2 * (F - Bf m) from
        funext fun z => by simp [d]; ring,
        analyticOrderAt_mul (analyticAt_id.pow 2) (hfa.sub (Bf_an m)),
        analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]
      exact le_trans (le_of_eq (by push_cast; ring)) (add_le_add le_rfl (ih m (by omega)))

lemma taylor (n j : ℕ) (hj : j < n) : iteratedDeriv j (Bf n) 0 = iteratedDeriv j F 0 := by
  have hfa := F_an 0 (slit_disk _ (by simp))
  have h0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hfa.sub (Bf_an n))).mp
    (diff_fact n) j hj
  rw [iteratedDeriv_sub hfa.contDiffAt (Bf_an n).contDiffAt] at h0
  exact (sub_eq_zero.mp h0).symm

end MO490333C2

open MO490333C2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490333_c2.main) := by
  intro H
  have h := H F {z | ‖z ^ 2 - 1‖ < 1/4} 1 Bf (isOpen_lt (by fun_prop) continuous_const)
    (by norm_num) (by simp)
    (fun z hz => ⟨F_an z (slit_disk _ (sq_lt z hz)), ff_le _ (sq_lt z hz)⟩)
    (fun z hzV hz => ⟨(F_an z (slit_near _ hzV)).continuousAt.continuousWithinAt,
      ff_unit _ (by rw [norm_pow, hz, one_pow]) hzV⟩)
    (fun n => ⟨_, _, (PQ_deg n).1, (PQ_deg n).2, fun z hz => ⟨(PQ_inv z hz n).1, rfl⟩, fun z hz => by
      rw [Bf, norm_div, (PQ_inv z hz.le n).2.2 hz, div_self (norm_ne_zero_iff.2 (PQ_inv z hz.le n).1)]⟩)
    taylor (fun n => by norm_num [Bf_one, F, ff])
    {-1} isCompact_singleton (by simp) (by norm_num)
  have ht := (h.tendsto_at rfl).comp
    (tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2*k+1) tendsto_id)
  simp only [Function.comp_def, Bf_neg] at ht
  have h1 := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num [F, ff] at h1

end
