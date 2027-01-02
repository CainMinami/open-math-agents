import OMAStatements.S_mo_141603_c2
import Mathlib

namespace MO141603

open Metric Set Complex

/-- Bloch-Landau covering lemma: the image of a nonconstant entire function contains discs of every radius. -/
lemma bloch {h : ℂ → ℂ} (hd : Differentiable ℂ h) {z₀ : ℂ} (h0 : deriv h z₀ ≠ 0) (R : ℝ) :
    ∃ w, ball w R ⊆ range h := by
  have hd' : Differentiable ℂ (deriv h) := fun z =>
    ((hd.differentiableOn (s := univ)).deriv isOpen_univ).differentiableAt Filter.univ_mem
  have hA0 : 0 < ‖deriv h z₀‖ := norm_pos_iff.2 h0
  obtain ⟨ρ, hρ, hρR⟩ : ∃ ρ : ℝ, 0 < ρ ∧ R ≤ ρ * ‖deriv h z₀‖ / 48 := by
    refine ⟨(|R| + 1) * 48 / ‖deriv h z₀‖, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hA0.ne']
    linarith [le_abs_self R]
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall z₀ ρ).exists_isMaxOn
    ⟨z₀, mem_closedBall_self hρ.le⟩
    (f := fun z => (ρ - ‖z - z₀‖) * ‖deriv h z‖)
    ((continuous_const.sub (continuous_id.sub continuous_const).norm).mul
      hd'.continuous.norm).continuousOn
  have hM : ρ * ‖deriv h z₀‖ ≤ (ρ - ‖a - z₀‖) * ‖deriv h a‖ := by
    have := hmax (mem_closedBall_self hρ.le)
    simpa using this
  set A := ‖deriv h a‖ with hA
  have hMpos : 0 < (ρ - ‖a - z₀‖) * A := lt_of_lt_of_le (by positivity) hM
  have hApos : 0 < A := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, mul_zero] at hMpos
    exact lt_irrefl _ hMpos
  have hr : 0 < ρ - ‖a - z₀‖ := pos_of_mul_pos_left hMpos hApos.le
  obtain ⟨t, ht⟩ : ∃ t, t = (ρ - ‖a - z₀‖) / 2 := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; linarith
  have hb : ∀ z ∈ ball a t, ‖deriv h z‖ ≤ 2 * A := by
    intro z hz
    have hz' : ‖z - a‖ < t := by rwa [← dist_eq_norm]
    have h1 : ‖z - z₀‖ ≤ ‖z - a‖ + ‖a - z₀‖ := norm_sub_le_norm_sub_add_norm_sub z a z₀
    have h2 : z ∈ closedBall z₀ ρ := by rw [mem_closedBall, dist_eq_norm]; linarith
    have h3 : (ρ - ‖z - z₀‖) * ‖deriv h z‖ ≤ (ρ - ‖a - z₀‖) * A := hmax h2
    have h4 : t * ‖deriv h z‖ ≤ t * (2 * A) :=
      calc t * ‖deriv h z‖ ≤ (ρ - ‖z - z₀‖) * ‖deriv h z‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (ρ - ‖a - z₀‖) * A := h3
        _ = t * (2 * A) := by rw [ht]; ring
    exact le_of_mul_le_mul_left h4 htpos
  have hmaps : MapsTo (deriv h) (ball a t) (closedBall (deriv h a) (3 * A)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le (deriv h z) (deriv h a)
    linarith [hb z hz]
  obtain ⟨s, hs⟩ : ∃ s, s = t / 6 := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; linarith
  have hclose : ∀ z ∈ closedBall a s, ‖deriv h z - deriv h a‖ ≤ A / 2 := by
    intro z hz
    have hz1 : dist z a ≤ s := hz
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd'.differentiableOn hmaps
      (z := z) (by rw [mem_ball]; linarith)
    rw [dist_eq_norm] at h1
    refine h1.trans ?_
    calc 3 * A / t * dist z a ≤ 3 * A / t * s := mul_le_mul_of_nonneg_left hz1 (by positivity)
      _ = A / 2 := by rw [hs]; field_simp; norm_num
  have hlin : ∀ z ∈ closedBall a s, ‖(h z - deriv h a * z) - (h a - deriv h a * a)‖ ≤ A / 2 * ‖z - a‖ := by
    intro z hz
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ)
      (f := fun z => h z - deriv h a * z) (f' := fun z => deriv h z - deriv h a)
      (fun x _ => ?_) hclose (convex_closedBall a s) (mem_closedBall_self hspos.le) hz
    exact (((hd x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv h a))).congr_deriv
      (by simp)).hasDerivWithinAt
  have hsph : ∀ z ∈ sphere a s, A * s / 2 ≤ ‖h z - h a‖ := by
    intro z hz
    have hz1 : ‖z - a‖ = s := by rwa [← dist_eq_norm]
    have h1 := hlin z (sphere_subset_closedBall hz)
    have h2 : ‖deriv h a * (z - a)‖ = A * s := by rw [norm_mul, hz1]
    have h3 : deriv h a * (z - a) = (h z - h a) - ((h z - deriv h a * z) - (h a - deriv h a * a)) := by
      ring
    have h4 := norm_sub_le (h z - h a) ((h z - deriv h a * z) - (h a - deriv h a * a))
    rw [← h3, h2] at h4
    rw [hz1] at h1
    linarith
  have hfreq : ∃ᶠ z in nhds a, h z ≠ h a := by
    intro hev
    have hev' : h =ᶠ[nhds a] fun _ => h a := hev.mono fun z hz => not_not.1 hz
    have := hev'.deriv_eq
    rw [deriv_const] at this
    rw [hA, this, norm_zero] at hApos
    exact lt_irrefl _ hApos
  refine ⟨h a, fun w hw => ?_⟩
  have := DiffContOnCl.ball_subset_image_closedBall (hd.diffContOnCl) hspos hsph hfreq
    (ball_subset_ball (by
      refine hρR.trans ?_
      have : A * s / 2 / 2 = (ρ - ‖a - z₀‖) * A / 48 := by rw [hs, ht]; ring
      rw [this]; linarith) hw)
  obtain ⟨z, -, hz⟩ := this
  exact ⟨z, hz⟩

/-- A nowhere vanishing entire function has an entire logarithm. -/
lemma entire_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, exp (g z) = f z := by
  have hf' : Differentiable ℂ (deriv f) := fun z =>
    ((hf.differentiableOn (s := univ)).deriv isOpen_univ).differentiableAt Filter.univ_mem
  have hq : Differentiable ℂ (fun z => deriv f z / f z) := hf'.div hf h0
  obtain ⟨G, hG0, hG⟩ := hq.isExactOn_univ.with_val_at 0 (log (f 0))
  have hG' : ∀ z, HasDerivAt G (deriv f z / f z) z := fun z => hG z (mem_univ z)
  refine ⟨G, fun z => (hG' z).differentiableAt, fun z => ?_⟩
  have hc : ∀ z, HasDerivAt (fun z => exp (G z) / f z) 0 z := fun z => by
    refine ((hG' z).cexp.div (hf z).hasDerivAt (h0 z)).congr_deriv ?_
    rw [div_eq_zero_iff]; left
    have := h0 z
    field_simp
    ring
  have h1 : exp (G z) / f z = exp (G 0) / f 0 :=
    is_const_of_deriv_eq_zero (fun z => (hc z).differentiableAt) (fun z => (hc z).deriv) z 0
  rw [hG0, exp_log (h0 0), div_self (h0 0), div_eq_one_iff_eq (h0 z)] at h1
  exact h1

/-- Every disc of radius 3 contains a point where `cosh ^ 2` is a natural number. -/
lemma cosh_points (w : ℂ) : ∃ p ∈ ball w 3, ∃ n : ℕ, cosh p ^ 2 = n := by
  have ha := abs_nonneg w.re
  obtain ⟨X, ⟨hX1, hX2⟩, n, hn⟩ : ∃ X ∈ Icc |w.re| (|w.re| + 1), ∃ n : ℕ, Real.cosh X ^ 2 = n := by
    have hc : ContinuousOn (fun X => Real.cosh X ^ 2) (Icc |w.re| (|w.re| + 1)) :=
      (Real.continuous_cosh.pow 2).continuousOn
    have := intermediate_value_Icc (by linarith) hc
    have hup : (⌈Real.cosh |w.re| ^ 2⌉₊ : ℝ) ≤ Real.cosh (|w.re| + 1) ^ 2 := by
      have h1 := (Nat.ceil_lt_add_one (sq_nonneg (Real.cosh |w.re|))).le
      refine h1.trans ?_
      have h2 : 1 ≤ Real.sinh 1 := Real.self_le_sinh_iff.2 zero_le_one
      have h3 := Real.cosh_sq 1
      have h4 := Real.one_le_cosh |w.re|
      have h5 := Real.sinh_nonneg_iff.2 ha
      have h6 : Real.cosh |w.re| * Real.cosh 1 ≤ Real.cosh (|w.re| + 1) := by
        rw [Real.cosh_add]
        have : 0 ≤ Real.sinh |w.re| * Real.sinh 1 := by positivity
        linarith
      have h7 : (Real.cosh |w.re| * Real.cosh 1) ^ 2 ≤ Real.cosh (|w.re| + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h6 2
      have h8 : 2 * Real.cosh |w.re| ^ 2 ≤ (Real.cosh |w.re| * Real.cosh 1) ^ 2 := by
        rw [mul_pow, h3]
        have h10 : 1 ≤ Real.sinh 1 ^ 2 := one_le_pow₀ h2
        linarith [mul_le_mul_of_nonneg_left h10 (sq_nonneg (Real.cosh |w.re|))]
      have h9 : 1 ≤ Real.cosh |w.re| ^ 2 := one_le_pow₀ h4
      linarith
    obtain ⟨X, hX, h⟩ := this ⟨Nat.le_ceil _, hup⟩
    exact ⟨X, hX, _, h⟩
  obtain ⟨Y, hY1, hY2⟩ : ∃ Y : ℝ, |Y - w.re| ≤ 1 ∧ Real.cosh Y = Real.cosh X := by
    rcases le_total 0 w.re with h | h
    · rw [abs_of_nonneg h] at hX1 hX2
      exact ⟨X, by rw [abs_le]; constructor <;> linarith, rfl⟩
    · rw [abs_of_nonpos h] at hX1 hX2
      exact ⟨-X, by rw [abs_le]; constructor <;> linarith, Real.cosh_neg X⟩
  set m : ℤ := round (w.im / Real.pi)
  have hm : |m * Real.pi - w.im| ≤ Real.pi / 2 := by
    have h1 := abs_sub_round (w.im / Real.pi)
    have h2 : (m : ℝ) * Real.pi - w.im = -((w.im / Real.pi - m) * Real.pi) := by
      have := Real.pi_ne_zero
      field_simp
      ring
    rw [h2, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  refine ⟨Y + (m * Real.pi : ℝ) * I, ?_, n, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : ((Y : ℂ) + (m * Real.pi : ℝ) * I - w).re = Y - w.re := by simp
    have h2 : ((Y : ℂ) + (m * Real.pi : ℝ) * I - w).im = m * Real.pi - w.im := by simp
    rw [h1, h2]
    linarith [Real.pi_lt_d2]
  · rw [cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_sin, Real.sin_int_mul_pi, ofReal_zero, zero_mul,
      mul_zero, add_zero, mul_pow, ← ofReal_cos, ← ofReal_cosh, hY2]
    have h1 : Real.cos (m * Real.pi) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (m * Real.pi)
      rw [Real.sin_int_mul_pi] at this
      linarith
    rw [← ofReal_pow, ← ofReal_pow, h1, hn]
    simp

/-- Picard's little theorem for the values `0` and `1`. -/
lemma picard {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) (h1 : ∀ z, f z ≠ 1) :
    ∃ c, ∀ z, f z = c := by
  obtain ⟨L, hL, hLf⟩ := entire_log hf h0
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hF : Differentiable ℂ fun z => L z / (2 * Real.pi * I) := hL.div_const _
  have hFn : ∀ (z : ℂ) (n : ℕ), L z / (2 * Real.pi * I) ≠ n := by
    intro z n h
    apply h1 z
    rw [div_eq_iff h2pi] at h
    rw [← hLf, h]
    exact exp_nat_mul_two_pi_mul_I n
  obtain ⟨l₁, hl₁, hu⟩ := entire_log hF fun z => by simpa using hFn z 0
  obtain ⟨l₂, hl₂, hv⟩ := entire_log (hF.sub_const 1) fun z => by
    have := hFn z 1
    rw [Nat.cast_one] at this
    exact sub_ne_zero.2 this
  have hu' : ∀ z, exp (l₁ z / 2) ^ 2 = L z / (2 * Real.pi * I) := fun z => by
    rw [← hu z, ← exp_nat_mul]; congr 1; push_cast; ring
  have hv' : ∀ z, exp (l₂ z / 2) ^ 2 = L z / (2 * Real.pi * I) - 1 := fun z => by
    rw [← hv z, ← exp_nat_mul]; congr 1; push_cast; ring
  have hprod : ∀ z, (exp (l₁ z / 2) - exp (l₂ z / 2)) * (exp (l₁ z / 2) + exp (l₂ z / 2)) = 1 :=
    fun z => by linear_combination hu' z - hv' z
  obtain ⟨g, hg, hge⟩ := entire_log
    (f := fun z => exp (l₁ z / 2) - exp (l₂ z / 2))
    ((hl₁.div_const 2).cexp.sub (hl₂.div_const 2).cexp)
    fun z h => by have := hprod z; rw [h, zero_mul] at this; exact zero_ne_one this
  have hcosh : ∀ z, L z / (2 * Real.pi * I) = cosh (g z) ^ 2 := by
    intro z
    have h3 : exp (-g z) = exp (l₁ z / 2) + exp (l₂ z / 2) := by
      rw [exp_neg, hge, inv_eq_of_mul_eq_one_right (hprod z)]
    have h4 : cosh (g z) = exp (l₁ z / 2) := by
      rw [cosh, h3, hge]; ring
    rw [h4, hu']
  have hg0 : ∀ z, deriv g z = 0 := by
    intro z
    by_contra hz
    obtain ⟨w, hw⟩ := bloch hg hz 3
    obtain ⟨p, hp, n, hn⟩ := cosh_points w
    obtain ⟨y, rfl⟩ := hw hp
    exact hFn y n ((hcosh y).trans hn)
  refine ⟨f 0, fun z => ?_⟩
  have h5 : g z = g 0 := is_const_of_deriv_eq_zero hg hg0 z 0
  have h6 : L z / (2 * Real.pi * I) = L 0 / (2 * Real.pi * I) := by rw [hcosh, hcosh, h5]
  rw [← hLf, ← hLf, (div_left_inj' h2pi).1 h6]

/-- Fatou: an entire function which is not affine has a fixed point of its second iterate. -/
lemma fatou {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hna : ¬ ∃ a b : ℂ, ∀ z, f z = a * z + b) :
    ∃ z, f (f z) = z := by
  by_contra! hno
  have hfix : ∀ z, f z ≠ z := fun z h => hno z (by rw [h, h])
  have hfix' : ∀ z, f z - z ≠ 0 := fun z => sub_ne_zero.2 (hfix z)
  have hf' : Differentiable ℂ (deriv f) := fun z =>
    ((hf.differentiableOn (s := univ)).deriv isOpen_univ).differentiableAt Filter.univ_mem
  obtain ⟨c, hc⟩ := picard (f := fun z => (f (f z) - z) / (f z - z))
    (((hf.comp hf).sub differentiable_id).div (hf.sub differentiable_id) hfix')
    (fun z => div_ne_zero (sub_ne_zero.2 (hno z)) (hfix' z))
    (fun z h => hfix (f z) (by
      rw [div_eq_one_iff_eq (hfix' z)] at h
      linear_combination h))
  have hc0 : c ≠ 0 := by
    rw [← hc 0]; exact div_ne_zero (sub_ne_zero.2 (hno 0)) (hfix' 0)
  have hc1 : 1 - c ≠ 0 := by
    intro h
    have h2 := hc 0
    rw [div_eq_iff (hfix' 0)] at h2
    exact hfix (f 0) (by linear_combination h2 - (f 0 - 0) * h)
  have hff : ∀ z, f (f z) = c * f z + (1 - c) * z := by
    intro z
    have h2 := hc z
    rw [div_eq_iff (hfix' z)] at h2
    linear_combination h2
  have hd : ∀ z, deriv f z * (deriv f (f z) - c) = 1 - c := by
    intro z
    have h1 : HasDerivAt (fun z => f (f z)) (deriv f (f z) * deriv f z) z :=
      (hf (f z)).hasDerivAt.comp z (hf z).hasDerivAt
    have h2 : HasDerivAt (fun z => f (f z)) (c * deriv f z + (1 - c)) z := by
      rw [show (fun z => f (f z)) = fun z => c * f z + (1 - c) * z from funext hff]
      exact (((hf z).hasDerivAt.const_mul c).add ((hasDerivAt_id z).const_mul (1 - c))).congr_deriv
        (by ring)
    linear_combination h1.unique h2
  have hd0 : ∀ z, deriv f z ≠ 0 := fun z h => by
    have := hd z; rw [h, zero_mul] at this; exact hc1 this.symm
  obtain ⟨k, hk⟩ := picard (f := fun z => deriv f (f z) / c) ((hf'.comp hf).div_const c)
    (fun z => div_ne_zero (hd0 _) hc0)
    (fun z h => by
      rw [div_eq_one_iff_eq hc0] at h
      have := hd z
      rw [h, sub_self, mul_zero] at this
      exact hc1 this.symm)
  have hk' : ∀ z, deriv f z * (k * c - c) = 1 - c := fun z => by
    have h1 := hk z
    rw [div_eq_iff hc0] at h1
    rw [← h1]; exact hd z
  have hkc : k * c - c ≠ 0 := fun h => by
    have := hk' 0; rw [h, mul_zero] at this; exact hc1 this.symm
  refine hna ⟨(1 - c) / (k * c - c), f 0, fun z => ?_⟩
  have hder : ∀ z, HasDerivAt (fun z => f z - (1 - c) / (k * c - c) * z) 0 z := fun z => by
    refine ((hf z).hasDerivAt.sub ((hasDerivAt_id z).const_mul _)).congr_deriv ?_
    rw [← hk' z, mul_div_cancel_right₀ _ hkc]; ring
  have : f z - (1 - c) / (k * c - c) * z = f 0 - (1 - c) / (k * c - c) * 0 :=
    is_const_of_deriv_eq_zero (fun z => (hder z).differentiableAt) (fun z => (hder z).deriv) z 0
  linear_combination this

end MO141603

open MO141603 in
theorem OMA.solution : type_of% @OMA.S_mo_141603_c2.main := by
  refine ⟨fun f hf hna => fatou hf hna, fun f hf hfix hnt => ?_⟩
  obtain ⟨z, hz⟩ := fatou hf (by
    rintro ⟨a, b, hab⟩
    by_cases ha : a = 1
    · exact hnt ⟨b, fun z => by rw [hab, ha, one_mul]⟩
    · have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
      refine hfix (b / (1 - a)) ?_
      rw [hab]
      field_simp
      ring)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨z, Function.minimalPeriod_eq_prime hz (hfix z)⟩
