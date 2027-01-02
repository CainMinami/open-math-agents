import OMAStatements.S_arxiv_2504_01151_c2
import Mathlib

namespace KuraSync

open Topology Filter
open OMA.S_arxiv_2504_01151_c2

/-! ### Complete graphs -/

lemma max_trig (P Q : ℝ) (h : ∀ᶠ t in 𝓝 (0 : ℝ), P * Real.cos t + Q * Real.sin t ≤ P) :
    Q = 0 ∧ 0 ≤ P := by
  have hQ : Q = 0 := by
    have hd : HasDerivAt (fun t => P * Real.cos t + Q * Real.sin t)
        (P * (-Real.sin 0) + Q * Real.cos 0) 0 :=
      ((Real.hasDerivAt_cos 0).const_mul P).add ((Real.hasDerivAt_sin 0).const_mul Q)
    have hm : IsLocalMax (fun t => P * Real.cos t + Q * Real.sin t) 0 := by
      filter_upwards [h] with t ht
      simpa using ht
    simpa using hm.hasDerivAt_eq_zero hd
  refine ⟨hQ, ?_⟩
  subst hQ
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h
  set t := min (δ / 2) 1
  have ht0 : 0 < t := lt_min (half_pos hδ) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have h3 := h2 (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  have h4 : Real.cos t < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) ht0
    simpa using this
  by_contra hP
  push Not at hP
  nlinarith

lemma energy_complete {M : Type} [MetricSpace M] (m : ℕ) (x : Fin m → M) (r : ℝ)
    (h : ∀ i j, dist (x i) (x j) < r) (u : Fin m → ℝ) :
    energy (weight x r) u =
      (1 / 2) * ((m : ℝ) ^ 2 - ((∑ j, Real.cos (u j)) ^ 2 + (∑ j, Real.sin (u j)) ^ 2)) := by
  unfold energy
  congr 1
  have h1 : ∀ i j, weight x r i j * (1 - Real.cos (u j - u i)) =
      1 - (Real.cos (u i) * Real.cos (u j) + Real.sin (u i) * Real.sin (u j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have := Real.cos_sq_add_sin_sq (u i)
      simp only [weight, sub_self, Real.cos_zero]
      linarith
    · have hw : weight x r i j = 1 := by simp only [weight]; rw [if_pos ⟨hij, h i j⟩]
      rw [hw, Real.cos_sub]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  simp; ring

lemma complete_sync {M : Type} [MetricSpace M] (m : ℕ) (x : Fin m → M) (r : ℝ)
    (h : ∀ i j, dist (x i) (x j) < r) (u : Fin m → ℝ)
    (hu : IsLocalMin (energy (weight x r)) u) : Synchronized u := by
  set C := ∑ j, Real.cos (u j) with hC
  set S := ∑ j, Real.sin (u j) with hS
  have key : ∀ i, ∃ P : ℝ, 0 ≤ P ∧ C = (P + 1) * Real.cos (u i) ∧ S = (P + 1) * Real.sin (u i) := by
    intro i
    set c := Real.cos (u i)
    set s := Real.sin (u i)
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (u i)
    have hcont : Tendsto (fun t : ℝ => Function.update u i (u i + t)) (𝓝 0) (𝓝 u) := by
      have : Continuous (fun t : ℝ => Function.update u i (u i + t)) :=
        continuous_const.update i (by fun_prop)
      have h2 := this.tendsto 0
      simpa using h2
    have hev := hcont.eventually hu
    have hsum : ∀ (g : ℝ → ℝ) (t : ℝ), ∑ j, g (Function.update u i (u i + t) j) =
        ∑ j, g (u j) - g (u i) + g (u i + t) := by
      intro g t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => g (u j)) (Finset.mem_univ i)]
      have : ∑ j ∈ Finset.univ.erase i, g (Function.update u i (u i + t) j) =
          ∑ j ∈ Finset.univ.erase i, g (u j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this]; simp; ring
    obtain ⟨hQ, hP⟩ := max_trig ((C - c) * c + (S - s) * s) ((S - s) * c - (C - c) * s) (by
      filter_upwards [hev] with t ht
      rw [energy_complete m x r h, energy_complete m x r h, hsum, hsum, ← hC, ← hS,
        Real.cos_add, Real.sin_add] at ht
      have ht2 := Real.cos_sq_add_sin_sq t
      have e : (C - c + (c * Real.cos t - s * Real.sin t)) ^ 2 +
          (S - s + (s * Real.cos t + c * Real.sin t)) ^ 2 =
          (C - c) ^ 2 + (S - s) ^ 2 + (c ^ 2 + s ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) +
          2 * (((C - c) * c + (S - s) * s) * Real.cos t +
            ((S - s) * c - (C - c) * s) * Real.sin t) := by ring
      have e2 : C ^ 2 + S ^ 2 = (C - c) ^ 2 + (S - s) ^ 2 + (c ^ 2 + s ^ 2) +
          2 * ((C - c) * c + (S - s) * s) := by ring
      have ht3 : C ^ 2 + S ^ 2 ≥ (C - c + (c * Real.cos t - s * Real.sin t)) ^ 2 +
          (S - s + (s * Real.cos t + c * Real.sin t)) ^ 2 := by linarith
      rw [e, e2, ht2, hcs] at ht3
      linarith)
    refine ⟨_, hP, ?_, ?_⟩
    · have : C * (c ^ 2 + s ^ 2) = ((C - c) * c + (S - s) * s) * c + c * (c ^ 2 + s ^ 2)
          - ((S - s) * c - (C - c) * s) * s := by ring
      rw [hcs, hQ] at this; linarith
    · have : S * (c ^ 2 + s ^ 2) = ((C - c) * c + (S - s) * s) * s + s * (c ^ 2 + s ^ 2)
          + ((S - s) * c - (C - c) * s) * c := by ring
      rw [hcs, hQ] at this; linarith
  intro i j
  obtain ⟨P, hP, h1, h2⟩ := key i
  obtain ⟨R, hR, h3, h4⟩ := key j
  have a1 := Real.cos_sq_add_sin_sq (u i)
  have a2 := Real.cos_sq_add_sin_sq (u j)
  have e1 : C ^ 2 + S ^ 2 = (P + 1) ^ 2 := by
    calc C ^ 2 + S ^ 2 = (P + 1) ^ 2 * (Real.cos (u i) ^ 2 + Real.sin (u i) ^ 2) := by
          rw [h1, h2]; ring
      _ = _ := by rw [a1, mul_one]
  have e2 : C ^ 2 + S ^ 2 = (R + 1) ^ 2 := by
    calc C ^ 2 + S ^ 2 = (R + 1) ^ 2 * (Real.cos (u j) ^ 2 + Real.sin (u j) ^ 2) := by
          rw [h3, h4]; ring
      _ = _ := by rw [a2, mul_one]
  have hPR : P = R := by
    have : (P - R) * (P + R + 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  subst hPR
  have hne : P + 1 ≠ 0 := by positivity
  exact Real.Angle.cos_sin_inj (mul_left_cancel₀ hne (h1.symm.trans h3))
    (mul_left_cancel₀ hne (h2.symm.trans h4))

/-! ### The ring -/

lemma taylor (θ w : ℝ) (hθ : |w| ≤ Real.cos θ) (hw : w ≠ 0) :
    0 < Real.cos θ - Real.cos (θ + w) - w * Real.sin θ := by
  have hw0 : 0 < |w| := abs_pos.mpr hw
  have h1 : |w| ≤ 1 := hθ.trans (Real.cos_le_one θ)
  have hc := abs_le.mp (Real.cos_bound h1)
  have hs := abs_le.mp (Real.sin_bound h1)
  have hsq : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
  have hy3 : |w ^ 3| = |w| ^ 3 := abs_pow w 3
  have hy3' := abs_le.mp hy3.le
  rw [hsq] at hc
  rw [Real.cos_add]
  set y := |w|
  set k := Real.cos θ
  have hs1 := Real.neg_one_le_sin θ
  have hs2 := Real.sin_le_one θ
  have hp4 : y ^ 4 ≤ y ^ 3 := pow_le_pow_of_le_one hw0.le h1 (by norm_num)
  have hp5 : y ^ 5 ≤ y ^ 3 := pow_le_pow_of_le_one hw0.le h1 (by norm_num)
  have hp42 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hw0.le h1 (by norm_num)
  have hy30 : 0 < y ^ 3 := by positivity
  have hd : |Real.sin w - w| ≤ y ^ 3 / 5 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hy3'.1, hy3'.2]
  have h2 : Real.sin θ * (Real.sin w - w) ≥ -(y ^ 3 / 5) := by
    have : |Real.sin θ * (Real.sin w - w)| ≤ 1 * (y ^ 3 / 5) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨hs1, hs2⟩) hd (abs_nonneg _) zero_le_one
    linarith [(abs_le.mp this).1]
  have h3 : 1 - Real.cos w ≥ 2 / 5 * y ^ 2 := by linarith [hc.2]
  have h4 : k * (1 - Real.cos w) ≥ y * (2 / 5 * y ^ 2) :=
    mul_le_mul hθ h3 (by positivity) (hw0.le.trans hθ)
  nlinarith

lemma ring_eq (n : ℕ) [NeZero n] (j : ZMod n) : ring n j = ZMod.toCircle j := by
  rw [ZMod.toCircle_eq_circleExp, ring, twisted]
  congr 1; ring

lemma dist_exp (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) ^ 2 = 2 - 2 * Real.cos (b - a) := by
  have h : dist (Circle.exp a) (Circle.exp b) = ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ := by
    rw [← dist_eq_norm]; rfl
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Circle.coe_exp, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

lemma circle_dist (c a b : Circle) : dist (c * a) (c * b) = dist a b := by
  have h : ∀ a b : Circle, dist a b = ‖(a : ℂ) - (b : ℂ)‖ := fun a b => by
    rw [← dist_eq_norm]; rfl
  rw [h, h, Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

lemma dist_ring (n : ℕ) [NeZero n] (i j : ZMod n) :
    dist (ring n i) (ring n j) = dist 1 (ZMod.toCircle (j - i)) := by
  rw [ring_eq, ring_eq, AddChar.map_sub_eq_div, ← circle_dist (ZMod.toCircle i) 1]
  simp

lemma sin_ring (n : ℕ) [NeZero n] (i j : ZMod n) :
    Real.sin (twisted n j - twisted n i) = ((ZMod.toCircle (j - i) : Circle) : ℂ).im := by
  rw [AddChar.map_sub_eq_div, ← ring_eq, ← ring_eq, ring, ring, ← Circle.exp_sub, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]

lemma equil (n : ℕ) [NeZero n] (r : ℝ) (i : ZMod n) :
    ∑ j, weight (ring n) r i j * Real.sin (twisted n j - twisted n i) = 0 := by
  classical
  let g : ZMod n → ℝ := fun k =>
    (if k ≠ 0 ∧ dist 1 (ZMod.toCircle k) < r then 1 else 0) * ((ZMod.toCircle k : Circle) : ℂ).im
  have h1 : ∀ j, weight (ring n) r i j * Real.sin (twisted n j - twisted n i) = g (j - i) := by
    intro j
    have : (i ≠ j) ↔ (j - i ≠ 0) := by rw [sub_ne_zero]; exact ne_comm
    simp only [weight, g, dist_ring, sin_ring, this]
  have h2 : ∀ k, g (-k) = - g k := by
    intro k
    have hd : dist 1 (ZMod.toCircle (-k)) = dist 1 (ZMod.toCircle k) := by
      have := circle_dist (ZMod.toCircle k) 1 (ZMod.toCircle (-k))
      rw [← this, ← AddChar.map_add_eq_mul]
      simp [dist_comm]
    have hi : ((ZMod.toCircle (-k) : Circle) : ℂ).im = -((ZMod.toCircle k : Circle) : ℂ).im := by
      rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_im]
    simp only [g, hd, hi, neg_ne_zero, mul_neg]
  simp only [h1]
  rw [show ∑ j, g (j - i) = ∑ k, g k from Equiv.sum_comp (Equiv.subRight i) g]
  have h3 := Equiv.sum_comp (Equiv.neg (ZMod n)) g
  simp only [Equiv.neg_apply, h2, Finset.sum_neg_distrib] at h3
  linarith

lemma weight_symm {ι M : Type} [MetricSpace M] (x : ι → M) (r : ℝ) (i j : ι) :
    weight x r i j = weight x r j i := by
  have h : (i ≠ j ∧ dist (x i) (x j) < r) ↔ (j ≠ i ∧ dist (x j) (x i) < r) := by
    rw [ne_comm, dist_comm]
  by_cases h1 : i ≠ j ∧ dist (x i) (x j) < r
  · simp only [weight]; rw [if_pos h1, if_pos (h.mp h1)]
  · simp only [weight]; rw [if_neg h1, if_neg (fun h2 => h1 (h.mpr h2))]

lemma energy_diff (n : ℕ) [NeZero n] (r : ℝ) (w : ZMod n → ℝ) :
    energy (weight (ring n) r) w - energy (weight (ring n) r) (twisted n) =
      (1 / 2) * ∑ i, ∑ j, weight (ring n) r i j *
        (Real.cos (twisted n j - twisted n i) -
          Real.cos ((twisted n j - twisted n i) +
            ((w j - twisted n j) - (w i - twisted n i))) -
          ((w j - twisted n j) - (w i - twisted n i)) * Real.sin (twisted n j - twisted n i)) := by
  set a := weight (ring n) r with ha
  set u := twisted n with hu
  have e1 : ∑ i, ∑ j, a i j * Real.sin (u j - u i) * (w i - u i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, equil n r i, zero_mul]
  have e2 : ∑ i, ∑ j, a i j * Real.sin (u j - u i) * (w j - u j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul]
    have : ∑ i, a i j * Real.sin (u j - u i) = -∑ i, a j i * Real.sin (u i - u j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha, weight_symm, ← neg_sub (u i) (u j), Real.sin_neg]; ring
    rw [this, equil n r j]; simp
  have e3 : ∀ i j, a i j * (Real.cos (u j - u i) - Real.cos ((u j - u i) +
      ((w j - u j) - (w i - u i))) - ((w j - u j) - (w i - u i)) * Real.sin (u j - u i)) =
      a i j * (1 - Real.cos (w j - w i)) - a i j * (1 - Real.cos (u j - u i)) -
      a i j * Real.sin (u j - u i) * (w j - u j) + a i j * Real.sin (u j - u i) * (w i - u i) := by
    intro i j
    have : (u j - u i) + ((w j - u j) - (w i - u i)) = w j - w i := by ring
    rw [this]; ring
  simp only [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, energy]
  ring

lemma ring_min (n : ℕ) [NeZero n] (hn : 5 ≤ n) (r : ℝ)
    (h1 : dist (ring n 0) (ring n 1) < r) (h2 : r ≤ √2) :
    ∀ᶠ w in 𝓝 (twisted n),
      energy (weight (ring n) r) (twisted n) ≤ energy (weight (ring n) r) w ∧
      (energy (weight (ring n) r) w ≤ energy (weight (ring n) r) (twisted n) →
          ∃ c : ℝ, ∀ j, w j = twisted n j + c) := by
  have hev : ∀ᶠ w in 𝓝 (twisted n), ∀ i j, 0 < Real.cos (twisted n j - twisted n i) →
      |(w j - twisted n j) - (w i - twisted n i)| < Real.cos (twisted n j - twisted n i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hc : 0 < Real.cos (twisted n j - twisted n i)
    · have hcont : Continuous fun w : ZMod n → ℝ =>
          |(w j - twisted n j) - (w i - twisted n i)| := by fun_prop
      have := hcont.tendsto (twisted n)
      simp only [sub_self, abs_zero] at this
      filter_upwards [this.eventually (gt_mem_nhds hc)] with w hw _ using hw
    · exact Eventually.of_forall fun w h => absurd h hc
  filter_upwards [hev] with w hw
  have hterm : ∀ i j, 0 ≤ weight (ring n) r i j *
        (Real.cos (twisted n j - twisted n i) -
          Real.cos ((twisted n j - twisted n i) +
            ((w j - twisted n j) - (w i - twisted n i))) -
          ((w j - twisted n j) - (w i - twisted n i)) * Real.sin (twisted n j - twisted n i)) ∧
      (weight (ring n) r i j *
        (Real.cos (twisted n j - twisted n i) -
          Real.cos ((twisted n j - twisted n i) +
            ((w j - twisted n j) - (w i - twisted n i))) -
          ((w j - twisted n j) - (w i - twisted n i)) * Real.sin (twisted n j - twisted n i)) = 0 →
        i ≠ j → dist (ring n i) (ring n j) < r → w j - twisted n j = w i - twisted n i) := by
    intro i j
    by_cases hij : i ≠ j ∧ dist (ring n i) (ring n j) < r
    · have hwt : weight (ring n) r i j = 1 := by simp only [weight]; rw [if_pos hij]
      have hcos : 0 < Real.cos (twisted n j - twisted n i) := by
        have hd := dist_exp (twisted n i) (twisted n j)
        have h3 : dist (ring n i) (ring n j) < √2 := hij.2.trans_le h2
        have h4 : dist (ring n i) (ring n j) ^ 2 < 2 := by
          have := pow_lt_pow_left₀ h3 dist_nonneg two_ne_zero
          rwa [Real.sq_sqrt zero_le_two] at this
        unfold ring at h4
        linarith
      rw [hwt, one_mul]
      by_cases hz : (w j - twisted n j) - (w i - twisted n i) = 0
      · refine ⟨by simp [hz], fun _ _ _ => by linarith⟩
      · have := taylor _ _ (hw i j hcos).le hz
        exact ⟨this.le, fun h => absurd h this.ne'⟩
    · have hwt : weight (ring n) r i j = 0 := by simp only [weight]; rw [if_neg hij]
      rw [hwt, zero_mul]
      exact ⟨le_rfl, fun _ ha hb => absurd ⟨ha, hb⟩ hij⟩
  have hdiff := energy_diff n r w
  have hnn := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (ZMod n))) =>
    Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (ZMod n))) => (hterm i j).1
  refine ⟨by linarith, fun hle => ?_⟩
  have h0 := le_antisymm (by linarith) hnn
  rw [Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => Finset.sum_nonneg fun j _ => (hterm i j).1] at h0
  have : Fact (1 < n) := ⟨by omega⟩
  have hstep : ∀ i : ZMod n, w (i + 1) - twisted n (i + 1) = w i - twisted n i := by
    intro i
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hterm i j).1).mp
      (h0 i (Finset.mem_univ _)) (i + 1) (Finset.mem_univ _)
    refine (hterm i (i + 1)).2 h5 (by simp) ?_
    rw [dist_ring] at h1 ⊢
    simpa using h1
  refine ⟨w 0 - twisted n 0, fun j => ?_⟩
  have hk : ∀ k : ℕ, w (k : ZMod n) - twisted n (k : ZMod n) = w 0 - twisted n 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hstep, ih]
  have := hk j.val
  rw [ZMod.natCast_zmod_val] at this
  linarith

end KuraSync

open KuraSync OMA.S_arxiv_2504_01151_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_01151_c2.main := by
  refine ⟨fun M _ m x r h u hu => complete_sync m x r h u hu, fun n _ hn r h1 h2 => ?_⟩
  have h := ring_min n hn r h1 h2
  refine ⟨h.mono fun w hw => hw.1, h.mono fun w hw => hw.2, fun hs => ?_⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h3 := hs 0 1
  have h4 : ring n 0 = ring n 1 := by
    have := congrArg Real.Angle.toCircle h3
    simpa [ring, Real.Angle.toCircle_coe] using this
  rw [ring_eq, ring_eq] at h4
  exact zero_ne_one (ZMod.injective_toCircle h4)
