import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1.R1.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# Small steps of lattice means pass to the selected vacuum

A bound at infinitely many meshes in infinitely many boxes passes to the limits (`limit_le`). A smooth mean of
a continuous function over a small ball is near its value at the centre (`mean_near`). So the average over the
vacua has small steps at infinitely many times, and by the comparison so has the selected vacuum
(`steps_of_lattice`), with half of the rate.
-/

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace OMA.YMGap.Lattice


section Test
variable {n : ℕ}

lemma test_cont (t : WilsonFamily.SeparatedTest n) {f : Points n → ℂ} (hf : ContinuousOn f (WilsonFamily.separated n)) :
    Continuous fun x => t x * f x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport t
  · exact t.contDiff.continuous.continuousAt.mul (hf.continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds (t.tsupport_subset hx)))
  · have h1 : (fun x => t x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport t).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact continuousAt_const.congr h1.symm

/-- A mean of a function over a small ball is near its value at the centre. -/
lemma mean_near (t : WilsonFamily.SeparatedTest n) {f : Points n → ℂ} (hf : ContinuousOn f (WilsonFamily.separated n))
    (ht : ∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) (h1 : ∫ x, t x = 1) {x0 : Points n} {δ ε : ℝ} (hs : tsupport t ⊆ Metric.ball x0 δ)
    (hε : ∀ x ∈ Metric.ball x0 δ, ‖f x - f x0‖ ≤ ε) : ‖(∫ x, t x * f x) - f x0‖ ≤ ε := by
  have hc := t.hasCompactSupport
  have i0 : Integrable (t : Points n → ℂ) := t.contDiff.continuous.integrable_of_hasCompactSupport hc
  have i1 : Integrable fun x => t x * f x := (test_cont t hf).integrable_of_hasCompactSupport hc.mul_right
  have e1 : (∫ x, t x * f x) - f x0 = ∫ x, t x * (f x - f x0) := by
    simp_rw [mul_sub]
    rw [integral_sub i1 (i0.mul_const _), integral_mul_const, h1, one_mul]
  have e2 : ∫ x, ‖t x‖ = 1 := by
    choose s s0 st using ht
    have h2 : ∀ x, ‖t x‖ = s x := fun x => by rw [st, Complex.norm_real, Real.norm_of_nonneg (s0 x)]
    simp_rw [h2]
    simp_rw [st] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  rw [e1]
  refine (norm_integral_le_of_norm_le (i0.norm.mul_const ε) (Eventually.of_forall fun x => ?_)).trans_eq (by rw [integral_mul_const, e2, one_mul])
  rw [norm_mul]
  by_cases hx : x ∈ tsupport t
  · exact mul_le_mul_of_nonneg_left (hε x (hs hx)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx]; simp

end Test

/-- A bound at infinitely many meshes in infinitely many boxes passes to the limit. -/
lemma limit_le {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} {W : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (hC : C.Converges order W) {n : ℕ} (v : Fin n → C.Token) (t t' : WilsonFamily.SeparatedTest n) {B : ℝ}
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ B) :
    ‖(∫ x, t x * W v x) - ∫ x, t' x * W v x‖ ≤ B := by
  obtain ⟨a1, r1, b1, c1⟩ := hC n v t
  obtain ⟨a2, r2, b2, c2⟩ := hC n v t'
  refine le_of_tendsto_of_frequently (c1.sub c2).norm ((h.and_eventually (a1.and a2)).mono fun k ⟨hk, s1, s2⟩ => ?_)
  exact le_of_tendsto_of_frequently ((b1 _ s1).sub (b2 _ s2)).norm hk

lemma sep_line {n : ℕ} (hn : 1 ≤ n) : (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)] : Points 2) ∈ WilsonFamily.separated 2 := by
  have h : (EuclideanSpace.single timeAxis (n : ℝ) : Spacetime) ≠ 0 := fun h => by
    have := congrArg norm h
    rw [EuclideanSpace.norm_single, norm_zero, norm_eq_zero] at this
    exact (by omega : n ≠ 0) (by exact_mod_cast this)
  change Function.Injective ![(0 : Spacetime), EuclideanSpace.single timeAxis (n : ℝ)]
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij.symm h
  · exact absurd hij h
  · rfl

/-- **Small steps of lattice means give small steps in the selected vacuum**, if the other vacua do not cancel it. -/
theorem steps_of_lattice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) {order : ℕ → ℕ} (hp : T.Properties order) (c S : T.Tag)
    (hA : ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤
      A * ‖T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖)
    (hL : ∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ t t' : WilsonFamily.SeparatedTest 2,
        (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t' x = s) ∧ ∫ x, t x = 1 ∧ ∫ x, t' x = 1 ∧
        tsupport t ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) δ ∧
        tsupport t' ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) δ ∧
        ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ Real.exp (-(κ * n))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop,
      ‖T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤ Real.exp (-(κ * n)) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨v, hv, κ, hκ, hL⟩ := hL
  have hf : ContinuousOn (T.correlation none ![c, S]) (WilsonFamily.separated 2) := (hp.reconstruction.smooth none ![c, S]).continuousOn
  have near : ∀ x0 ∈ WilsonFamily.separated 2, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball x0 δ, ‖T.correlation none ![c, S] x - T.correlation none ![c, S] x0‖ ≤ ε := fun x0 h0 ε hε => by
    have h1 := hf.continuousAt ((WilsonFamily.separated 2).isOpen.mem_nhds h0)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
    exact ⟨δ, hδ, fun x hx => by have := (h2 hx).le; rwa [dist_eq_norm] at this⟩
  have key : ∃ᶠ n : ℕ in atTop, ‖T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
      T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤ Real.exp (-(κ * n)) := by
    refine (hL.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨h, hn⟩ => le_of_forall_pos_le_add fun ε hε => ?_
    have s1 := sep_line hn
    have s2 := sep_line (show 1 ≤ n + 1 by omega)
    rw [Nat.cast_succ] at s2
    obtain ⟨d1, p1, q1⟩ := near _ s1 (ε / 2) (half_pos hε)
    obtain ⟨d2, p2, q2⟩ := near _ s2 (ε / 2) (half_pos hε)
    obtain ⟨t, t', a, a', b, b', u, u', hfr⟩ := h (min d1 d2) (lt_min p1 p2)
    have h1 := limit_le hp.wilson v t t' hfr
    rw [hv] at h1
    have h2 := mean_near t hf a b (u.trans (Metric.ball_subset_ball (min_le_left _ _))) q1
    have h3 := mean_near t' hf a' b' (u'.trans (Metric.ball_subset_ball (min_le_right _ _))) q2
    set X := ∫ x, t x * T.correlation none ![c, S] x
    set Y := ∫ x, t' x * T.correlation none ![c, S] x
    set a0 := T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)])
    set b0 := T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])
    have e : a0 - b0 = (X - Y) - (X - a0) + (Y - b0) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (X - Y) (X - a0)
    linarith
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  have hlim : Tendsto (fun n : ℕ => |A| * Real.exp (-(κ / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => κ / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul |A|
    simpa [Function.comp_def] using this
  refine (key.and_eventually ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds one_pos)))).mono fun n ⟨h, hn, hs⟩ => ?_
  refine (hA n hn).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left h (abs_nonneg A)).trans ?_))
  have e : |A| * Real.exp (-(κ * n)) = (|A| * Real.exp (-(κ / 2 * n))) * Real.exp (-(κ / 2 * n)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hs.le (Real.exp_pos (-(κ / 2 * n))).le
  linarith

end OMA.YMGap.Lattice
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1.H3 := by
  intro g C order T hp c S F hA hL
  exact OMA.YMGap.Lattice.steps_of_lattice T hp c S hA hL
