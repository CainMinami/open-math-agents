import OMAStatements.S_arxiv_2404_00479_c2

open OMA.S_arxiv_2404_00479_c2
open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal

namespace OMA.P_arxiv_2404_00479_c2

lemma global_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (L K : ℝ≥0) (hL : ∀ x, ‖F x‖ ≤ L) (hK : LipschitzWith K F) (x0 : E) :
    ∃ α : ℝ → E, α 0 = x0 ∧ ∀ t, HasDerivAt α (F (α t)) t := by
  have h : ∀ N : ℕ, ∃ β : ℝ → E, β 0 = x0 ∧
      ∀ t ∈ Ioo (-((N:ℝ)+1)) ((N:ℝ)+1), HasDerivAt β (F (β t)) t := by
    intro N
    have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    have h0 : (0:ℝ) ∈ Icc (-((N:ℝ)+1)) ((N:ℝ)+1) := ⟨by linarith, by linarith⟩
    have hp : IsPicardLindelof (fun _ => F) (⟨0, h0⟩ : Icc (-((N:ℝ)+1)) ((N:ℝ)+1)) x0
        (L * ((N:ℝ≥0)+1)) 0 L K := by
      apply IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith
      simp
    obtain ⟨β, h1, h2⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨β, h1, fun t ht => (h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose β hβ0 hβ using h
  have agree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Ioo (-((N:ℝ)+1)) ((N:ℝ)+1), β N t = β M t := by
    intro N M hNM
    have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    have hc : (N:ℝ) ≤ M := by exact_mod_cast hNM
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hβ N t ht, mem_univ _⟩)
      (fun t ht => ⟨hβ M t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩)
      (by rw [hβ0, hβ0])
  refine ⟨fun t => β ⌈|t|⌉₊ t, by simp [hβ0], fun t0 => ?_⟩
  set N := ⌈|t0|⌉₊ + 1 with hN
  have h1 : |t0| ≤ ⌈|t0|⌉₊ := Nat.le_ceil _
  have key : ∀ t, |t| < |t0| + 1 → β ⌈|t|⌉₊ t = β N t := by
    intro t ht
    have h2 : |t| ≤ ⌈|t|⌉₊ := Nat.le_ceil _
    apply agree
    · apply Nat.ceil_le.2
      rw [hN]; push_cast; linarith
    · exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hd : HasDerivAt (β N) (F (β N t0)) t0 := by
    apply hβ
    rw [hN]; push_cast
    exact ⟨by linarith [neg_abs_le t0], by linarith [le_abs_self t0]⟩
  have e0 := key t0 (by linarith)
  show HasDerivAt (fun t => β ⌈|t|⌉₊ t) (F (β ⌈|t0|⌉₊ t0)) t0
  rw [e0]
  apply hd.congr_of_eventuallyEq
  have : ∀ᶠ t in 𝓝 t0, |t| < |t0| + 1 :=
    (continuous_abs.tendsto t0).eventually (gt_mem_nhds (by linarith))
  exact this.mono key

noncomputable def phi (q z : ℝ) : ℝ := |z| ^ q * z
noncomputable def dphi (q z : ℝ) : ℝ := (q + 1) * |z| ^ q
noncomputable def rem (q Y D : ℝ) : ℝ := phi q (Y + D) - phi q Y - dphi q Y * D

lemma phi_neg (q z : ℝ) : phi q (-z) = - phi q z := by simp [phi]

lemma phi_cont {q : ℝ} (hq : 0 < q) : Continuous (phi q) := by
  unfold phi
  exact (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).mul continuous_id

lemma dphi_cont {q : ℝ} (hq : 0 < q) : Continuous (dphi q) := by
  unfold dphi
  exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hq.le))

lemma dphi_nonneg {q : ℝ} (hq : 0 < q) (z : ℝ) : 0 ≤ dphi q z := by
  unfold dphi; positivity

lemma phi_deriv_pos {q z : ℝ} (hz : 0 < z) : HasDerivAt (phi q) (dphi q z) z := by
  have h := (Real.hasDerivAt_rpow_const (x := z) (p := q) (Or.inl hz.ne')).mul (hasDerivAt_id z)
  have e : phi q =ᶠ[𝓝 z] (fun x => x ^ q) * id := by
    filter_upwards [lt_mem_nhds hz] with x hx
    simp [phi, abs_of_pos hx]
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  have : z ^ (q - 1) * z = z ^ q := by
    rw [← Real.rpow_add_one hz.ne']; ring_nf
  simp only [dphi, abs_of_pos hz, id]
  linear_combination q * this

lemma phi_deriv {q : ℝ} (hq : 0 < q) (z : ℝ) : HasDerivAt (phi q) (dphi q z) z := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have h := (phi_deriv_pos (q := q) (z := -z) (by linarith))
    have h2 := (h.comp z (hasDerivAt_neg z)).neg
    have e : (fun x => phi q x) = -(phi q ∘ Neg.neg) := by
      funext x; simp [phi_neg]
    have : phi q = -(phi q ∘ Neg.neg) := e
    rw [this]
    refine h2.congr_deriv ?_
    simp [dphi]
  · subst hz
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Tendsto (fun t : ℝ => |t| ^ q) (𝓝[≠] 0) (𝓝 (dphi q 0)) := by
      have : Continuous fun t : ℝ => |t| ^ q :=
        continuous_abs.rpow_const (fun _ => Or.inr hq.le)
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [dphi, Real.zero_rpow hq.ne'] using h2
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ht
    simp [phi]
    field_simp
  · exact phi_deriv_pos hz

lemma phi_mono {q : ℝ} (hq : 0 < q) : Monotone (phi q) :=
  monotone_of_deriv_nonneg (fun z => (phi_deriv hq z).differentiableAt)
    (fun z => by rw [(phi_deriv hq z).deriv]; exact dphi_nonneg hq z)

lemma abs_rpow_sub_le {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a b : ℝ) :
    |a| ^ q ≤ |b| ^ q + |a - b| ^ q := by
  have h1 : |a| ≤ |b| + |a - b| := by
    have := abs_add_le b (a - b); simpa using this
  calc |a| ^ q ≤ (|b| + |a - b|) ^ q := Real.rpow_le_rpow (abs_nonneg _) h1 hq.le
    _ ≤ _ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq.le hq1.le

lemma rem_mvt {q : ℝ} (hq : 0 < q) (Y : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ ξ ∈ Ioo Y (Y + D), rem q Y D = (q + 1) * (|ξ| ^ q - |Y| ^ q) * D := by
  obtain ⟨ξ, h1, h2⟩ := exists_hasDerivAt_eq_slope (phi q) (dphi q) (show Y < Y + D by linarith)
    (phi_cont hq).continuousOn (fun x _ => phi_deriv hq x)
  refine ⟨ξ, h1, ?_⟩
  have h3 : phi q (Y + D) - phi q Y = dphi q ξ * D := by
    rw [h2, add_sub_cancel_left, div_mul_cancel₀ _ hD.ne']
  rw [rem, h3]; simp only [dphi]; ring

lemma rpow_mul_self {q D : ℝ} (hD : 0 < D) : D ^ q * D = D ^ (q + 1) := by
  rw [Real.rpow_add_one hD.ne']

lemma rem_abs {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (Y : ℝ) {D : ℝ} (hD : 0 < D) :
    |rem q Y D| ≤ (q + 1) * D ^ (q + 1) := by
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := rem_mvt hq Y hD
  have a1 := abs_rpow_sub_le hq hq1 ξ Y
  have a2 := abs_rpow_sub_le hq hq1 Y ξ
  rw [abs_sub_comm] at a2
  have a3 : |ξ - Y| ^ q ≤ D ^ q := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hq.le
    rw [abs_of_pos (by linarith)]; linarith
  rw [h3, abs_mul, abs_mul, abs_of_pos hD, abs_of_pos (by linarith : (0:ℝ) < q + 1),
    ← rpow_mul_self hD, mul_assoc]
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma rem_nonneg {q : ℝ} (hq : 0 < q) {Y D : ℝ} (hY : 0 ≤ Y) (hD : 0 < D) :
    0 ≤ rem q Y D := by
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := rem_mvt hq Y hD
  rw [h3]
  have : |Y| ^ q ≤ |ξ| ^ q := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hq.le
    rw [abs_of_nonneg hY, abs_of_pos (by linarith)]; exact h1.le
  have : 0 ≤ |ξ| ^ q - |Y| ^ q := by linarith
  positivity

lemma rem_zero {q : ℝ} (hq : 0 < q) {D : ℝ} (hD : 0 < D) : rem q 0 D = D ^ (q + 1) := by
  simp [rem, phi, dphi, Real.zero_rpow hq.ne', abs_of_pos hD, rpow_mul_self hD]

lemma rem_far {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {Y D η : ℝ} (hη : 0 < η) (hY : Y ≤ -η)
    (hD : 0 < D) (hD2 : D ≤ η / 2) :
    -((q + 1) * (η / 2) ^ (q - 1) * D ^ 2) ≤ rem q Y D := by
  obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ := rem_mvt hq Y hD
  rw [h3, abs_of_neg (by linarith : Y < 0), abs_of_neg (by linarith : ξ < 0)]
  have hb : 0 < -ξ := by linarith
  have ha : 0 < -Y := by linarith
  have hx0 : ξ ≠ 0 := by intro h; rw [h] at hb; simp at hb
  have k1 : (-Y) ^ q ≤ (-ξ) ^ q + (η / 2) ^ (q - 1) * D := by
    have e1 : (-Y) ^ q = (-ξ) ^ q * ((-Y) / (-ξ)) ^ q := by
      rw [← Real.mul_rpow hb.le (by positivity)]; congr 1; rw [mul_div_cancel₀ _ hb.ne']
    have e2 : ((-Y) / (-ξ)) ^ q ≤ (-Y) / (-ξ) := by
      have : 1 ≤ (-Y) / (-ξ) := by rw [le_div_iff₀ hb]; linarith
      calc _ ≤ ((-Y) / (-ξ)) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le this hq1.le
        _ = _ := Real.rpow_one _
    have e3 : (-ξ) ^ (q - 1) ≤ (η / 2) ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have e4 : (-ξ) ^ q = (-ξ) ^ (q - 1) * (-ξ) := by
      rw [← Real.rpow_add_one hb.ne']; ring_nf
    have e5 : (-Y) / (-ξ) = 1 + (ξ - Y) / (-ξ) := by
      rw [eq_comm, ← div_self hb.ne', ← add_div]; congr 1; ring
    calc (-Y) ^ q ≤ (-ξ) ^ q * ((-Y) / (-ξ)) := by rw [e1]; gcongr
      _ = (-ξ) ^ q + (-ξ) ^ (q - 1) * (ξ - Y) := by
        rw [e5, mul_add, mul_one]; congr 1; rw [e4, mul_assoc, mul_div_cancel₀ _ hb.ne']
      _ ≤ _ := by
        have : ξ - Y ≤ D := by linarith
        have h0 : 0 ≤ ξ - Y := by linarith
        gcongr
  have k2 : 0 ≤ (q + 1) * D := by positivity
  nlinarith [mul_le_mul_of_nonneg_left k1 k2]

/-- pure real contradiction -/
lemma real_contra {q α e c C C2 A : ℝ} (hq : 0 < q) (hα : q < α) (he : 0 < e) (hc : 0 < c)
    (D : ℝ → ℝ)
    (h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), c * s ^ (q + 1) ≤ s - e * D s ∧ s - e * D s ≤ C * s ^ (q + 1))
    (h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), |D s - A * s| ≤ C2 * s ^ (α + 1)) : False := by
  have tz : ∀ r : ℝ, 0 < r → Tendsto (fun s : ℝ => s ^ r) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have := (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto
    rw [Real.zero_rpow hr.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hA : 1 - e * A = 0 := by
    have t1 : Tendsto (fun s : ℝ => (|C| * s ^ q + e * C2 * s ^ α)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tz q hq).const_mul |C|).add ((tz α (hq.trans hα)).const_mul (e * C2))
    have : |1 - e * A| ≤ 0 := by
      refine ge_of_tendsto t1 ?_
      filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs
      have hs : 0 < s := hs
      rw [Real.rpow_add_one hs.ne'] at hs1 hs2
      have hp : 0 < s ^ q := Real.rpow_pos_of_pos hs _
      have hs3 := abs_le.1 hs2
      have hC : C * (s ^ q * s) ≤ |C| * (s ^ q * s) := by gcongr; exact le_abs_self C
      have hcp : 0 < c * (s ^ q * s) := by positivity
      have u1 := mul_le_mul_of_nonneg_left hs3.1 he.le
      have u2 := mul_le_mul_of_nonneg_left hs3.2 he.le
      have hCp : 0 ≤ |C| * (s ^ q * s) := by positivity
      rw [abs_le]
      constructor <;> · refine le_of_mul_le_mul_right ?_ hs; nlinarith
    exact abs_nonpos_iff.1 this
  have t2 : Tendsto (fun s : ℝ => e * C2 * s ^ (α - q)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tz (α - q) (by linarith)).const_mul (e * C2)
  have : c ≤ 0 := by
    refine ge_of_tendsto t2 ?_
    filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs
    have hs : 0 < s := hs
    have e1 : s ^ (α + 1) = s ^ (α - q) * s ^ (q + 1) := by
      rw [← Real.rpow_add hs]; ring_nf
    rw [e1] at hs2
    have hs3 := abs_le.1 hs2
    have u1 := mul_le_mul_of_nonneg_left hs3.1 he.le
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hs (q + 1))
    have : s = e * (A * s) := by linear_combination s * hA
    nlinarith [hs1.1]
  linarith

noncomputable def tr (z : ℝ) : ℝ := max (-2) (min z 2)
noncomputable def psi (q z : ℝ) : ℝ := phi q (tr z)
noncomputable def cl (z : ℝ) : ℝ := max (-1) (min z 1)

lemma tr_mem (z : ℝ) : tr z ∈ Icc (-2:ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
lemma tr_cont : Continuous tr := by unfold tr; fun_prop
lemma tr_mono : Monotone tr := fun a b h => by unfold tr; gcongr
lemma cl_cont : Continuous cl := by unfold cl; fun_prop
lemma cl_mono : Monotone cl := fun a b h => by unfold cl; gcongr
lemma cl_mem (z : ℝ) : cl z ∈ Icc (-1:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
lemma cl_eq {z : ℝ} (h1 : -1 ≤ z) (h2 : z ≤ 1) : cl z = z := by
  unfold cl; rw [min_eq_left h2, max_eq_right h1]
lemma tr_lip (a b : ℝ) : |tr a - tr b| ≤ |a - b| := by
  unfold tr
  calc _ ≤ |min a 2 - min b 2| := abs_max_sub_max_le_abs _ _ _ |>.trans_eq' (by
            rw [max_comm (-2) (min a 2), max_comm (-2) (min b 2)])
    _ ≤ _ := abs_min_sub_min_le_max a 2 b 2 |>.trans (by simp)

lemma psi_cont {q : ℝ} (hq : 0 < q) : Continuous (psi q) := (phi_cont hq).comp tr_cont
lemma psi_mono {q : ℝ} (hq : 0 < q) : Monotone (psi q) := (phi_mono hq).comp tr_mono
lemma psi_eq {q z : ℝ} (h : |z| ≤ 2) : psi q z = phi q z := by
  have := abs_le.1 h
  unfold psi tr; rw [min_eq_left this.2, max_eq_right this.1]
lemma dphi_le {q z : ℝ} (hq : 0 < q) (h : |z| ≤ 2) : dphi q z ≤ (q + 1) * 2 ^ q := by
  unfold dphi
  have := Real.rpow_le_rpow (abs_nonneg z) h hq.le
  gcongr
lemma phi_le {q z : ℝ} (hq : 0 < q) (h : |z| ≤ 2) : |phi q z| ≤ 2 ^ q * 2 := by
  have := Real.rpow_le_rpow (abs_nonneg z) h hq.le
  unfold phi
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |z| ^ q)]
  gcongr
lemma psi_le {q : ℝ} (hq : 0 < q) (z : ℝ) : |psi q z| ≤ 2 ^ q * 2 :=
  phi_le hq (abs_le.2 (tr_mem z))
lemma psi_lip {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    |psi q a - psi q b| ≤ ((q + 1) * 2 ^ q) * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := phi q) (f' := dphi q)
    (s := Icc (-2:ℝ) 2) (C := (q + 1) * 2 ^ q) (fun x _ => (phi_deriv hq x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dphi_nonneg hq x)]; exact dphi_le hq (abs_le.2 hx))
    (convex_Icc _ _) (tr_mem b) (tr_mem a)
  refine (show |psi q a - psi q b| ≤ _ from h).trans ?_
  have := tr_lip a b
  rw [Real.norm_eq_abs]
  gcongr

lemma integ {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ h)

lemma int_le {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} (C : ℝ)
    (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C * μ.real univ :=
  norm_integral_le_of_norm_le_const (f := f) (ae_of_all _ (fun x => h x))

open scoped BoundedContinuousFunction

lemma flow_exists {q : ℝ} (hq : 0 < q) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ α : ℝ → (ℝ →ᵇ ℝ), Continuous α ∧ (∀ s, α 0 s = cl s) ∧
      ∀ t s, HasDerivAt (fun t => α t s) (∫ σ, psi q (α t σ - α t s) ∂μ) t := by
  set K0 := (q + 1) * 2 ^ q with hK0
  set M := μ.real univ with hM
  have hK0p : 0 ≤ K0 := by positivity
  have hMp : 0 ≤ M := measureReal_nonneg
  have hI : ∀ (w : ℝ →ᵇ ℝ) (z : ℝ), Integrable (fun σ => psi q (w σ - z)) μ := fun w z =>
    integ ((psi_cont hq).comp (w.continuous.sub continuous_const)) _ (fun x => psi_le hq _)
  have hlip : ∀ (w v : ℝ →ᵇ ℝ) (z y B : ℝ), (∀ σ, |(w σ - z) - (v σ - y)| ≤ B) →
      |∫ σ, psi q (w σ - z) ∂μ - ∫ σ, psi q (v σ - y) ∂μ| ≤ K0 * B * M := by
    intro w v z y B hB
    rw [← integral_sub (hI w z) (hI v y)]
    apply int_le
    intro x
    exact (psi_lip hq _ _).trans (by gcongr; exact hB x)
  have hc : ∀ w : ℝ →ᵇ ℝ, Continuous fun s => ∫ σ, psi q (w σ - w s) ∂μ := by
    intro w
    have h1 : Continuous fun z : ℝ => ∫ σ, psi q (w σ - z) ∂μ := by
      apply LipschitzWith.continuous (K := ⟨K0 * M, by positivity⟩)
      apply LipschitzWith.of_dist_le_mul
      intro z y
      rw [Real.dist_eq, Real.dist_eq]
      refine (hlip w w z y |z - y| (fun σ => ?_)).trans_eq ?_
      · rw [abs_sub_comm z y]; apply le_of_eq; congr 1; ring
      · show K0 * |z - y| * M = K0 * M * |z - y|; ring
    exact h1.comp w.continuous
  let F : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun w =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hc w) (2 ^ q * 2 * M)
      (fun s => int_le _ (fun x => psi_le hq _))
  have hF : ∀ w s, F w s = ∫ σ, psi q (w σ - w s) ∂μ := fun w s => rfl
  let x0 : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup cl cl_cont 1
      (fun s => abs_le.2 (cl_mem s))
  obtain ⟨α, h0, h1⟩ := global_ode F ⟨2 ^ q * 2 * M, by positivity⟩ ⟨K0 * 2 * M, by positivity⟩
    (fun w => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hc w)
      (show 0 ≤ 2 ^ q * 2 * M by positivity) _)
    (by
      apply LipschitzWith.of_dist_le_mul
      intro w v
      refine (BoundedContinuousFunction.dist_le
        (show 0 ≤ K0 * 2 * M * dist w v by have := dist_nonneg (x := w) (y := v); positivity)).2
        fun s => ?_
      rw [hF, hF, Real.dist_eq]
      refine (hlip w v (w s) (v s) (2 * dist w v) (fun σ => ?_)).trans_eq ?_
      · have a1 := BoundedContinuousFunction.dist_coe_le_dist (f := w) (g := v) σ
        have a2 := BoundedContinuousFunction.dist_coe_le_dist (f := w) (g := v) s
        rw [Real.dist_eq] at a1 a2
        rw [abs_le] at *
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      · show K0 * (2 * dist w v) * M = K0 * 2 * M * dist w v; ring) x0
  refine ⟨α, continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt, fun s => by rw [h0]; rfl,
    fun t s => ?_⟩
  have := ((BoundedContinuousFunction.evalCLM ℝ s).hasFDerivAt.comp_hasDerivAt t (h1 t))
  exact this

section flow
variable {q : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ → BoundedContinuousFunction ℝ ℝ}

lemma flow_integ (hq : 0 < q) (w : BoundedContinuousFunction ℝ ℝ) (z : ℝ) :
    Integrable (fun σ => psi q (w σ - z)) μ :=
  integ ((psi_cont hq).comp (w.continuous.sub continuous_const)) _ (fun x => psi_le hq _)

lemma flow_diff (hq : 0 < q) (h0 : ∀ s, α 0 s = cl s)
    (h1 : ∀ t s, HasDerivAt (fun t => α t s) (∫ σ, psi q (α t σ - α t s) ∂μ) t)
    {s s' : ℝ} (hs : cl s' ≤ cl s) {τ : ℝ} (hτ : 0 ≤ τ) :
    (cl s - cl s') * Real.exp (-((q + 1) * 2 ^ q * μ.real univ) * τ) ≤ α τ s - α τ s' ∧
      α τ s - α τ s' ≤ cl s - cl s' := by
  set K := (q + 1) * 2 ^ q * μ.real univ with hK
  set D : ℝ → ℝ := fun t => α t s - α t s' with hD
  set D' : ℝ → ℝ := fun t => ∫ σ, psi q (α t σ - α t s) ∂μ - ∫ σ, psi q (α t σ - α t s') ∂μ with hD'
  have hd : ∀ t, HasDerivAt D (D' t) t := fun t => (h1 t s).sub (h1 t s')
  have hlip : ∀ t, |D' t| ≤ K * |D t| := by
    intro t
    simp only [hD', hD]
    rw [← integral_sub (flow_integ hq _ _) (flow_integ hq _ _)]
    refine (int_le ((q + 1) * 2 ^ q * |α t s - α t s'|) (fun _ => ?_)).trans_eq (by rw [hK]; ring)
    refine (psi_lip hq _ _).trans_eq ?_
    rw [abs_sub_comm (α t s)]; congr 2; ring
  have hsgn : ∀ t, D t * D' t ≤ 0 := by
    intro t
    have hm : ∀ x y : ℝ, x ≤ y → ∫ σ, psi q (α t σ - y) ∂μ ≤ ∫ σ, psi q (α t σ - x) ∂μ := by
      intro x y hxy
      apply integral_mono (flow_integ hq _ _) (flow_integ hq _ _)
      intro σ; exact psi_mono hq (by linarith)
    rcases le_total (α t s) (α t s') with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 (hm _ _ h))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 (hm _ _ h))
  have hup : Antitone fun t => D t ^ 2 := by
    have hh : ∀ t, HasDerivAt (fun t => D t ^ 2) (2 * (D t * D' t)) t := fun t =>
      ((hd t).pow 2).congr_deriv (by simp; ring)
    refine antitone_of_deriv_nonpos (fun t => (hh t).differentiableAt) fun t => ?_
    rw [(hh t).deriv]; linarith [hsgn t]
  have hlo : Monotone fun t => D t ^ 2 * Real.exp (2 * K * t) := by
    have hh : ∀ t, HasDerivAt (fun t => D t ^ 2 * Real.exp (2 * K * t))
        ((2 * (D t * D' t) + 2 * K * D t ^ 2) * Real.exp (2 * K * t)) t := fun t => by
      have e1 := ((hd t).pow 2).mul (((hasDerivAt_id t).const_mul (2 * K)).exp)
      refine e1.congr_deriv ?_
      simp; ring
    refine monotone_of_deriv_nonneg (fun t => (hh t).differentiableAt) fun t => ?_
    rw [(hh t).deriv]
    have : |D t * D' t| ≤ K * D t ^ 2 := by
      rw [abs_mul, ← sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left (hlip t) (abs_nonneg (D t))]
    have := (abs_le.1 this).1
    apply mul_nonneg _ (Real.exp_pos _).le
    linarith
  have hD0 : D 0 = cl s - cl s' := by simp only [hD, h0]
  have u1 : D τ ^ 2 ≤ D 0 ^ 2 := hup hτ
  have u2 : D 0 ^ 2 ≤ D τ ^ 2 * Real.exp (2 * K * τ) := by simpa using hlo hτ
  show (cl s - cl s') * Real.exp (-K * τ) ≤ D τ ∧ D τ ≤ cl s - cl s'
  rw [← hD0]
  have hD0' : 0 ≤ D 0 := by rw [hD0]; linarith
  have hpos : 0 ≤ D τ := by
    by_contra hneg
    push Not at hneg
    have hcont : Continuous D := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hτ hcont.continuousOn ⟨hneg.le, hD0'⟩
    have v1 : D τ ^ 2 ≤ D x ^ 2 := hup hx.2
    rw [hx0] at v1
    nlinarith
  refine ⟨?_, abs_le_of_sq_le_sq' u1 hD0' |>.2⟩
  apply abs_le_of_sq_le_sq' _ hpos |>.2
  rw [mul_pow, ← Real.exp_nat_mul]
  have : Real.exp (2 * K * τ) * Real.exp (((2:ℕ):ℝ) * (-K * τ)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
  calc _ ≤ D τ ^ 2 * Real.exp (2 * K * τ) * Real.exp (((2:ℕ):ℝ) * (-K * τ)) := by gcongr
    _ = _ := by rw [mul_assoc, this, mul_one]

lemma flow_abs_diff (hq : 0 < q) (h0 : ∀ s, α 0 s = cl s)
    (h1 : ∀ t s, HasDerivAt (fun t => α t s) (∫ σ, psi q (α t σ - α t s) ∂μ) t)
    (s s' : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : |α τ s - α τ s'| ≤ 2 := by
  have key : ∀ s s', cl s' ≤ cl s → |α τ s - α τ s'| ≤ 2 := by
    intro s s' h
    obtain ⟨a, b⟩ := flow_diff hq h0 h1 h hτ
    have a2 : 0 ≤ (cl s - cl s') * Real.exp (-((q + 1) * 2 ^ q * μ.real univ) * τ) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    rw [abs_of_nonneg (a2.trans a)]
    linarith [(cl_mem s).2, (cl_mem s').1]
  rcases le_total (cl s') (cl s) with h | h
  · exact key _ _ h
  · rw [abs_sub_comm]; exact key _ _ h

lemma flow_mono (hq : 0 < q) (h0 : ∀ s, α 0 s = cl s)
    (h1 : ∀ t s, HasDerivAt (fun t => α t s) (∫ σ, psi q (α t σ - α t s) ∂μ) t)
    {s s' : ℝ} (h : cl s' ≤ cl s) {τ : ℝ} (hτ : 0 ≤ τ) : α τ s' ≤ α τ s := by
  obtain ⟨a, b⟩ := flow_diff hq h0 h1 h hτ
  have a2 : 0 ≤ (cl s - cl s') * Real.exp (-((q + 1) * 2 ^ q * μ.real univ) * τ) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

lemma flow_bdd (hq : 0 < q) (h0 : ∀ s, α 0 s = cl s)
    (h1 : ∀ t s, HasDerivAt (fun t => α t s) (∫ σ, psi q (α t σ - α t s) ∂μ) t)
    (s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : |α τ s| ≤ 1 := by
  have p0 : phi q 0 = 0 := by simp [phi]
  have psi0 : psi q 0 = 0 := by rw [psi_eq (by simp), p0]
  have c1 : cl 1 = 1 := cl_eq (by norm_num) le_rfl
  have c2 : cl (-1) = -1 := cl_eq le_rfl (by norm_num)
  have hct : ∀ s, Continuous fun t => α t s := fun s =>
    continuous_iff_continuousAt.2 fun t => (h1 t s).continuousAt
  have A1 : AntitoneOn (fun t => α t 1) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hct 1).continuousOn
      (fun t _ => (h1 t 1).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(h1 t 1).deriv]
    rw [interior_Ici] at ht
    apply integral_nonpos
    intro σ
    have := flow_mono hq h0 h1 (s := 1) (s' := σ) (by rw [c1]; exact (cl_mem σ).2) (le_of_lt ht)
    have := psi_mono hq (show α t σ - α t 1 ≤ 0 by linarith)
    rwa [psi0] at this
  have A2 : MonotoneOn (fun t => α t (-1)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hct _).continuousOn
      (fun t _ => (h1 t _).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(h1 t _).deriv]
    rw [interior_Ici] at ht
    apply integral_nonneg
    intro σ
    have := flow_mono hq h0 h1 (s := σ) (s' := -1) (by rw [c2]; exact (cl_mem σ).1) (le_of_lt ht)
    have := psi_mono hq (show 0 ≤ α t σ - α t (-1) by linarith)
    rwa [psi0] at this
  have B1 := A1 (mem_Ici.2 le_rfl) (mem_Ici.2 hτ) hτ
  have B2 := A2 (mem_Ici.2 le_rfl) (mem_Ici.2 hτ) hτ
  simp only [h0, c1, c2] at B1 B2
  have C1 := flow_mono hq h0 h1 (s := 1) (s' := s) (by rw [c1]; exact (cl_mem s).2) hτ
  have C2 := flow_mono hq h0 h1 (s := s) (s' := -1) (by rw [c2]; exact (cl_mem s).1) hτ
  rw [abs_le]; constructor <;> linarith
end flow

lemma small_atomless (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ μ.real (Ioo 0 δ) ≤ ε := by
  have hanti : Antitone fun n : ℕ => Ioo (0:ℝ) (1 / ((n:ℝ) + 2)) := by
    intro n m h
    apply Ioo_subset_Ioo_right
    have : (n:ℝ) ≤ m := by exact_mod_cast h
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    gcongr
  have hempty : ⋂ n : ℕ, Ioo (0:ℝ) (1 / ((n:ℝ) + 2)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_contra hcon
    push Not at hcon
    have hx := (hcon 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    have h2 := (hcon n).2
    have : 1 / ((n:ℝ) + 2) ≤ 1 / ((n:ℝ) + 1) := by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      gcongr; norm_num
    linarith
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun n : ℕ => Ioo (0:ℝ) (1 / ((n:ℝ) + 2)))
    (fun n => measurableSet_Ioo.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (show (0:ENNReal).toReal < ε by simpa using hε))).exists
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨1 / ((n:ℝ) + 2), by positivity, ?_, le_of_lt hn⟩
  rw [div_lt_one (by positivity)]; linarith

lemma flow_rough {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hat : 0 < μ.real {0}) {α : ℝ → BoundedContinuousFunction ℝ ℝ} (hα : Continuous α)
    (h0 : ∀ s, α 0 s = cl s)
    (h1 : ∀ t s, HasDerivAt (fun t => α t s) (∫ σ, psi q (α t σ - α t s) ∂μ) t)
    {t : ℝ} (ht : 0 < t) :
    ∃ e c C : ℝ, 0 < e ∧ 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      c * s ^ (q + 1) ≤ s - e * (α t s - α t 0) ∧ s - e * (α t s - α t 0) ≤ C * s ^ (q + 1) := by
  set m := μ.real {0} with hm
  set M := μ.real univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set K := (q + 1) * 2 ^ q * M with hK
  have hK0 : 0 ≤ K := by positivity
  have c0 : cl 0 = 0 := cl_eq (by norm_num) (by norm_num)
  have hev : ∀ s, Continuous fun τ => α τ s := fun s =>
    continuous_iff_continuousAt.2 fun τ => (h1 τ s).continuousAt
  -- linear coefficient
  set a : ℝ → ℝ := fun τ => ∫ σ, dphi q (α |τ| 0 - α |τ| σ) ∂μ with ha
  have hdb : ∀ τ : ℝ, 0 ≤ τ → ∀ σ, |dphi q (α τ 0 - α τ σ)| ≤ (q + 1) * 2 ^ q := by
    intro τ hτ σ
    rw [abs_of_nonneg (dphi_nonneg hq _)]
    exact dphi_le hq (flow_abs_diff hq h0 h1 _ _ hτ)
  have hacont : Continuous a := by
    apply continuous_of_dominated (bound := fun _ => (q + 1) * 2 ^ q)
    · intro τ
      exact ((dphi_cont hq).comp (continuous_const.sub (α |τ|).continuous)).aestronglyMeasurable
    · intro τ; exact ae_of_all _ (hdb _ (abs_nonneg τ))
    · exact integrable_const _
    · refine ae_of_all _ fun σ => ?_
      exact (dphi_cont hq).comp (((hev 0).comp continuous_abs).sub ((hev σ).comp continuous_abs))
  have ha0 : ∀ τ, 0 ≤ a τ := fun τ => integral_nonneg fun σ => dphi_nonneg hq _
  set I : ℝ → ℝ := fun τ => ∫ x in (0:ℝ)..τ, a x with hI
  have hId : ∀ τ, HasDerivAt I (a τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hacont.intervalIntegrable 0 τ)
      (hacont.stronglyMeasurableAtFilter _ _) hacont.continuousAt
  have hImono : Monotone I := monotone_of_deriv_nonneg (fun τ => (hId τ).differentiableAt)
    fun τ => by rw [(hId τ).deriv]; exact ha0 τ
  have hI0 : I 0 = 0 := by simp [hI]
  -- choice of δ and η
  obtain ⟨δ, hδ, hδ1, hδm⟩ := small_atomless μ (show 0 < m / (4 * (q + 1)) by positivity)
  have cδ : cl δ = δ := cl_eq (by linarith) hδ1.le
  set η := δ * Real.exp (-K * t) with hη
  have hη0 : 0 < η := by positivity
  set W := (q + 1) * (η / 2) ^ (q - 1) with hW
  have hW0 : 0 ≤ W := by positivity
  set lam := (Real.exp (-K * t)) ^ (q + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  refine ⟨Real.exp (I t), m / 2 * lam * t, Real.exp (I t) * ((q + 1) * M) * t, Real.exp_pos _,
    by positivity, ?_⟩
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), W * M * s ^ (1 - q) < m / 4 := by
    have h2 := ((Real.continuousAt_rpow_const 0 (1 - q) (Or.inr (by linarith))).tendsto.const_mul
      (W * M))
    rw [Real.zero_rpow (by linarith), mul_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall, self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    Ioo_mem_nhdsGT (show (0:ℝ) < η / 2 by positivity)] with s hs1 hs hs2 hs3
  have hs : 0 < s := hs
  have cs : cl s = s := cl_eq (by linarith) hs2.2.le
  set D : ℝ → ℝ := fun τ => α τ s - α τ 0 with hD
  have hDb : ∀ τ, 0 ≤ τ → τ ≤ t → s * Real.exp (-K * t) ≤ D τ ∧ D τ ≤ s := by
    intro τ h h'
    obtain ⟨b1, b2⟩ := flow_diff hq h0 h1 (s := s) (s' := 0) (by rw [cs, c0]; exact hs.le) h
    rw [cs, c0, sub_zero] at b1 b2
    refine ⟨le_trans ?_ b1, b2⟩
    have : K * τ ≤ K * t := by gcongr
    have : Real.exp (-K * t) ≤ Real.exp (-K * τ) := by
      apply Real.exp_le_exp.2; linarith
    exact mul_le_mul_of_nonneg_left this hs.le
  set R : ℝ → ℝ := fun τ => ∫ σ, rem q (α τ 0 - α τ σ) (D τ) ∂μ with hR
  have hremc : ∀ τ, Continuous fun σ => rem q (α τ 0 - α τ σ) (D τ) := by
    intro τ
    have hY : Continuous fun σ => α τ 0 - α τ σ := continuous_const.sub (α τ).continuous
    exact (((phi_cont hq).comp (hY.add continuous_const)).sub ((phi_cont hq).comp hY)).sub
      (((dphi_cont hq).comp hY).mul continuous_const)
  set g : ℝ → ℝ := fun τ => Real.exp (I τ) * D τ with hg
  have hgd : ∀ τ, 0 ≤ τ → HasDerivAt g (Real.exp (I τ) * (-R τ)) τ := by
    intro τ hτ
    have e1 := (hId τ).exp.mul ((h1 τ s).sub (h1 τ 0))
    refine e1.congr_deriv ?_
    have e2 : (∫ σ, psi q (α τ σ - α τ s) ∂μ - ∫ σ, psi q (α τ σ - α τ 0) ∂μ)
        + a τ * D τ = -R τ := by
      have i1 : Integrable (fun σ => dphi q (α τ 0 - α τ σ) * D τ) μ :=
        (integ ((dphi_cont hq).comp (continuous_const.sub (α τ).continuous)) _
          (hdb τ hτ)).mul_const _
      have i4 : Integrable (fun σ => psi q (α τ σ - α τ s) - psi q (α τ σ - α τ 0)) μ :=
        (flow_integ hq _ _).sub (flow_integ hq _ _)
      simp only [ha, hR, abs_of_nonneg hτ]
      rw [← integral_mul_const, ← integral_sub (flow_integ hq _ _) (flow_integ hq _ _),
        ← integral_add i4 i1, ← integral_neg]
      apply integral_congr_ae
      refine ae_of_all _ fun σ => ?_
      simp only [rem, hD]
      rw [psi_eq (flow_abs_diff hq h0 h1 _ _ hτ), psi_eq (flow_abs_diff hq h0 h1 _ _ hτ),
        ← neg_sub (α τ s), ← neg_sub (α τ 0), phi_neg, phi_neg,
        show α τ 0 - α τ σ + (α τ s - α τ 0) = α τ s - α τ σ by ring]
      ring
    rw [← e2]; simp only [hD, Pi.sub_apply]; ring
  have hRup : ∀ τ, 0 ≤ τ → τ ≤ t → R τ ≤ (q + 1) * M * s ^ (q + 1) := by
    intro τ h h'
    obtain ⟨b1, b2⟩ := hDb τ h h'
    have bp : 0 < D τ := lt_of_lt_of_le (by positivity) b1
    have := int_le (μ := μ) _ (fun σ => rem_abs hq hq1 (α τ 0 - α τ σ) bp)
    refine (le_abs_self _).trans (this.trans ?_)
    have : (D τ) ^ (q + 1) ≤ s ^ (q + 1) := Real.rpow_le_rpow bp.le b2 (by linarith)
    calc _ = (q + 1) * M * (D τ) ^ (q + 1) := by rw [hM]; ring
      _ ≤ _ := by gcongr
  have hRlo : ∀ τ, 0 ≤ τ → τ ≤ t → m / 2 * lam * s ^ (q + 1) ≤ R τ := by
    intro τ h h'
    obtain ⟨b1, b2⟩ := hDb τ h h'
    have bp : 0 < D τ := lt_of_lt_of_le (by positivity) b1
    set P := (D τ) ^ (q + 1) with hP
    have hP0 : 0 < P := by positivity
    have i1 : Integrable (({0} : Set ℝ).indicator fun _ => P) μ :=
      (integrable_const P).indicator (measurableSet_singleton 0)
    have i2 : Integrable ((Ioo (0:ℝ) δ).indicator fun _ => (q + 1) * P) μ :=
      (integrable_const _).indicator measurableSet_Ioo
    have i3 : Integrable (fun _ : ℝ => W * (D τ) ^ 2) μ := integrable_const _
    have hpt : ∀ σ, ({0} : Set ℝ).indicator (fun _ => P) σ
        - (Ioo (0:ℝ) δ).indicator (fun _ => (q + 1) * P) σ - W * (D τ) ^ 2
        ≤ rem q (α τ 0 - α τ σ) (D τ) := by
      intro σ
      have hWD : 0 ≤ W * (D τ) ^ 2 := by positivity
      rcases lt_trichotomy σ 0 with hσ | hσ | hσ
      · have n1 : σ ∉ ({0} : Set ℝ) := by simp [hσ.ne]
        have n2 : σ ∉ Ioo (0:ℝ) δ := fun hh => by linarith [hh.1]
        rw [indicator_of_notMem n1, indicator_of_notMem n2]
        have := flow_mono hq h0 h1 (s := 0) (s' := σ) (cl_mono hσ.le) h
        have := rem_nonneg hq (show 0 ≤ α τ 0 - α τ σ by linarith) bp
        linarith
      · subst hσ
        have n2 : (0:ℝ) ∉ Ioo (0:ℝ) δ := fun hh => by linarith [hh.1]
        rw [indicator_of_mem (mem_singleton _), indicator_of_notMem n2, sub_self, rem_zero hq bp]
        linarith
      · have n1 : σ ∉ ({0} : Set ℝ) := by simp [hσ.ne']
        rw [indicator_of_notMem n1]
        rcases lt_or_ge σ δ with hh | hh
        · rw [indicator_of_mem (show σ ∈ Ioo (0:ℝ) δ from ⟨hσ, hh⟩)]
          have := (abs_le.1 (rem_abs hq hq1 (α τ 0 - α τ σ) bp)).1
          linarith
        · have n2 : σ ∉ Ioo (0:ℝ) δ := fun hk => by linarith [hk.2]
          rw [indicator_of_notMem n2]
          have hmo : α τ δ ≤ α τ σ := flow_mono hq h0 h1 (cl_mono hh) h
          obtain ⟨d1, _⟩ := flow_diff hq h0 h1 (s := δ) (s' := 0)
            (by rw [cδ, c0]; exact hδ.le) h
          rw [cδ, c0, sub_zero] at d1
          have d2 : η ≤ α τ δ - α τ 0 := by
            refine le_trans ?_ d1
            have : K * τ ≤ K * t := by gcongr
            have : Real.exp (-K * t) ≤ Real.exp (-K * τ) := by
              apply Real.exp_le_exp.2; linarith
            exact mul_le_mul_of_nonneg_left this hδ.le
          have := rem_far hq hq1 hη0 (show α τ 0 - α τ σ ≤ -η by linarith) bp
            (b2.trans hs3.2.le)
          rw [← hW] at this
          linarith
    have hint := integral_mono ((i1.sub i2).sub i3)
      (integ (hremc τ) _ (fun σ => rem_abs hq hq1 (α τ 0 - α τ σ) bp)) hpt
    have hcalc : ∫ σ, (({0} : Set ℝ).indicator (fun _ => P) σ
        - (Ioo (0:ℝ) δ).indicator (fun _ => (q + 1) * P) σ - W * (D τ) ^ 2) ∂μ
        = m * P - μ.real (Ioo 0 δ) * ((q + 1) * P) - M * (W * (D τ) ^ 2) := by
      have i12 : Integrable (fun σ => ({0} : Set ℝ).indicator (fun _ => P) σ
        - (Ioo (0:ℝ) δ).indicator (fun _ => (q + 1) * P) σ) μ := i1.sub i2
      rw [integral_sub i12 i3, integral_sub i1 i2,
        integral_indicator_const _ (measurableSet_singleton 0),
        integral_indicator_const _ measurableSet_Ioo, integral_const]
      simp only [smul_eq_mul]
      rfl
    have hint2 : m * P - μ.real (Ioo 0 δ) * ((q + 1) * P) - M * (W * (D τ) ^ 2) ≤ R τ := by
      rw [← hcalc]; exact hint
    have w1 : μ.real (Ioo 0 δ) * ((q + 1) * P) ≤ m / 4 * P := by
      have := mul_le_mul_of_nonneg_right hδm (show 0 ≤ (q + 1) * P by positivity)
      refine this.trans_eq ?_
      field_simp
    have w2 : M * (W * (D τ) ^ 2) ≤ m / 4 * P := by
      have e1 : (D τ) ^ 2 = (D τ) ^ (1 - q) * P := by
        rw [hP, ← Real.rpow_add bp, ← Real.rpow_natCast]; congr 1; push_cast; ring
      have e2 : (D τ) ^ (1 - q) ≤ s ^ (1 - q) := Real.rpow_le_rpow bp.le b2 (by linarith)
      calc _ = W * M * (D τ) ^ (1 - q) * P := by rw [e1]; ring
        _ ≤ W * M * s ^ (1 - q) * P := by gcongr
        _ ≤ _ := by gcongr
    have w3 : lam * s ^ (q + 1) ≤ P := by
      rw [hlam, hP, ← Real.mul_rpow (by positivity) hs.le, mul_comm]
      exact Real.rpow_le_rpow (by positivity) b1 (by linarith)
    have := mul_le_mul_of_nonneg_left w3 (show 0 ≤ m / 2 by positivity)
    linarith
  have hg0 : g 0 = s := by simp only [hg, hI0, hD, h0, cs, c0]; simp
  have hcg : ContinuousOn g (Icc 0 t) := fun τ hτ => (hgd τ hτ.1).continuousAt.continuousWithinAt
  have hdg : DifferentiableOn ℝ g (interior (Icc 0 t)) := fun τ hτ => by
    rw [interior_Icc] at hτ
    exact (hgd τ hτ.1.le).differentiableAt.differentiableWithinAt
  have v1 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 t) hcg hdg
    (C := -(m / 2 * lam * s ^ (q + 1))) (fun τ hτ => by
      rw [interior_Icc] at hτ
      rw [(hgd τ hτ.1.le).deriv]
      have k1 := hRlo τ hτ.1.le hτ.2.le
      have k2 : 1 ≤ Real.exp (I τ) := Real.one_le_exp (by rw [← hI0]; exact hImono hτ.1.le)
      have k3 : 0 ≤ m / 2 * lam * s ^ (q + 1) := by positivity
      nlinarith) 0 (left_mem_Icc.2 ht.le) t (right_mem_Icc.2 ht.le) ht.le
  have v2 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t) hcg hdg
    (C := -(Real.exp (I t) * ((q + 1) * M * s ^ (q + 1)))) (fun τ hτ => by
      rw [interior_Icc] at hτ
      rw [(hgd τ hτ.1.le).deriv]
      have k1 := hRup τ hτ.1.le hτ.2.le
      have k2 : Real.exp (I τ) ≤ Real.exp (I t) := Real.exp_le_exp.2 (hImono hτ.2.le)
      have k3 : 0 ≤ (q + 1) * M * s ^ (q + 1) := by positivity
      have k4 := mul_le_mul_of_nonneg_left k1 (Real.exp_pos (I τ)).le
      have k5 := mul_le_mul_of_nonneg_right k2 k3
      linarith) 0 (left_mem_Icc.2 ht.le) t (right_mem_Icc.2 ht.le) ht.le
  rw [hg0] at v1 v2
  have hgt : g t = Real.exp (I t) * (α t s - α t 0) := rfl
  rw [hgt] at v1 v2
  constructor <;> nlinarith

/-! Data and kernels. -/
noncomputable def gg (θ : ℝ) : ℝ := Real.sin θ * Real.smoothTransition (2 * Real.cos θ)
noncomputable def ker (z : ℝ) : ℝ := Real.smoothTransition (z + 1) - Real.smoothTransition z

lemma gg_smooth : ContDiff ℝ ∞ gg := by
  unfold gg
  exact Real.contDiff_sin.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul Real.contDiff_cos))
lemma gg_abs (θ : ℝ) : |gg θ| ≤ 1 := by
  unfold gg
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.abs_sin_le_one θ) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)
lemma gg_sin {θ : ℝ} (h : 1 / 2 ≤ Real.cos θ) : gg θ = Real.sin θ := by
  unfold gg; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
lemma gg_zero {θ : ℝ} (h : Real.cos θ ≤ 0) : gg θ = 0 := by
  unfold gg; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
lemma gg_per : Function.Periodic gg (2 * Real.pi) := fun θ => by
  simp [gg, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma ker_smooth : ContDiff ℝ ∞ ker := by
  unfold ker
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff
lemma ker_nonneg (z : ℝ) : 0 ≤ ker z :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))
lemma ker_zero {z : ℝ} (h : 1 ≤ |z|) : ker z = 0 := by
  unfold ker
  rcases le_abs.1 h with h | h
  · rw [Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le (by linarith),
      sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma ker_int {H : ℝ → ℝ} (hc : Continuous H) (hp : Function.Periodic H 1) (a : ℝ) :
    ∫ u, ker (a - u) * H u = ∫ u in (0:ℝ)..1, H u := by
  have e1 : ∫ u, ker (a - u) * H u = ∫ z, ker z * H (a - z) := by
    rw [← integral_sub_left_eq_self (fun z => ker z * H (a - z)) volume a]
    simp
  set T := Real.smoothTransition with hT
  have hTc : Continuous T := Real.smoothTransition.continuous
  set Q : ℝ → ℝ := fun z => H (a - z) with hQ
  have hQc : Continuous Q := by fun_prop
  have hQp : Function.Periodic Q 1 := fun z => by
    have := hp (a - (z + 1))
    simp only [hQ]; rw [← this]; congr 1; ring
  have hii : ∀ x y, IntervalIntegrable (fun z => T z * Q z) volume x y := fun x y =>
    (hTc.mul hQc).intervalIntegrable x y
  have e2 : ∫ z, ker z * Q z = ∫ z in (-1:ℝ)..1, ker z * Q z := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro z hz
    by_contra hcon
    apply hz
    have : 1 ≤ |z| := by
      by_contra hh
      push Not at hh
      have := abs_lt.1 hh
      exact hcon ⟨this.1, this.2.le⟩
    simp [ker_zero this]
  have e3 : ∫ z in (-1:ℝ)..1, ker z * Q z
      = (∫ z in (-1:ℝ)..1, T (z + 1) * Q (z + 1)) - ∫ z in (-1:ℝ)..1, T z * Q z := by
    rw [← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hii _ _)]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [hQp z, ker, ← hT]; ring
  have e4 : (∫ z in (-1:ℝ)..1, T (z + 1) * Q (z + 1)) = ∫ z in (0:ℝ)..2, T z * Q z := by
    rw [intervalIntegral.integral_comp_add_right (fun z => T z * Q z)]; norm_num
  have e5 := intervalIntegral.integral_add_adjacent_intervals (hii 0 1) (hii 1 2)
  have e6 := intervalIntegral.integral_add_adjacent_intervals (hii (-1) 0) (hii 0 1)
  have e7 : ∫ z in (-1:ℝ)..0, T z * Q z = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro z hz
      rw [uIcc_of_le (by norm_num)] at hz
      simp [hT, Real.smoothTransition.zero_of_nonpos hz.2]
  have e8 : ∫ z in (1:ℝ)..2, T z * Q z = ∫ z in (1:ℝ)..2, Q z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    simp [hT, Real.smoothTransition.one_of_one_le hz.1]
  have e9 : ∫ z in (1:ℝ)..2, Q z = ∫ z in (0:ℝ)..1, H z := by
    have q1 := hQp.intervalIntegral_add_eq 1 0
    have q2 := hp.intervalIntegral_add_eq (a - 1) 0
    norm_num at q1 q2
    have q3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) H a
    rw [sub_zero] at q3
    rw [q1, ← q2]; exact q3
  rw [e1, e2, e3, e4]; linarith

lemma ker_int_one (a : ℝ) : ∫ u, ker (a - u) = 1 := by
  have := ker_int (H := fun _ => (1:ℝ)) continuous_const (fun _ => rfl) a
  simpa using this

noncomputable def Jper {n : ℕ} (x : Space n) : ℝ := ∏ i, ker (x i)

lemma Jper_int {n : ℕ} (i0 : Fin n) {H : ℝ → ℝ} (hc : Continuous H)
    (hp : Function.Periodic H 1) (x : Space n) :
    ∫ y : Space n, Jper (x - y) * H (y i0) = ∫ u in (0:ℝ)..1, H u := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have e1 : ∀ y : Fin n → ℝ, Jper (x - WithLp.toLp 2 y) * H ((WithLp.toLp 2 y : Space n) i0)
      = ∏ i, (ker (x i - y i) * (if i = i0 then H (y i) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i0]
    simp [Jper]
  simp_rw [e1]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i (u:ℝ) => ker (x i - u) * (if i = i0 then H u else 1))]
  rw [Finset.prod_eq_single i0]
  · simp only [if_true]; exact ker_int hc hp _
  · intro i _ hi
    simp only [if_neg hi, mul_one]; exact ker_int_one _
  · simp

lemma Jper_int_one {n : ℕ} (i0 : Fin n) (x : Space n) : ∫ y : Space n, Jper (x - y) = 1 := by
  have := Jper_int i0 (H := fun _ => (1:ℝ)) continuous_const (fun _ => rfl) x
  simpa using this

lemma Jper_kernel {n : ℕ} (i0 : Fin n) : IsKernel (Jper (n := n)) where
  smooth := by
    unfold Jper
    exact contDiff_prod fun i _ => ker_smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  compactSupport := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (n:ℝ))
    intro x hx
    unfold Jper
    by_contra hne
    apply hx
    rw [mem_closedBall_zero_iff]
    have h1 : ∀ i, |x i| ≤ 1 := by
      intro i
      by_contra hh
      push Not at hh
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (ker_zero hh.le))
    have h2 : ‖x‖ ^ 2 ≤ n := by
      rw [EuclideanSpace.norm_sq_eq]
      calc _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (h1 i)
        _ = n := by simp
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast (Fin.pos i0)
    nlinarith [norm_nonneg x]
  nonneg := fun x => Finset.prod_nonneg fun i _ => ker_nonneg _
  pos_zero := by
    unfold Jper
    apply Finset.prod_pos
    intro i _
    simp [ker]
  integral_eq_one := by
    rw [← integral_sub_left_eq_self _ volume (0 : Space n)]
    exact Jper_int_one i0 0

noncomputable def dat {n : ℕ} (i0 : Fin n) (lam c : ℝ) (x : Space n) : ℝ := gg (lam * (x i0 - c))

lemma dat_eq {n : ℕ} (i0 : Fin n) (lam c : ℝ) : dat i0 lam c =
    (fun θ => gg (θ - lam * c)) ∘ (lam • (EuclideanSpace.proj (𝕜 := ℝ) i0 : Space n →L[ℝ] ℝ)) := by
  funext x; simp [dat, mul_sub]

lemma dat_smooth {n : ℕ} (i0 : Fin n) (lam c : ℝ) : ContDiff ℝ ∞ (dat i0 lam c) := by
  rw [dat_eq]
  exact (gg_smooth.comp (contDiff_id.sub contDiff_const)).comp (ContinuousLinearMap.contDiff _)

lemma per_bdd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {P : ℝ} (hP : P ≠ 0) (hp : Function.Periodic f P)
    (k : ℕ) : ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have h1 : Function.Periodic (iteratedDeriv k f) P := by
    intro x
    have h := congrFun (iteratedDeriv_comp_add_const k f P) x
    rw [← h]; congr 1; funext z; exact hp z
  have h2 : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (h1.isBounded_of_continuous hP h2).exists_norm_le
  exact ⟨M, fun x => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hM _ (mem_range_self x)⟩

lemma dat_bdd {n : ℕ} (i0 : Fin n) (lam c : ℝ) (k : ℕ) :
    ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (dat (n := n) i0 lam c) x‖ ≤ M := by
  have hs : ContDiff ℝ ∞ (fun θ => gg (θ - lam * c)) :=
    gg_smooth.comp (contDiff_id.sub contDiff_const)
  obtain ⟨M, hM⟩ := per_bdd hs (P := 2 * Real.pi) (by positivity) (fun θ => by
    show gg (θ + 2 * Real.pi - lam * c) = gg (θ - lam * c)
    rw [← gg_per (θ - lam * c)]; congr 1; ring) k
  set L := (lam • (EuclideanSpace.proj (𝕜 := ℝ) i0 : Space n →L[ℝ] ℝ)) with hL
  refine ⟨M * ‖L‖ ^ k, fun x => ?_⟩
  rw [dat_eq, ContinuousLinearMap.iteratedFDeriv_comp_right _ hs _ (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := hM (L x)
  gcongr

lemma assemble {n : ℕ} (i0 : Fin n) {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) {Ω : Set (Space n)}
    (hΩ : IsOpen Ω) {x₀ : Space n} (hx₀ : x₀ ∈ Ω) {lam : ℝ} (hlam : 0 < lam) (J : Space n → ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hat : 0 < μ.real {0})
    (hJ : ∀ G : ℝ → ℝ, Continuous G → ∀ x ∈ Ω,
      ∫ y in Ω, J (x - y) * G (dat i0 lam (x₀ i0) y) = ∫ σ, G σ ∂μ) :
    ∃ u : Space n → ℝ → ℝ, IsSolution p J Ω (dat i0 lam (x₀ i0)) u ∧
      ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r → ∀ α : ℝ≥0, p - 2 < α →
        ¬ IsC1Holder α (fun x => u x t) (Metric.ball x₀ r ∩ Ω) := by
  have hq : 0 < p - 2 := by linarith
  have hq1 : p - 2 < 1 := by linarith
  set q := p - 2 with hqdef
  obtain ⟨α, hα, h0, h1⟩ := flow_exists hq μ
  set w := dat i0 lam (x₀ i0) with hw
  have hwc : Continuous w := (dat_smooth i0 lam (x₀ i0)).continuous
  refine ⟨fun x t => α t (w x), ⟨?_, ⟨1, fun x _ t ht => flow_bdd hq h0 h1 _ ht⟩, ?_, ?_⟩, ?_⟩
  · apply Continuous.continuousOn
    exact (hα.comp continuous_snd).eval (hwc.comp continuous_fst)
  · intro x _
    have := abs_le.1 (gg_abs (lam * (x i0 - x₀ i0)))
    show α 0 (w x) = w x
    rw [h0]; exact cl_eq this.1 this.2
  · intro x hx t ht
    refine (h1 t (w x)).congr_deriv ?_
    have hG : Continuous fun σ => phi q (α t σ - α t (w x)) :=
      (phi_cont hq).comp ((α t).continuous.sub continuous_const)
    have := hJ _ hG x hx
    unfold zeroOrderPLaplacian
    refine Eq.trans ?_ this.symm
    apply integral_congr_ae
    exact ae_of_all _ fun σ => psi_eq (flow_abs_diff hq h0 h1 _ _ ht.le)
  · intro t ht r hr β hβ hC
    obtain ⟨hdiff, C, hhol⟩ := hC
    set f : Space n → ℝ := fun x => α t (w x) with hf
    have hopen : IsOpen (Metric.ball x₀ r ∩ Ω) := Metric.isOpen_ball.inter hΩ
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen x₀ ⟨Metric.mem_ball_self hr, hx₀⟩
    set v : Space n := lam⁻¹ • EuclideanSpace.single i0 (1:ℝ) with hv
    have hwv : ∀ s : ℝ, w (x₀ + s • v) = gg s := by
      intro s
      simp only [hw, dat, hv]
      congr 1
      simp
      field_simp
    have hcos : ∀ᶠ s in 𝓝[>] (0:ℝ), 1 / 2 ≤ Real.cos s := by
      have h := (Real.continuous_cos.tendsto 0).eventually
        (lt_mem_nhds (show (1/2:ℝ) < Real.cos 0 by rw [Real.cos_zero]; norm_num))
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun s hs => hs.le
    have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), s * ‖v‖ < ρ := by
      have hc : Continuous fun s : ℝ => s * ‖v‖ := by fun_prop
      have h := (hc.tendsto 0).eventually (gt_mem_nhds (show (0:ℝ) * ‖v‖ < ρ by simpa using hρ))
      exact h.filter_mono nhdsWithin_le_nhds
    have hsin : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have := Real.continuous_sin.tendsto 0
        rw [Real.sin_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
        exact Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    obtain ⟨e, c, C1, he, hc, hev⟩ := flow_rough hq hq1 hat hα h0 h1 ht
    refine real_contra (q := q) (α := β) (e := e) (c := c * (1 / 2) ^ (q + 1)) (C := |C1| + 1)
      (C2 := C * ‖v‖ ^ (β:ℝ) * ‖v‖) (A := fderiv ℝ f x₀ v) hq hβ he (by positivity)
      (fun s => α t (Real.sin s) - α t 0) ?_ ?_
    · filter_upwards [hsin.eventually hev, self_mem_nhdsWithin,
        Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs1 hs hs2
      have hs : 0 < s := hs
      have a1 := Real.sin_lt hs
      have a2 := Real.sin_gt_sub_cube hs
      have a3 : s ^ 3 ≤ s := by nlinarith [hs2.2, mul_pos hs hs]
      have a4 : 1 / 2 * s ≤ Real.sin s := by linarith
      have a5 : (1 / 2) ^ (q + 1) * s ^ (q + 1) ≤ (Real.sin s) ^ (q + 1) := by
        rw [← Real.mul_rpow (by norm_num) hs.le]
        exact Real.rpow_le_rpow (by positivity) a4 (by linarith)
      have a6 : (Real.sin s) ^ (q + 1) ≤ s ^ (q + 1) :=
        Real.rpow_le_rpow (by linarith) a1.le (by linarith)
      have a7 : s ^ 3 ≤ s ^ (q + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hs hs2.2.le (by push_cast; linarith)
      have a8 : 0 ≤ (Real.sin s) ^ (q + 1) := Real.rpow_nonneg (by linarith) _
      have a9 : C1 * (Real.sin s) ^ (q + 1) ≤ |C1| * s ^ (q + 1) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C1) a8).trans (by gcongr)
      have a10 := mul_le_mul_of_nonneg_left a5 hc.le
      have a11 : 0 < s ^ 3 := by positivity
      constructor
      · linarith [hs1.1]
      · linarith [hs1.2]
    · filter_upwards [hcos, hsmall, self_mem_nhdsWithin] with s hs1 hs2 hs
      have hs : 0 < s := hs
      have hsub : Metric.closedBall x₀ (s * ‖v‖) ⊆ Metric.ball x₀ r ∩ Ω :=
        (Metric.closedBall_subset_ball hs2).trans hball
      have hx0m : x₀ ∈ Metric.closedBall x₀ (s * ‖v‖) :=
        Metric.mem_closedBall_self (by positivity)
      have hnv : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      have key := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
        (φ := fderiv ℝ f x₀) (C := C * (s * ‖v‖) ^ (β:ℝ))
        (s := Metric.closedBall x₀ (s * ‖v‖)) (x := x₀) (y := x₀ + s • v)
        (fun x hx => (hdiff x (hsub hx)).differentiableAt (hopen.mem_nhds (hsub hx)))
        (fun x hx => by
          rw [← dist_eq_norm]
          refine (hhol.dist_le (hsub hx) (hsub hx0m)).trans ?_
          have := Metric.mem_closedBall.1 hx
          gcongr) (convex_closedBall _ _) hx0m
        (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hnv])
      rw [add_sub_cancel_left, hnv, Real.norm_eq_abs, map_smul, smul_eq_mul] at key
      have f1 : f (x₀ + s • v) = α t (Real.sin s) := by
        simp only [hf]; rw [hwv, gg_sin hs1]
      have f2 : f x₀ = α t 0 := by
        have := hwv 0
        rw [zero_smul, add_zero] at this
        simp only [hf]; rw [this, gg_sin (by rw [Real.cos_zero]; norm_num), Real.sin_zero]
      rw [f1, f2, mul_comm s] at key
      refine key.trans_eq ?_
      rw [Real.mul_rpow hs.le (norm_nonneg _), Real.rpow_add_one hs.ne']; ring

lemma case_univ {n : ℕ} (i0 : Fin n) {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) :
    ∃ (J u₀ : Space n → ℝ) (u : Space n → ℝ → ℝ) (x₀ : Space n),
      IsKernel J ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ (univ : Set (Space n)), κ ≤ ∫ y in univ, J (x - y)) ∧
      ContDiff ℝ ∞ u₀ ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ M) ∧
      IsSolution p J univ u₀ u ∧
      x₀ ∈ (univ : Set (Space n)) ∧
      ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r → ∀ α : ℝ≥0, p - 2 < α →
        ¬ IsC1Holder α (fun x => u x t) (Metric.ball x₀ r ∩ univ) := by
  have hpi := Real.pi_pos
  set h : ℝ → ℝ := fun a => gg (2 * Real.pi * (a - (0 : Space n) i0)) with hh
  have hhc : Continuous h := gg_smooth.continuous.comp (by fun_prop)
  set μ : Measure ℝ := (volume.restrict (Ioc (0:ℝ) 1)).map h with hμ
  have hat : 0 < μ.real {0} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [hμ, Measure.map_apply hhc.measurable (measurableSet_singleton 0),
      Measure.restrict_apply (hhc.measurable (measurableSet_singleton 0))]
    refine lt_of_lt_of_le ?_ (measure_mono (show Icc (1/4:ℝ) (3/4) ⊆ _ from ?_))
    · rw [Real.volume_Icc]; norm_num
    · intro a ha
      refine ⟨?_, by linarith [ha.1], by linarith [ha.2]⟩
      show h a = 0
      simp only [hh]
      apply gg_zero
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · simp; nlinarith [ha.1]
      · simp; nlinarith [ha.2]
  obtain ⟨u, h1, h2⟩ := assemble i0 hp2 hp3 isOpen_univ (mem_univ (0 : Space n))
    (lam := 2 * Real.pi) (by positivity) Jper μ hat (by
      intro G hG x _
      rw [Measure.restrict_univ]
      have hper : Function.Periodic (fun a => G (h a)) 1 := by
        intro a
        simp only [hh]
        congr 1
        rw [← gg_per (2 * Real.pi * (a - (0 : Space n) i0))]; congr 1; ring
      have := Jper_int i0 (hG.comp hhc) hper x
      refine Eq.trans this ?_
      rw [hμ, integral_map hhc.aemeasurable hG.aestronglyMeasurable,
        intervalIntegral.integral_of_le zero_le_one]
      rfl)
  exact ⟨Jper, _, u, 0, Jper_kernel i0, ⟨1, one_pos, fun x _ => by
    rw [Measure.restrict_univ, Jper_int_one i0 x]⟩, dat_smooth _ _ _, dat_bdd _ _ _, h1,
    mem_univ _, h2⟩

lemma case_bdd {n : ℕ} (i0 : Fin n) {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) {Ω : Set (Space n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ (J u₀ : Space n → ℝ) (u : Space n → ℝ → ℝ) (x₀ : Space n),
      IsKernel J ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Ω, κ ≤ ∫ y in Ω, J (x - y)) ∧
      ContDiff ℝ ∞ u₀ ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ M) ∧
      IsSolution p J Ω u₀ u ∧
      x₀ ∈ Ω ∧
      ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r → ∀ α : ℝ≥0, p - 2 < α →
        ¬ IsC1Holder α (fun x => u x t) (Metric.ball x₀ r ∩ Ω) := by
  have hpi := Real.pi_pos
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hb
  have hfin : volume Ω < ⊤ := hb.measure_lt_top
  set lam := 2 * Real.pi / ρ with hlam
  have hlam0 : 0 < lam := by positivity
  let b : ContDiffBump (0 : Space n) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set k : ℝ := (∫ x, b x)⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 b.integral_pos
  have hJc : ∀ x ∈ Ω, ∀ y ∈ Ω, b.normed volume (x - y) = k := by
    intro x hx y hy
    have : b (x - y) = 1 := by
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      show dist x y ≤ |R| + 1
      linarith [hR hx hy, le_abs_self R]
    rw [ContDiffBump.normed_def, this, one_div]
  set w := dat (n := n) i0 lam (x₀ i0) with hw
  have hwc : Continuous w := (dat_smooth i0 lam (x₀ i0)).continuous
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  set μ : Measure ℝ := ENNReal.ofReal k • (volume.restrict Ω).map w with hμ
  have : IsFiniteMeasure μ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hat : 0 < μ.real {0} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [hμ, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_pos (by simpa using hk0) (ne_of_gt ?_)
    rw [Measure.map_apply hwc.measurable (measurableSet_singleton 0),
      Measure.restrict_apply (hwc.measurable (measurableSet_singleton 0))]
    have hcc : Continuous fun y : Space n => Real.cos (lam * (y i0 - x₀ i0)) := by fun_prop
    have hVo : IsOpen ({y : Space n | Real.cos (lam * (y i0 - x₀ i0)) < 0} ∩ Ω) :=
      (isOpen_lt hcc continuous_const).inter hΩ
    refine lt_of_lt_of_le (hVo.measure_pos volume ⟨x₀ + (ρ / 2) • EuclideanSpace.single i0 (1:ℝ),
      ?_, hball ?_⟩) (measure_mono (inter_subset_inter_left _ ?_))
    · have : lam * ((x₀ + (ρ / 2) • EuclideanSpace.single i0 (1:ℝ) : Space n) i0 - x₀ i0)
          = Real.pi := by
        simp [hlam]; field_simp
      simp only [mem_setOf_eq]
      rw [this, Real.cos_pi]; norm_num
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, EuclideanSpace.norm_single,
        norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · intro y hy
      exact gg_zero (le_of_lt hy)
  obtain ⟨u, h1, h2⟩ := assemble i0 hp2 hp3 hΩ hx₀ hlam0 (b.normed volume) μ hat (by
      intro G hG x hx
      rw [setIntegral_congr_fun (g := fun y => k * G (w y)) hΩ.measurableSet
        (fun y hy => by simp only [hJc x hx y hy]; rfl)]
      rw [integral_const_mul, hμ, integral_smul_measure,
        integral_map hwc.aemeasurable hG.aestronglyMeasurable, ENNReal.toReal_ofReal hk0.le]
      rfl)
  refine ⟨b.normed volume, w, u, x₀, ⟨b.contDiff_normed, b.hasCompactSupport_normed,
    fun x => b.nonneg_normed x, ?_, b.integral_normed⟩, ⟨k * volume.real Ω, ?_, ?_⟩,
    dat_smooth _ _ _, dat_bdd _ _ _, h1, hx₀, h2⟩
  · have := hJc x₀ hx₀ x₀ hx₀
    rw [sub_self] at this
    rw [this]; exact hk0
  · have : 0 < volume.real Ω :=
      ENNReal.toReal_pos (hΩ.measure_pos volume ⟨x₀, hx₀⟩).ne' hfin.ne
    positivity
  · intro x hx
    rw [setIntegral_congr_fun (g := fun _ => k) hΩ.measurableSet (fun y hy => hJc x hx y hy)]
    rw [setIntegral_const, smul_eq_mul, mul_comm]


end OMA.P_arxiv_2404_00479_c2

open OMA.P_arxiv_2404_00479_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00479_c2.main := by
  intro n hn p hp2 hp3 Ω hΩ
  have i0 : Fin n := ⟨0, hn⟩
  rcases hΩ with rfl | ⟨h1, h2, h3⟩
  · exact case_univ i0 hp2 hp3
  · exact case_bdd i0 hp2 hp3 h1 h2 h3

