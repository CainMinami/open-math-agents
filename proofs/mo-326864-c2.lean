import OMAStatements.S_mo_326864_c2

/-!
The statement is by @mjkang-estrella. This proof was written independently of theirs.

Earlier work: siddsg7 gave a written proof of the spectral case, Part 1 (c), and of a criterion in
`C(X)`, in a comment of 9 December 2026 on issue 186197 of this repository. That comment does not
contain Part 1 (a) and (b) for general `K` on `L¹`, or Part 2. The argument for (c) below is a
different one.

Part 1. The operator is monotone for every `θ ≠ 0`. A fixed point for one coefficient, rescaled by
two constants, gives a lower and an upper solution for any other coefficient, and iteration from the
upper solution decreases to a fixed point in `L¹`. For `r(K) < 1` the upper solution is a Neumann
series.

Part 2. `K f (x) = f (2 x - x²) / 4`, `θ = 2`, `ξ x = 1 + x`. For a fixed point `g` the function
`s = √g` satisfies `s x = ξ x + s (2 x - x²) / 2`, and differentiating at `0` gives `s' = 1 + s'`.
-/

open MeasureTheory Filter Set Topology
namespace FixPt
open OMA.S_mo_326864_c2

/-- The right-hand side of the equation. -/
noncomputable def Γ (θ c k : ℝ) : ℝ := (c + k ^ (1 / θ)) ^ θ

lemma Γ_pos {θ c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) : 0 < Γ θ c k :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hc (Real.rpow_nonneg hk _)) _

lemma Γ_mono {θ c k k' : ℝ} (hθ : θ ≠ 0) (hc : 0 < c) (hk : 0 ≤ k) (hk0 : θ < 0 → k ≠ 0)
    (h : k ≤ k') : Γ θ c k ≤ Γ θ c k' := by
  unfold Γ
  have h1 := Real.rpow_nonneg hk (1 / θ)
  have h2 := Real.rpow_nonneg (hk.trans h) (1 / θ)
  rcases lt_or_gt_of_ne hθ with h0 | h0
  · have hkp : 0 < k := lt_of_le_of_ne hk (hk0 h0).symm
    have h3 : k' ^ (1 / θ) ≤ k ^ (1 / θ) :=
      Real.rpow_le_rpow_of_nonpos hkp h (one_div_nonpos.mpr h0.le)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) h0.le
  · have h3 : k ^ (1 / θ) ≤ k' ^ (1 / θ) := Real.rpow_le_rpow hk h (one_div_pos.mpr h0).le
    exact Real.rpow_le_rpow (by linarith) (by linarith) h0.le

lemma Γ_scale {θ c k t : ℝ} (hθ : θ ≠ 0) (hc : 0 < c) (hk : 0 ≤ k) (ht : 0 < t) :
    Γ θ (t * c) (t ^ θ * k) = t ^ θ * Γ θ c k := by
  unfold Γ
  have h1 := Real.rpow_nonneg hk (1 / θ)
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hk, ← Real.rpow_mul ht.le, mul_one_div_cancel hθ,
    Real.rpow_one, ← mul_add, Real.mul_rpow ht.le (by linarith)]

lemma Γ_coef_pos {θ c c' k : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hk : 0 ≤ k) (h : c ≤ c') :
    Γ θ c k ≤ Γ θ c' k := by
  have h1 := Real.rpow_nonneg hk (1 / θ)
  exact Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
lemma Γ_coef_neg {θ c c' k : ℝ} (hθ : θ < 0) (hc : 0 < c) (hk : 0 ≤ k) (h : c ≤ c') :
    Γ θ c' k ≤ Γ θ c k := by
  have h1 := Real.rpow_nonneg hk (1 / θ)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hθ.le

section L1
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

lemma K_mono (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) {f g : Lp ℝ 1 μ} (h : f ≤ g) : K f ≤ K g := by
  have := hK (g - f) (sub_nonneg.mpr h)
  rw [map_sub] at this
  exact sub_nonneg.mp this

lemma int (f : Lp ℝ 1 μ) : Integrable f μ := L1.integrable_coeFn f

lemma dist_int {u v : Lp ℝ 1 μ} (h : u ≤ v) : dist u v = ∫ x, v x ∂μ - ∫ x, u x ∂μ := by
  rw [dist_comm, dist_eq_norm, L1.norm_eq_integral_norm, ← integral_sub (int v) (int u)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v u, (Lp.coeFn_le u v).mpr h] with x h1 h2
  rw [h1, Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr h2)]

/-- Iteration between a lower and an upper solution. -/
lemma iter (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) {θ : ℝ} (hθ : θ ≠ 0) {ξ : X → ℝ}
    (hξ : Measurable ξ) (hξ0 : ∀ x, 0 < ξ x) {lo up : Lp ℝ 1 μ} (hle : lo ≤ up)
    (hlo : ∀ᵐ x ∂μ, 0 ≤ K lo x ∧ (θ < 0 → K lo x ≠ 0))
    (hsub : ∀ᵐ x ∂μ, lo x ≤ Γ θ (ξ x) (K lo x)) (hsup : ∀ᵐ x ∂μ, Γ θ (ξ x) (K up x) ≤ up x) :
    ∃ g, IsFixedL1 K θ ξ g := by
  have good : ∀ h : Lp ℝ 1 μ, lo ≤ h → ∀ᵐ x ∂μ, 0 ≤ K h x ∧ (θ < 0 → K h x ≠ 0) := by
    intro h hh
    filter_upwards [hlo, (Lp.coeFn_le _ _).mpr (K_mono hK hh)] with x h1 h2
    refine ⟨h1.1.trans h2, fun h0 => ?_⟩
    exact (lt_of_lt_of_le (lt_of_le_of_ne h1.1 (h1.2 h0).symm) h2).ne'
  have gmono : ∀ u v : Lp ℝ 1 μ, lo ≤ u → u ≤ v →
      ∀ᵐ x ∂μ, Γ θ (ξ x) (K u x) ≤ Γ θ (ξ x) (K v x) := by
    intro u v hu huv
    filter_upwards [good u hu, (Lp.coeFn_le _ _).mpr (K_mono hK huv)] with x h1 h2
    exact Γ_mono hθ (hξ0 x) h1.1 h1.2 h2
  have hex : ∀ h : Lp ℝ 1 μ, ∃ h' : Lp ℝ 1 μ, lo ≤ h → h ≤ up →
      (h' =ᵐ[μ] fun x => Γ θ (ξ x) (K h x)) ∧ lo ≤ h' ∧ h' ≤ up := by
    intro h
    by_cases hh : lo ≤ h ∧ h ≤ up
    · have b1 : ∀ᵐ x ∂μ, lo x ≤ Γ θ (ξ x) (K h x) := by
        filter_upwards [hsub, gmono lo h le_rfl hh.1] with x h1 h2 using h1.trans h2
      have b2 : ∀ᵐ x ∂μ, Γ θ (ξ x) (K h x) ≤ up x := by
        filter_upwards [hsup, gmono h up hh.1 hh.2] with x h1 h2 using h2.trans h1
      have hm : AEStronglyMeasurable (fun x => Γ θ (ξ x) (K h x)) μ := by
        have h1 : AEMeasurable (fun x => K h x) μ := (Lp.aestronglyMeasurable (K h)).aemeasurable
        exact ((hξ.aemeasurable.add (h1.pow_const _)).pow_const _).aestronglyMeasurable
      have hi : Integrable (fun x => Γ θ (ξ x) (K h x)) μ := by
        refine ((int lo).norm.add (int up).norm).mono' hm ?_
        filter_upwards [b1, b2] with x h1 h2
        simp only [Pi.add_apply, Real.norm_eq_abs]
        rw [abs_le]
        have := neg_abs_le (lo x)
        have := le_abs_self (up x)
        have := abs_nonneg (lo x)
        have := abs_nonneg (up x)
        constructor <;> linarith
      refine ⟨hi.toL1 _, fun _ _ => ⟨hi.coeFn_toL1, ?_, ?_⟩⟩
      · rw [← Lp.coeFn_le]
        filter_upwards [hi.coeFn_toL1, b1] with x h1 h2
        rw [h1]; exact h2
      · rw [← Lp.coeFn_le]
        filter_upwards [hi.coeFn_toL1, b2] with x h1 h2
        rw [h1]; exact h2
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
  choose Φ hΦ using hex
  let h : ℕ → Lp ℝ 1 μ := fun n => Φ^[n] up
  have hs : ∀ n, h (n + 1) = Φ (h n) := fun n => Function.iterate_succ_apply' _ _ _
  have hr : ∀ n, lo ≤ h n ∧ h n ≤ up := by
    intro n
    induction n with
    | zero => exact ⟨hle, le_rfl⟩
    | succ n ih => rw [hs]; exact (hΦ _ ih.1 ih.2).2
  have hstep : ∀ n, h (n + 1) =ᵐ[μ] fun x => Γ θ (ξ x) (K (h n) x) := by
    intro n
    have h1 := (hΦ _ (hr n).1 (hr n).2).1
    rw [← hs n] at h1
    exact h1
  have hanti : ∀ n, h (n + 1) ≤ h n := by
    intro n
    induction n with
    | zero => exact (hr 1).2
    | succ n ih =>
      rw [← Lp.coeFn_le]
      filter_upwards [hstep (n + 1), hstep n, gmono _ _ (hr (n + 1)).1 ih] with x h1 h2 h3
      rw [h1, h2]; exact h3
  have ha : Antitone h := antitone_nat_of_succ_le hanti
  let a : ℕ → ℝ := fun n => ∫ x, h n x ∂μ
  have imono : ∀ u v : Lp ℝ 1 μ, u ≤ v → ∫ x, u x ∂μ ≤ ∫ x, v x ∂μ := fun u v huv =>
    integral_mono_ae (int u) (int v) ((Lp.coeFn_le u v).mpr huv)
  have haa : Antitone a := fun n m hnm => imono _ _ (ha hnm)
  have hac : CauchySeq a :=
    (tendsto_atTop_ciInf haa ⟨∫ x, lo x ∂μ, by
      rintro _ ⟨n, rfl⟩; exact imono _ _ (hr n).1⟩).cauchySeq
  have hc : CauchySeq h := by
    rw [Metric.cauchySeq_iff'] at hac ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hac ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_int (ha hn)]
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (haa hn))] at h1
    exact h1
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  have hlog : lo ≤ g := ge_of_tendsto' hg fun n => (hr n).1
  refine ⟨g, ?_⟩
  have hg1 : Tendsto (fun n => h (n + 1)) atTop (𝓝 g) := hg.comp (tendsto_add_atTop_nat 1)
  obtain ⟨n1, hn1, t1⟩ := (tendstoInMeasure_of_tendsto_Lp hg1).exists_seq_tendsto_ae
  have hKg : Tendsto (fun i => K (h (n1 i))) atTop (𝓝 (K g)) :=
    (K.continuous.tendsto g).comp (hg.comp hn1.tendsto_atTop)
  obtain ⟨n2, hn2, t2⟩ := (tendstoInMeasure_of_tendsto_Lp hKg).exists_seq_tendsto_ae
  have heq : ∀ᵐ x ∂μ, ∀ n, h (n + 1) x = Γ θ (ξ x) (K (h n) x) := by
    rw [ae_all_iff]
    exact hstep
  filter_upwards [t1, t2, heq, good g hlog] with x h1 h2 h3 h4
  refine ⟨h4.1, h4.2, ?_⟩
  have l1 : Tendsto (fun i => h (n1 (n2 i) + 1) x) atTop (𝓝 (g x)) := h1.comp hn2.tendsto_atTop
  have l2 : Tendsto (fun i => Γ θ (ξ x) (K (h (n1 (n2 i))) x)) atTop (𝓝 (Γ θ (ξ x) (K g x))) := by
    unfold Γ
    have hp : K g x ≠ 0 ∨ 0 ≤ 1 / θ := by
      rcases lt_or_gt_of_ne hθ with h0 | h0
      · exact Or.inl (h4.2 h0)
      · exact Or.inr (one_div_pos.mpr h0).le
    refine ((tendsto_const_nhds.add (h2.rpow_const hp))).rpow_const (Or.inl ?_)
    have := Real.rpow_nonneg h4.1 (1 / θ)
    have := hξ0 x
    linarith
  refine tendsto_nhds_unique l1 (l2.congr fun i => ?_)
  exact (h3 _).symm

/-- A fixed point for one coefficient gives one for any other. -/
lemma transfer (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) {θ : ℝ} (hθ : θ ≠ 0) {ξ ξ' : X → ℝ}
    (hξ' : Measurable ξ') {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (h1 : ∀ x, m ≤ ξ x ∧ ξ x ≤ M)
    (h2 : ∀ x, m ≤ ξ' x ∧ ξ' x ≤ M) (h : ∃ g, IsFixedL1 K θ ξ g) : ∃ g, IsFixedL1 K θ ξ' g := by
  obtain ⟨g, hg⟩ := h
  have hM : 0 < M := hm.trans_le hmM
  have p1 : 0 < m / M := div_pos hm hM
  have p2 : 0 < M / m := div_pos hM hm
  have r1 : ∀ x, m / M * ξ x ≤ ξ' x := fun x => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    have := h1 x; have := h2 x; nlinarith
  have r2 : ∀ x, ξ' x ≤ M / m * ξ x := fun x => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    have := h1 x; have := h2 x; nlinarith
  have le12 : m / M ≤ M / m := by rw [div_le_div_iff₀ hM hm]; nlinarith
  have hsm : ∀ c : ℝ, K (c • g) =ᵐ[μ] fun x => c * K g x := by
    intro c; rw [map_smul]; filter_upwards [Lp.coeFn_smul c (K g)] with x hx
    rw [hx]; rfl
  have hgm : ∀ c : ℝ, (c • g : Lp ℝ 1 μ) =ᵐ[μ] fun x => c * g x := by
    intro c; filter_upwards [Lp.coeFn_smul c g] with x hx
    rw [hx]; rfl
  have hξ0 : ∀ x, 0 < ξ x := fun x => hm.trans_le (h1 x).1
  have hξ0' : ∀ x, 0 < ξ' x := fun x => hm.trans_le (h2 x).1
  -- the two rescalings
  obtain ⟨t, t', ht, ht', htt, hlow, hupp⟩ : ∃ t t' : ℝ, 0 < t ∧ 0 < t' ∧ t ^ θ ≤ t' ^ θ ∧
      (∀ x k, 0 ≤ k → Γ θ (t * ξ x) k ≤ Γ θ (ξ' x) k) ∧
      (∀ x k, 0 ≤ k → Γ θ (ξ' x) k ≤ Γ θ (t' * ξ x) k) := by
    rcases lt_or_gt_of_ne hθ with h0 | h0
    · exact ⟨M / m, m / M, p2, p1, Real.rpow_le_rpow_of_nonpos p1 le12 h0.le,
        fun x k hk => Γ_coef_neg h0 (hξ0' x) hk (r2 x),
        fun x k hk => Γ_coef_neg h0 (mul_pos p1 (hξ0 x)) hk (r1 x)⟩
    · exact ⟨m / M, M / m, p1, p2, Real.rpow_le_rpow p1.le le12 h0.le,
        fun x k hk => Γ_coef_pos h0 (mul_pos p1 (hξ0 x)) hk (r1 x),
        fun x k hk => Γ_coef_pos h0 (hξ0' x) hk (r2 x)⟩
  have q : 0 < t ^ θ := Real.rpow_pos_of_pos ht _
  have q' : 0 < t' ^ θ := Real.rpow_pos_of_pos ht' _
  refine iter hK hθ hξ' hξ0' (lo := t ^ θ • g) (up := t' ^ θ • g) ?_ ?_ ?_ ?_
  · rw [← Lp.coeFn_le]
    filter_upwards [hg, hgm (t ^ θ), hgm (t' ^ θ)] with x a1 a2 a3
    rw [a2, a3]
    have : 0 < g x := by rw [a1.2.2]; exact Γ_pos (hξ0 x) a1.1
    exact mul_le_mul_of_nonneg_right htt this.le
  · filter_upwards [hg, hsm (t ^ θ)] with x a1 a2
    rw [a2]
    exact ⟨mul_nonneg q.le a1.1, fun h0 => mul_ne_zero q.ne' (a1.2.1 h0)⟩
  · filter_upwards [hg, hsm (t ^ θ), hgm (t ^ θ)] with x a1 a2 a3
    rw [a2, a3, a1.2.2]
    change t ^ θ * Γ θ (ξ x) (K g x) ≤ _
    rw [← Γ_scale hθ (hξ0 x) a1.1 ht]
    exact hlow x _ (mul_nonneg q.le a1.1)
  · filter_upwards [hg, hsm (t' ^ θ), hgm (t' ^ θ)] with x a1 a2 a3
    rw [a2, a3, a1.2.2]
    change _ ≤ t' ^ θ * Γ θ (ξ x) (K g x)
    rw [← Γ_scale hθ (hξ0 x) a1.1 ht']
    exact hupp x _ (mul_nonneg q'.le a1.1)

/-- Splitting a power of a sum. -/
lemma split_pow {θ : ℝ} (hθ : 0 < θ) {e : ℝ} (he : 1 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ θ ≤ C * a ^ θ + e * b ^ θ := by
  set d := e ^ (1 / θ) - 1 with hd
  have hd0 : 0 < d := by
    have := Real.one_lt_rpow he (one_div_pos.mpr hθ); linarith
  have hde : (1 + d) ^ θ = e := by
    rw [hd, add_sub_cancel, ← Real.rpow_mul (by linarith), one_div_mul_cancel hθ.ne', Real.rpow_one]
  refine ⟨(1 + 1 / d) ^ θ, Real.rpow_pos_of_pos (by positivity) _, fun a b ha hb => ?_⟩
  have pa := Real.rpow_nonneg ha θ
  have pb := Real.rpow_nonneg hb θ
  have pc : 0 < (1 + 1 / d) ^ θ := Real.rpow_pos_of_pos (by positivity) _
  rcases le_total a (d * b) with h | h
  · have : (a + b) ^ θ ≤ ((1 + d) * b) ^ θ :=
      Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
    rw [Real.mul_rpow (by linarith) hb, hde] at this
    have := mul_nonneg pc.le pa
    linarith
  · have h2 : b ≤ 1 / d * a := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd0]; linarith
    have : (a + b) ^ θ ≤ ((1 + 1 / d) * a) ^ θ :=
      Real.rpow_le_rpow (by linarith) (by linarith) hθ.le
    rw [Real.mul_rpow (by positivity) ha] at this
    have : 0 ≤ e * b ^ θ := mul_nonneg (by linarith) pb
    linarith

lemma spec_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E)
    (h : specRadius K < 1) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ᶠ n : ℕ in atTop, ‖K ^ n‖ ≤ s ^ n := by
  obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt h zero_lt_one)
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs1
  have hb : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => ‖K ^ n‖ ^ (1 / (n : ℝ)) := by
    refine ⟨‖K‖, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    calc ‖K ^ n‖ ^ (1 / (n : ℝ)) ≤ (‖K‖ ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le' K hn) (by positivity)
      _ = ‖K‖ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne'
  have h1 := eventually_lt_of_limsup_lt ((le_max_left _ _).trans_lt hs1) hb
  refine ⟨s, hs0, hs2, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  calc ‖K ^ n‖ = (‖K ^ n‖ ^ (1 / (n : ℝ))) ^ n := by
        rw [one_div]; exact (Real.rpow_inv_natCast_pow (norm_nonneg _) hn0.ne').symm
    _ ≤ s ^ n := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn.le n

lemma spectral [IsFiniteMeasure μ] (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) {θ : ℝ} (hθ : 0 < θ)
    {ξ : X → ℝ} (hξ : Measurable ξ) {M : ℝ} (h1 : ∀ x, 0 < ξ x ∧ ξ x ≤ M) (hM : 0 < M)
    (hr : specRadius K < 1) : ∃ g, IsFixedL1 K θ ξ g := by
  obtain ⟨s, hs0, hs1, hs⟩ := spec_bound K hr
  obtain ⟨e, he1, he2⟩ := exists_between ((one_lt_inv₀ hs0).mpr hs1)
  have hes : e * s < 1 := by
    have := mul_lt_mul_of_pos_right he2 hs0
    rwa [inv_mul_cancel₀ hs0.ne'] at this
  obtain ⟨C, hC, hsplit⟩ := split_pow hθ he1
  let w : Lp ℝ 1 μ := (integrable_const (C * M ^ θ)).toL1 _
  have hw : w =ᵐ[μ] fun _ => C * M ^ θ := Integrable.coeFn_toL1 _
  have hcM : 0 ≤ C * M ^ θ := mul_nonneg hC.le (Real.rpow_nonneg hM.le _)
  have hw0 : 0 ≤ w := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hw] with x hx
    rw [hx]; exact hcM
  let f : ℕ → Lp ℝ 1 μ := fun n => e ^ n • (K ^ n) w
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    have : 0 ≤ (K ^ n) w := by
      induction n with
      | zero => simpa using hw0
      | succ n ih => rw [pow_succ']; exact hK _ ih
    rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_smul (e ^ n) ((K ^ n) w), (Lp.coeFn_nonneg _).mpr this] with x a1 a2
    rw [a1]
    exact mul_nonneg (pow_nonneg (by linarith) n) a2
  have hfs : Summable f := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n => (e * s) ^ n * ‖w‖)
      ((summable_geometric_of_lt_one (by positivity) hes).mul_right _) ?_
    filter_upwards [hs] with n hn
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) n), mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) n)
    exact ((K ^ n).le_opNorm w).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  set up := ∑' n, f n with hup
  have hup0 : 0 ≤ up := tsum_nonneg hf0
  have hupeq : up = w + e • K up := by
    have h2 : ∀ n, f (n + 1) = e • K (f n) := by
      intro n
      simp only [f]
      rw [map_smul, smul_smul, pow_succ', pow_succ' K]; rfl
    have e1 : up = f 0 + ∑' n, f (n + 1) := hfs.tsum_eq_zero_add
    have e2 : K up = ∑' n, K (f n) := K.map_tsum hfs
    have e3 : ∑' n, e • K (f n) = e • ∑' n, K (f n) := (K.summable hfs).tsum_const_smul e
    have e4 : f 0 = w := by simp [f]
    rw [e2, ← e3, ← e4]
    refine e1.trans ?_
    rw [tsum_congr h2]
  refine iter hK hθ.ne' hξ (fun x => (h1 x).1) hup0 ?_ ?_ ?_
  · rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    rw [hx]; exact ⟨le_rfl, fun h => absurd h (not_lt.mpr hθ.le)⟩
  · rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    rw [hx]; exact (Γ_pos (h1 x).1 le_rfl).le
  · have hKup := hK up hup0
    rw [← Lp.coeFn_nonneg] at hKup
    have h3 : up =ᵐ[μ] fun x => C * M ^ θ + e * K up x := by
      have h4 : (w + e • K up : Lp ℝ 1 μ) =ᵐ[μ] fun x => C * M ^ θ + e * K up x := by
        filter_upwards [Lp.coeFn_add w (e • K up), Lp.coeFn_smul e (K up), hw] with x a1 a2 a3
        rw [a1, Pi.add_apply, a2, a3]; rfl
      rw [← hupeq] at h4; exact h4
    filter_upwards [hKup, h3] with x a1 a2
    have a1 : 0 ≤ K up x := a1
    conv_rhs => rw [a2]
    unfold Γ
    have hb := Real.rpow_nonneg a1 (1 / θ)
    refine (hsplit (ξ x) _ (h1 x).1.le hb).trans ?_
    rw [← Real.rpow_mul a1, one_div_mul_cancel hθ.ne', Real.rpow_one]
    have := Real.rpow_le_rpow (h1 x).1.le (h1 x).2 hθ.le
    nlinarith
end L1

lemma part1 (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) (ξ : X → ℝ) (hξ : Measurable ξ)
    (hS : ∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioi 0 ∧ ∀ x, ξ x ∈ S) :
    (∀ θ : ℝ, θ ≠ 0 → ∀ C C' : ℝ, 0 < C → (∀ x, C ≤ ξ x ∧ ξ x ≤ C') →
      (∃ g₀, IsFixedL1 K θ (fun _ => C) g₀) → (∃ g₁, IsFixedL1 K θ (fun _ => C') g₁) →
        ∃ g, IsFixedL1 K θ ξ g) ∧
    (∀ θ : ℝ, θ ≠ 0 → ∀ C : ℝ, 0 < C →
      ((∃ g₀, IsFixedL1 K θ (fun _ => C) g₀) ↔ ∃ g, IsFixedL1 K θ ξ g)) ∧
    (∀ θ : ℝ, 0 < θ → specRadius K ^ (1 / θ) < 1 → ∃ g, IsFixedL1 K θ ξ g) := by
  obtain ⟨m, M, hm, hmM, hb⟩ : ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x, m ≤ ξ x ∧ ξ x ≤ M := by
    obtain ⟨S, hS1, hS2, hS3⟩ := hS
    rcases isEmpty_or_nonempty X with hE | ⟨⟨x0⟩⟩
    · exact ⟨1, 1, one_pos, le_rfl, fun x => hE.elim x⟩
    · have hne : S.Nonempty := ⟨_, hS3 x0⟩
      obtain ⟨m, hm⟩ := hS1.exists_isLeast hne
      obtain ⟨M, hM⟩ := hS1.exists_isGreatest hne
      exact ⟨m, M, hS2 hm.1, hm.2 hM.1, fun x => ⟨hm.2 (hS3 x), hM.2 (hS3 x)⟩⟩
  have hb' : ∀ θ : ℝ, θ ≠ 0 → ∀ C : ℝ, 0 < C →
      ((∃ g₀, IsFixedL1 K θ (fun _ => C) g₀) ↔ ∃ g, IsFixedL1 K θ ξ g) := by
    intro θ hθ C hC
    have a1 : 0 < min m C := lt_min hm hC
    have a2 : min m C ≤ max M C := (min_le_left _ _).trans (hmM.trans (le_max_left _ _))
    have a3 : ∀ x, min m C ≤ ξ x ∧ ξ x ≤ max M C := fun x =>
      ⟨(min_le_left _ _).trans (hb x).1, (hb x).2.trans (le_max_left _ _)⟩
    have a4 : ∀ _ : X, min m C ≤ C ∧ C ≤ max M C := fun _ => ⟨min_le_right _ _, le_max_right _ _⟩
    exact ⟨transfer hK hθ hξ a1 a2 a4 a3, transfer hK hθ measurable_const a1 a2 a3 a4⟩
  refine ⟨fun θ hθ C _ hC _ h _ => (hb' θ hθ C hC).mp h, hb', fun θ hθ hr => ?_⟩
  refine spectral hK hθ hξ (fun x => ⟨hm.trans_le (hb x).1, (hb x).2⟩) (hm.trans_le hmM) ?_
  by_contra hcon
  push Not at hcon
  exact absurd (Real.one_le_rpow hcon (one_div_pos.mpr hθ).le) (not_le.mpr hr)

section C1part
local instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

lemma hd {f : C(Icc (0 : ℝ) 1, ℝ)} {F : ℝ → ℝ} {d : ℝ} {x : Icc (0 : ℝ) 1}
    (h : HasDerivWithinAt F d (Icc 0 1) x) (e : ∀ y : Icc (0 : ℝ) 1, f y = F y) :
    HasDerivWithinAt (IccExtend (zero_le_one' ℝ) f) d (Icc 0 1) x := by
  refine h.congr (fun y hy => ?_) ?_
  · rw [IccExtend_of_mem _ _ hy]; exact e ⟨y, hy⟩
  · rw [IccExtend_val]; exact e x

lemma ext_val (f : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    IccExtend (zero_le_one' ℝ) f x = f x := IccExtend_val _ _ _

/-- The map `x ↦ 2 x - x²` of `[0,1]`. -/
def φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) where
  toFun x := ⟨2 * x - x ^ 2, by
    obtain ⟨x, h0, h1⟩ := x
    constructor <;> simp only <;> nlinarith⟩
  continuous_toFun := by fun_prop

lemma φ_val (x : Icc (0 : ℝ) 1) : ((φ x : Icc (0 : ℝ) 1) : ℝ) = 2 * x - x ^ 2 := rfl

lemma φ_deriv (x : ℝ) : HasDerivWithinAt (fun y : ℝ => 2 * y - y ^ 2) (2 - 2 * x) (Icc 0 1) x := by
  have h := ((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_id x).pow 2)
  refine (h.congr_deriv ?_).hasDerivWithinAt
  simp

lemma φ_maps : MapsTo (fun y : ℝ => 2 * y - y ^ 2) (Icc 0 1) (Icc 0 1) := fun y hy => (φ ⟨y, hy⟩).2

/-- The composition operator, with its derivative. -/
noncomputable def Kfun (f : C1) : C1 :=
  ⟨(⟨fun x => f.1.1 (φ x) / 4, by fun_prop⟩,
    ⟨fun x => f.1.2 (φ x) * (2 - 2 * (x : ℝ)) / 4, by fun_prop⟩), by
    intro x
    have h1 : HasDerivWithinAt (IccExtend (zero_le_one' ℝ) f.1.1) (f.1.2 (φ x)) (Icc 0 1)
      ((fun y : ℝ => 2 * y - y ^ 2) x) := f.2 (φ x)
    refine hd ((h1.comp (x : ℝ) (φ_deriv x) φ_maps).div_const 4) fun y => ?_
    change f.1.1 (φ y) / 4 = IccExtend (zero_le_one' ℝ) f.1.1 ((φ y : Icc (0 : ℝ) 1) : ℝ) / 4
    rw [ext_val]⟩

lemma C1_ext {f g : C1} (h1 : ∀ x, f.1.1 x = g.1.1 x) (h2 : ∀ x, f.1.2 x = g.1.2 x) : f = g :=
  Subtype.ext (Prod.ext (ContinuousMap.ext h1) (ContinuousMap.ext h2))

lemma C1_norm (f : C1) : ‖f‖ = max ‖f.1.1‖ ‖f.1.2‖ := rfl

noncomputable def K0 : C1 →L[ℝ] C1 :=
  LinearMap.mkContinuous
    { toFun := Kfun
      map_add' := fun f g => C1_ext
        (fun x => show (f.1.1 (φ x) + g.1.1 (φ x)) / 4 = f.1.1 (φ x) / 4 + g.1.1 (φ x) / 4 by ring)
        (fun x => show (f.1.2 (φ x) + g.1.2 (φ x)) * (2 - 2 * (x : ℝ)) / 4 =
          f.1.2 (φ x) * (2 - 2 * (x : ℝ)) / 4 + g.1.2 (φ x) * (2 - 2 * (x : ℝ)) / 4 by ring)
      map_smul' := fun r f => C1_ext
        (fun x => show r * f.1.1 (φ x) / 4 = r * (f.1.1 (φ x) / 4) by ring)
        (fun x => show r * f.1.2 (φ x) * (2 - 2 * (x : ℝ)) / 4 =
          r * (f.1.2 (φ x) * (2 - 2 * (x : ℝ)) / 4) by ring) } (1 / 2) (by
    intro f
    change ‖Kfun f‖ ≤ 1 / 2 * ‖f‖
    have a1 : ‖f.1.1‖ ≤ ‖f‖ := le_max_left _ _
    have a2 : ‖f.1.2‖ ≤ ‖f‖ := le_max_right _ _
    have a0 := norm_nonneg f
    rw [C1_norm (Kfun f)]
    refine max_le ?_ ?_
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      change ‖f.1.1 (φ x) / 4‖ ≤ _
      have := (f.1.1.norm_coe_le_norm (φ x)).trans a1
      rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      change ‖f.1.2 (φ x) * (2 - 2 * (x : ℝ)) / 4‖ ≤ _
      have h3 := (f.1.2.norm_coe_le_norm (φ x)).trans a2
      have h4 : ‖(2 - 2 * (x : ℝ))‖ ≤ 2 := by
        have := x.2.1; have := x.2.2
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      rw [norm_div, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have := mul_le_mul h3 h4 (norm_nonneg _) a0
      linarith)

lemma K0_apply (f : C1) (x : Icc (0 : ℝ) 1) : K0 f x = f (φ x) / 4 := rfl

lemma K0_norm : ‖K0‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

lemma spec_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E) :
    0 ≤ specRadius K ∧ specRadius K ≤ ‖K‖ := by
  have h0 : ∀ n : ℕ, 0 ≤ ‖K ^ n‖ ^ (1 / (n : ℝ)) := fun n => Real.rpow_nonneg (norm_nonneg _) _
  have h1 : ∀ᶠ n : ℕ in atTop, ‖K ^ n‖ ^ (1 / (n : ℝ)) ≤ ‖K‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    calc ‖K ^ n‖ ^ (1 / (n : ℝ)) ≤ (‖K‖ ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le' K hn) (by positivity)
      _ = ‖K‖ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne'
  constructor
  · exact le_limsup_of_frequently_le (Frequently.of_forall h0) ⟨‖K‖, eventually_map.mpr h1⟩
  · exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (Frequently.of_forall h0)) h1

lemma fe {c k y : ℝ} : FixedEq 2 c k y ↔ 0 ≤ k ∧ y = (c + √k) ^ 2 := by
  unfold FixedEq
  rw [← Real.sqrt_eq_rpow, Real.rpow_two]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h0 => absurd h0 (by norm_num), h.2⟩⟩

noncomputable def ξ0 : C1 :=
  ⟨(⟨fun x => 1 + (x : ℝ), by fun_prop⟩, ⟨fun _ => 1, by fun_prop⟩), fun x =>
    hd (F := fun y => 1 + y) ((hasDerivAt_id (x : ℝ)).const_add 1).hasDerivWithinAt fun _ => rfl⟩

noncomputable def const0 (c : ℝ) : C1 :=
  ⟨(⟨fun _ => c, by fun_prop⟩, ⟨fun _ => 0, by fun_prop⟩), fun x =>
    hd (F := fun _ => c) (hasDerivWithinAt_const _ _ _) fun _ => rfl⟩

lemma image (u v : C1) (hu : ∀ x, 0 < u x) : ∃ h : C1, ∀ x, h x = (v x + √(u x)) ^ 2 := by
  have hs : ∀ x, √(u.1.1 x) ≠ 0 := fun x => (Real.sqrt_pos.mpr (hu x)).ne'
  refine ⟨⟨(⟨fun x => (v.1.1 x + √(u.1.1 x)) ^ 2, by fun_prop⟩,
    ⟨fun x => 2 * (v.1.1 x + √(u.1.1 x)) * (v.1.2 x + u.1.2 x / (2 * √(u.1.1 x))), ?_⟩), ?_⟩,
    fun _ => rfl⟩
  · have hd2 : Continuous fun x => u.1.2 x / (2 * √(u.1.1 x)) :=
      u.1.2.continuous.div (by fun_prop) fun x => mul_ne_zero two_ne_zero (hs x)
    have : Continuous fun x => v.1.1 x + √(u.1.1 x) := by fun_prop
    exact (this.const_mul 2).mul (v.1.2.continuous.add hd2)
  · intro x
    have h1 := (u.2 x).sqrt (by rw [ext_val]; exact (hu x).ne')
    have h2 := ((v.2 x).add h1).pow 2
    refine hd (h2.congr_deriv ?_) fun y => ?_
    · simp only [Pi.add_apply, ext_val]
      change _ = 2 * (v.1.1 x + √(u.1.1 x)) * (v.1.2 x + u.1.2 x / (2 * √(u.1.1 x)))
      norm_num
    · simp only [Pi.pow_apply, Pi.add_apply, ext_val]
      rfl

lemma nofix : ¬ ∃ g, IsFixedC1 K0 2 ξ0 g := by
  rintro ⟨g, hg⟩
  have h1 : ∀ x : Icc (0 : ℝ) 1, 0 ≤ g (φ x) / 4 ∧ g x = (1 + (x : ℝ) + √(g (φ x) / 4)) ^ 2 :=
    fun x => fe.mp (hg x)
  have hpos : ∀ x : Icc (0 : ℝ) 1, 0 < g x := by
    intro x
    rw [(h1 x).2]
    have := x.2.1
    have := Real.sqrt_nonneg (g (φ x) / 4)
    positivity
  have hsq : ∀ x : Icc (0 : ℝ) 1, √(g x) = 1 + (x : ℝ) + √(g (φ x)) / 2 := by
    intro x
    have h4 : √(g (φ x) / 4) = √(g (φ x)) / 2 := by
      rw [Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have := x.2.1
    have := Real.sqrt_nonneg (g (φ x))
    conv_lhs => rw [(h1 x).2, h4]
    exact Real.sqrt_sq (by positivity)
  let z : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let G : ℝ → ℝ := IccExtend (zero_le_one' ℝ) g.1.1
  have hG : ∀ x : Icc (0 : ℝ) 1, G x = g x := fun x => ext_val _ x
  obtain ⟨D, hD⟩ : ∃ D, HasDerivWithinAt (fun y => √(G y)) D (Icc 0 1) 0 := by
    have h5 : HasDerivWithinAt G (g.1.2 z) (Icc 0 1) 0 := g.2 z
    exact ⟨_, h5.sqrt (by have := hG z; change G 0 = g z at this; rw [this]; exact (hpos z).ne')⟩
  have hφ0 : (fun y : ℝ => 2 * y - y ^ 2) 0 = 0 := by norm_num
  have hD' : HasDerivWithinAt (fun y => √(G y)) D (Icc 0 1) ((fun y : ℝ => 2 * y - y ^ 2) 0) := by
    rw [hφ0]; exact hD
  have h6 := ((hasDerivAt_id (0 : ℝ)).const_add 1).hasDerivWithinAt (s := Icc 0 1) |>.add
    ((hD'.comp (0 : ℝ) (φ_deriv 0) φ_maps).div_const 2)
  have h7 : HasDerivWithinAt (fun y => √(G y)) (1 + D * (2 - 2 * 0) / 2) (Icc 0 1) 0 := by
    have key : ∀ y ∈ Icc (0 : ℝ) 1, √(G y) = 1 + y + √(G (2 * y - y ^ 2)) / 2 := by
      intro y hy
      have a1 := hsq ⟨y, hy⟩
      rw [← hG, ← hG] at a1
      exact a1
    exact h6.congr (fun y hy => key y hy) (key 0 (by simp))
  have h8 := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 (by simp)).eq_deriv _ hD h7
  linarith

lemma part2 : ∃ (K : C1 →L[ℝ] C1) (θ : ℝ) (ξ : C1),
        (∀ f : C1, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ K f x) ∧
        0 < θ ∧ specRadius K ^ (1 / θ) < 1 ∧
        (∀ x, 0 < ξ x) ∧
        (∀ g : C1, (∀ x, 0 < g x) →
          ∃ h : C1, (∀ x, 0 < h x) ∧ ∀ x, FixedEq θ (ξ x) (K g x) (h x)) ∧
        (∀ C : ℝ, 0 < C → ∃ g, IsFixedC1 K θ (fun _ => C) g) ∧
        ¬ ∃ g, IsFixedC1 K θ ξ g := by
  have hξ : ∀ x, 0 < ξ0 x := fun x => by
    change 0 < 1 + (x : ℝ)
    have := x.2.1; linarith
  refine ⟨K0, 2, ξ0, fun f hf x => ?_, two_pos, ?_, hξ, fun g hg => ?_, fun C hC => ?_, nofix⟩
  · rw [K0_apply]; exact div_nonneg (hf _) (by norm_num)
  · have h := spec_le K0
    exact Real.rpow_lt_one h.1 (by linarith [h.2, K0_norm]) (by norm_num)
  · have hp : ∀ x, 0 < K0 g x := fun x => by rw [K0_apply]; exact div_pos (hg _) (by norm_num)
    obtain ⟨h, hh⟩ := image (K0 g) ξ0 hp
    refine ⟨h, fun x => ?_, fun x => fe.mpr ⟨(hp x).le, hh x⟩⟩
    rw [hh]
    have := hξ x
    have := Real.sqrt_nonneg (K0 g x)
    positivity
  · refine ⟨const0 (4 * C ^ 2), fun x => fe.mpr ?_⟩
    have h1 : K0 (const0 (4 * C ^ 2)) x = C ^ 2 := by
      rw [K0_apply]; change 4 * C ^ 2 / 4 = C ^ 2; ring
    rw [h1, Real.sqrt_sq hC.le]
    refine ⟨by positivity, ?_⟩
    change 4 * C ^ 2 = _
    ring
end C1part
end FixPt

theorem OMA.solution : type_of% @OMA.S_mo_326864_c2.main :=
  ⟨FixPt.part1, FixPt.part2⟩
