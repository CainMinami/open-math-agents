import OMAStatements.S_mo_326864_c2
open MeasureTheory Filter Set Topology
namespace OMA.S_mo_326864_c2.Sol2

noncomputable def Phi (θ c k : ℝ) : ℝ := (c + k ^ (1 / θ)) ^ θ

def Valid (θ k : ℝ) : Prop := 0 ≤ k ∧ (θ < 0 → k ≠ 0)

lemma base_pos {θ c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) : 0 < c + k ^ (1 / θ) := by
  have := Real.rpow_nonneg hk (1 / θ)
  linarith

lemma Phi_nonneg {θ c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) : 0 ≤ Phi θ c k :=
  Real.rpow_nonneg (base_pos hc hk).le _

lemma Phi_mono_k {θ c k k' : ℝ} (hθ : θ ≠ 0) (hc : 0 < c) (hk : Valid θ k) (hkk : k ≤ k') :
    Phi θ c k ≤ Phi θ c k' := by
  unfold Phi
  rcases lt_or_gt_of_ne hθ with h | h
  · have hkpos : 0 < k := lt_of_le_of_ne hk.1 (Ne.symm (hk.2 h))
    have h1 : k' ^ (1 / θ) ≤ k ^ (1 / θ) :=
      Real.rpow_le_rpow_of_nonpos hkpos hkk (by
        have : 1 / θ < 0 := one_div_neg.2 h
        exact this.le)
    exact Real.rpow_le_rpow_of_nonpos (base_pos hc (hkpos.le.trans hkk)) (by linarith) h.le
  · have h1 : k ^ (1 / θ) ≤ k' ^ (1 / θ) :=
      Real.rpow_le_rpow hk.1 hkk (one_div_pos.2 h).le
    exact Real.rpow_le_rpow (base_pos hc hk.1).le (by linarith) h.le

lemma Phi_mono_c {θ c c' k : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hcc : c ≤ c') (hk : 0 ≤ k) :
    Phi θ c k ≤ Phi θ c' k := by
  unfold Phi
  exact Real.rpow_le_rpow (base_pos hc hk).le (by linarith) hθ.le

lemma Phi_anti_c {θ c c' k : ℝ} (hθ : θ < 0) (hc : 0 < c) (hcc : c ≤ c') (hk : 0 ≤ k) :
    Phi θ c' k ≤ Phi θ c k := by
  unfold Phi
  exact Real.rpow_le_rpow_of_nonpos (base_pos hc hk) (by linarith) hθ.le

lemma Phi_le_pow {θ c k : ℝ} (hθ : θ < 0) (hc : 0 < c) (hk : 0 ≤ k) :
    Phi θ c k ≤ c ^ θ := by
  unfold Phi
  have := Real.rpow_nonneg hk (1 / θ)
  exact Real.rpow_le_rpow_of_nonpos hc (by linarith) hθ.le

lemma Phi_cont {θ c k : ℝ} (hθ : θ ≠ 0) (hc : 0 < c) (hk : Valid θ k) :
    ContinuousAt (Phi θ c) k := by
  unfold Phi
  have h1 : ContinuousAt (fun k : ℝ => k ^ (1 / θ)) k := by
    apply Real.continuousAt_rpow_const
    rcases lt_or_gt_of_ne hθ with h | h
    · exact Or.inl (hk.2 h)
    · exact Or.inr (one_div_pos.2 h).le
  have h2 : ContinuousAt (fun k : ℝ => c + k ^ (1 / θ)) k := continuousAt_const.add h1
  exact h2.rpow_const (Or.inl (base_pos hc hk.1).ne')

lemma Phi_scale {θ c k l : ℝ} (hθ : θ ≠ 0) (hl : 0 < l) (hc : 0 < c) (hk : 0 ≤ k) :
    Phi θ (l * c) (l ^ θ * k) = l ^ θ * Phi θ c k := by
  unfold Phi
  have h1 : (l ^ θ * k) ^ (1 / θ) = l * k ^ (1 / θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hl.le _) hk, ← Real.rpow_mul hl.le,
      mul_one_div_cancel hθ, Real.rpow_one]
  rw [h1, ← mul_add, Real.mul_rpow hl.le (base_pos hc hk).le]


section L1
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma K_mono (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f)
    {f g : Lp ℝ 1 μ} (h : f ≤ g) : K f ≤ K g := by
  have := hK (g - f) (sub_nonneg.2 h)
  rw [map_sub] at this
  exact sub_nonneg.1 this

lemma K_mono_ae (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f)
    {f g : Lp ℝ 1 μ} (h : f ≤ g) : ∀ᵐ x ∂μ, K f x ≤ K g x :=
  (Lp.coeFn_le _ _).2 (K_mono K hK h)

noncomputable def Tfun (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) (ξ : X → ℝ)
    (g₀ U g : Lp ℝ 1 μ) : X → ℝ :=
  fun x => max (g₀ x) (min (U x) (Phi θ (ξ x) (K g x)))

lemma Phi_meas (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) {ξ : X → ℝ} (hξ : Measurable ξ)
    (g : Lp ℝ 1 μ) : Measurable (fun x => Phi θ (ξ x) (K g x)) := by
  unfold Phi
  exact (hξ.add ((Lp.stronglyMeasurable (K g)).measurable.pow_const _)).pow_const _

lemma Tfun_int (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) {ξ : X → ℝ} (hξ : Measurable ξ)
    (g₀ U g : Lp ℝ 1 μ) : Integrable (Tfun K θ ξ g₀ U g) μ := by
  have hb : Integrable (fun x => |g₀ x| + |U x|) μ :=
    (L1.integrable_coeFn g₀).abs.add (L1.integrable_coeFn U).abs
  refine hb.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Lp.stronglyMeasurable g₀).measurable.max
      ((Lp.stronglyMeasurable U).measurable.min (Phi_meas K θ hξ g))).aestronglyMeasurable
  · unfold Tfun
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := neg_abs_le (g₀ x)
      have := le_max_left (g₀ x) (min (U x) (Phi θ (ξ x) (K g x)))
      have := abs_nonneg (U x)
      linarith
    · refine max_le ?_ ?_
      · have := le_abs_self (g₀ x)
        have := abs_nonneg (U x)
        linarith
      · have := le_abs_self (U x)
        have := abs_nonneg (g₀ x)
        have := min_le_left (U x) (Phi θ (ξ x) (K g x))
        linarith

noncomputable def T (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) {ξ : X → ℝ} (hξ : Measurable ξ)
    (g₀ U g : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  (Tfun_int K θ hξ g₀ U g).toL1 _

lemma T_ae (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) {ξ : X → ℝ} (hξ : Measurable ξ)
    (g₀ U g : Lp ℝ 1 μ) : T K θ hξ g₀ U g =ᵐ[μ] Tfun K θ ξ g₀ U g :=
  Integrable.coeFn_toL1 _

lemma T_ge (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) {ξ : X → ℝ} (hξ : Measurable ξ)
    (g₀ U g : Lp ℝ 1 μ) : g₀ ≤ T K θ hξ g₀ U g := by
  rw [← Lp.coeFn_le]
  filter_upwards [T_ae K θ hξ g₀ U g] with x hx
  rw [hx]
  exact le_max_left _ _

lemma T_le (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) {ξ : X → ℝ} (hξ : Measurable ξ)
    (g₀ U g : Lp ℝ 1 μ) (h0U : g₀ ≤ U) : T K θ hξ g₀ U g ≤ U := by
  rw [← Lp.coeFn_le]
  filter_upwards [T_ae K θ hξ g₀ U g, (Lp.coeFn_le _ _).2 h0U] with x hx h0
  rw [hx]
  exact max_le h0 (min_le_left _ _)

lemma T_mono (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f)
    {θ : ℝ} (hθ : θ ≠ 0) {ξ : X → ℝ} (hξ : Measurable ξ) (hξpos : ∀ x, 0 < ξ x)
    (g₀ U : Lp ℝ 1 μ) (hv : ∀ᵐ x ∂μ, Valid θ (K g₀ x))
    {g g' : Lp ℝ 1 μ} (h0 : g₀ ≤ g) (h : g ≤ g') :
    T K θ hξ g₀ U g ≤ T K θ hξ g₀ U g' := by
  rw [← Lp.coeFn_le]
  filter_upwards [T_ae K θ hξ g₀ U g, T_ae K θ hξ g₀ U g', hv, K_mono_ae K hK h0,
    K_mono_ae K hK h] with x hx hx' hvx h1 h2
  rw [hx, hx']
  unfold Tfun
  have hvg : Valid θ (K g x) :=
    ⟨hvx.1.trans h1, fun ht => (lt_of_lt_of_le (lt_of_le_of_ne hvx.1 (Ne.symm (hvx.2 ht))) h1).ne'⟩
  exact max_le_max le_rfl (min_le_min le_rfl (Phi_mono_k hθ (hξpos x) hvg h2))

lemma T_eq (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f)
    {θ : ℝ} (hθ : θ ≠ 0) {ξ : X → ℝ} (hξ : Measurable ξ) (hξpos : ∀ x, 0 < ξ x)
    (g₀ U : Lp ℝ 1 μ) (hv : ∀ᵐ x ∂μ, Valid θ (K g₀ x))
    (hsub : ∀ᵐ x ∂μ, g₀ x ≤ Phi θ (ξ x) (K g₀ x))
    (hsup : ∀ᵐ x ∂μ, Phi θ (ξ x) (K U x) ≤ U x)
    {g : Lp ℝ 1 μ} (h0 : g₀ ≤ g) (h1 : g ≤ U) :
    ∀ᵐ x ∂μ, T K θ hξ g₀ U g x = Phi θ (ξ x) (K g x) := by
  filter_upwards [T_ae K θ hξ g₀ U g, hv, hsub, hsup, K_mono_ae K hK h0,
    K_mono_ae K hK h1] with x hx hvx hs1 hs2 hk1 hk2
  rw [hx]
  unfold Tfun
  have hvg : Valid θ (K g x) :=
    ⟨hvx.1.trans hk1, fun ht => (lt_of_lt_of_le (lt_of_le_of_ne hvx.1 (Ne.symm (hvx.2 ht))) hk1).ne'⟩
  have e1 : Phi θ (ξ x) (K g x) ≤ U x := (Phi_mono_k hθ (hξpos x) hvg hk2).trans hs2
  have e2 : g₀ x ≤ Phi θ (ξ x) (K g x) := hs1.trans (Phi_mono_k hθ (hξpos x) hvx hk1)
  rw [min_eq_right e1, max_eq_right e2]

lemma L1_norm_of_le {f g : Lp ℝ 1 μ} (h : f ≤ g) :
    ‖g - f‖ = ∫ x, g x ∂μ - ∫ x, f x ∂μ := by
  rw [L1.norm_eq_integral_norm, ← integral_sub (L1.integrable_coeFn g) (L1.integrable_coeFn f)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub g f, (Lp.coeFn_le _ _).2 h] with x hx hle
  rw [hx, Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

end L1

section L1b
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem iter_fixed (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f)
    {θ : ℝ} (hθ : θ ≠ 0) {ξ : X → ℝ} (hξ : Measurable ξ) (hξpos : ∀ x, 0 < ξ x)
    (g₀ U : Lp ℝ 1 μ) (h0U : g₀ ≤ U) (hv : ∀ᵐ x ∂μ, Valid θ (K g₀ x))
    (hsub : ∀ᵐ x ∂μ, g₀ x ≤ Phi θ (ξ x) (K g₀ x))
    (hsup : ∀ᵐ x ∂μ, Phi θ (ξ x) (K U x) ≤ U x) :
    ∃ g, IsFixedL1 K θ ξ g := by
  set s : ℕ → Lp ℝ 1 μ := fun n => (T K θ hξ g₀ U)^[n] g₀ with hs
  have hs_succ : ∀ n, s (n + 1) = T K θ hξ g₀ U (s n) :=
    fun n => Function.iterate_succ_apply' _ _ _
  have hb0 : ∀ n, g₀ ≤ s n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hs_succ]; exact T_ge K θ hξ g₀ U _
  have hb1 : ∀ n, s n ≤ U := by
    intro n
    cases n with
    | zero => exact h0U
    | succ n => rw [hs_succ]; exact T_le K θ hξ g₀ U _ h0U
  have hmono1 : ∀ n, s n ≤ s (n + 1) := by
    intro n
    induction n with
    | zero => rw [hs_succ]; exact T_ge K θ hξ g₀ U _
    | succ n ih =>
      rw [hs_succ (n + 1)]
      rw [hs_succ n] at ih ⊢
      exact T_mono K hK hθ hξ hξpos g₀ U hv (hb0 n) ih
  have hmono : Monotone s := monotone_nat_of_le_succ hmono1
  set I : ℕ → ℝ := fun n => ∫ x, s n x ∂μ with hIdef
  have hI : Monotone I := fun m n hmn =>
    integral_mono_ae (L1.integrable_coeFn _) (L1.integrable_coeFn _)
      ((Lp.coeFn_le _ _).2 (hmono hmn))
  have hIb : BddAbove (range I) := ⟨∫ x, U x ∂μ, by
    rintro _ ⟨n, rfl⟩
    exact integral_mono_ae (L1.integrable_coeFn _) (L1.integrable_coeFn _)
      ((Lp.coeFn_le _ _).2 (hb1 n))⟩
  have hIc : CauchySeq I := (tendsto_atTop_ciSup hI hIb).cauchySeq
  have hsc : CauchySeq s := by
    rw [Metric.cauchySeq_iff] at hIc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hIc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have key : ∀ m n, m ≤ n → dist (s m) (s n) = dist (I m) (I n) := by
      intro m n hmn
      rw [dist_comm, dist_eq_norm, L1_norm_of_le (hmono hmn), dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (hI hmn))]
    rcases le_total m n with h | h
    · rw [key m n h]; exact hN m hm n hn
    · rw [dist_comm, key n m h, dist_comm]; exact hN m hm n hn
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hsc
  have hKg : Tendsto (fun n => K (s n)) atTop (𝓝 (K g)) := (K.continuous.tendsto g).comp hg
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hKg).exists_seq_tendsto_ae
  have hg2 : Tendsto (fun j => s (ns j + 1)) atTop (𝓝 g) :=
    hg.comp ((tendsto_add_atTop_nat 1).comp hns.tendsto_atTop)
  obtain ⟨ms, hms, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg2).exists_seq_tendsto_ae
  have hall1 : ∀ᵐ x ∂μ, ∀ n, K g₀ x ≤ K (s n) x :=
    ae_all_iff.2 fun n => K_mono_ae K hK (hb0 n)
  have hall2 : ∀ᵐ x ∂μ, ∀ n, s (n + 1) x = Phi θ (ξ x) (K (s n) x) :=
    ae_all_iff.2 fun n => by
      have := T_eq K hK hθ hξ hξpos g₀ U hv hsub hsup (hb0 n) (hb1 n)
      rw [hs_succ]
      exact this
  refine ⟨g, ?_⟩
  show ∀ᵐ x ∂μ, FixedEq θ (ξ x) (K g x) (g x)
  filter_upwards [hns_ae, hms_ae, hall1, hall2, hv] with x h1 h2 h3 h4 hvx
  have h1' : Tendsto (fun j => K (s (ns (ms j))) x) atTop (𝓝 (K g x)) :=
    h1.comp hms.tendsto_atTop
  have hge : K g₀ x ≤ K g x := ge_of_tendsto' h1' (fun j => h3 _)
  have hvg : Valid θ (K g x) :=
    ⟨hvx.1.trans hge, fun ht =>
      (lt_of_lt_of_le (lt_of_le_of_ne hvx.1 (Ne.symm (hvx.2 ht))) hge).ne'⟩
  have h5 : Tendsto (fun j => Phi θ (ξ x) (K (s (ns (ms j))) x)) atTop
      (𝓝 (Phi θ (ξ x) (K g x))) := (Phi_cont hθ (hξpos x) hvg).tendsto.comp h1'
  have h6 : Tendsto (fun j => s (ns (ms j) + 1) x) atTop (𝓝 (g x)) := h2
  have h7 : g x = Phi θ (ξ x) (K g x) := by
    refine tendsto_nhds_unique h6 ?_
    have : (fun j => s (ns (ms j) + 1) x) = fun j => Phi θ (ξ x) (K (s (ns (ms j))) x) :=
      funext fun j => h4 _
    rw [this]
    exact h5
  exact ⟨hvg.1, hvg.2, h7⟩

end L1b

section L1c
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma scale_fixed (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) {θ : ℝ} (hθ : θ ≠ 0) {C l : ℝ}
    (hC : 0 < C) (hl : 0 < l) (g₀ : Lp ℝ 1 μ) (h : IsFixedL1 K θ (fun _ => C) g₀) :
    IsFixedL1 K θ (fun _ => l * C) (l ^ θ • g₀) := by
  have e : K (l ^ θ • g₀) = l ^ θ • K g₀ := map_smul _ _ _
  show ∀ᵐ x ∂μ, FixedEq θ (l * C) (K (l ^ θ • g₀) x) ((l ^ θ • g₀) x)
  rw [e]
  filter_upwards [h, Lp.coeFn_smul (l ^ θ) g₀, Lp.coeFn_smul (l ^ θ) (K g₀)] with x hx h1 h2
  rw [h1, h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  obtain ⟨a1, a2, a3⟩ := hx
  have hlp : 0 < l ^ θ := Real.rpow_pos_of_pos hl _
  refine ⟨mul_nonneg hlp.le a1, fun ht => mul_ne_zero hlp.ne' (a2 ht), ?_⟩
  rw [a3]
  exact (Phi_scale hθ hl hC a1).symm

theorem down [IsFiniteMeasure μ] (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) {θ : ℝ} (hθ : θ ≠ 0) {ξ ξ' : X → ℝ}
    (hξ : Measurable ξ) {a : ℝ} (ha : 0 < a) (h1 : ∀ x, a ≤ ξ x) (h2 : ∀ x, ξ x ≤ ξ' x)
    (g' : Lp ℝ 1 μ) (hg' : IsFixedL1 K θ ξ' g') : ∃ g, IsFixedL1 K θ ξ g := by
  have hξpos : ∀ x, 0 < ξ x := fun x => ha.trans_le (h1 x)
  have hξ'pos : ∀ x, 0 < ξ' x := fun x => (hξpos x).trans_le (h2 x)
  have hg'' : ∀ᵐ x ∂μ, FixedEq θ (ξ' x) (K g' x) (g' x) := hg'
  rcases lt_or_gt_of_ne hθ with ht | ht
  · obtain ⟨U, hUae⟩ : ∃ U : Lp ℝ 1 μ, U =ᵐ[μ] fun _ => a ^ θ :=
      ⟨(memLp_const (a ^ θ)).toLp _, MemLp.coeFn_toLp _⟩
    have hUnn : 0 ≤ U := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hUae] with x hx
      rw [hx]
      exact Real.rpow_nonneg ha.le _
    have hKU := (Lp.coeFn_nonneg _).2 (hK U hUnn)
    refine iter_fixed K hK hθ hξ hξpos g' U ?_ ?_ ?_ ?_
    · rw [← Lp.coeFn_le]
      filter_upwards [hg'', hUae] with x hx hu
      rw [hu, hx.2.2]
      exact (Phi_le_pow ht (hξ'pos x) hx.1).trans
        (Real.rpow_le_rpow_of_nonpos ha ((h1 x).trans (h2 x)) ht.le)
    · filter_upwards [hg''] with x hx
      exact ⟨hx.1, hx.2.1⟩
    · filter_upwards [hg''] with x hx
      rw [hx.2.2]
      exact Phi_anti_c ht (hξpos x) (h2 x) hx.1
    · filter_upwards [hKU, hUae] with x hx hu
      rw [hu]
      exact (Phi_le_pow ht (hξpos x) hx).trans (Real.rpow_le_rpow_of_nonpos ha (h1 x) ht.le)
  · have hg'nn : 0 ≤ g' := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hg''] with x hx
      rw [hx.2.2]
      exact Phi_nonneg (hξ'pos x) hx.1
    have hK0 : ∀ᵐ x ∂μ, K (0 : Lp ℝ 1 μ) x = 0 := by
      rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    refine iter_fixed K hK hθ hξ hξpos 0 g' hg'nn ?_ ?_ ?_
    · filter_upwards [hK0] with x hx
      rw [hx]
      exact ⟨le_rfl, fun h => absurd h (not_lt.2 ht.le)⟩
    · filter_upwards [hK0, Lp.coeFn_zero ℝ 1 μ] with x hx h0
      rw [hx, h0]
      exact Phi_nonneg (hξpos x) le_rfl
    · filter_upwards [hg''] with x hx
      rw [hx.2.2]
      exact Phi_mono_c ht (hξpos x) (h2 x) hx.1

lemma alpha_beta {θ b δ : ℝ} (hθ : 0 < θ) (hb : 0 < b) (hδ : 0 < δ) {k : ℝ} (hk : 0 ≤ k) :
    Phi θ b k ≤ (b + b / δ) ^ θ + (1 + δ) ^ θ * k := by
  unfold Phi
  set s := k ^ (1 / θ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hk _
  have hsθ : s ^ θ = k := by
    rw [hs, ← Real.rpow_mul hk, one_div_mul_cancel hθ.ne', Real.rpow_one]
  rcases le_total (b / δ) s with h | h
  · have h' : b + s ≤ (1 + δ) * s := by
      have : b ≤ δ * s := by rwa [div_le_iff₀ hδ, mul_comm] at h
      linarith
    calc (b + s) ^ θ ≤ ((1 + δ) * s) ^ θ := Real.rpow_le_rpow (by positivity) h' hθ.le
      _ = (1 + δ) ^ θ * k := by rw [Real.mul_rpow (by positivity) hs0, hsθ]
      _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
  · calc (b + s) ^ θ ≤ (b + b / δ) ^ θ := Real.rpow_le_rpow (by positivity) (by linarith) hθ.le
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by positivity) _) hk)

lemma root_le {x B : ℝ} {n : ℕ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hn : n ≠ 0) (h : x ≤ B ^ n) :
    x ^ (1 / (n : ℝ)) ≤ B := by
  have := Real.rpow_le_rpow hx h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [one_div] at this ⊢
  rwa [Real.pow_rpow_inv_natCast hB hn] at this

lemma le_pow_of_root {x ρ : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0)
    (h : x ^ (1 / (n : ℝ)) ≤ ρ) : x ≤ ρ ^ n := by
  have := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h n
  rwa [one_div, Real.rpow_inv_natCast_pow hx hn] at this

lemma spec_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖K ^ n‖ ^ (1 / (n : ℝ))) := by
  refine ⟨‖K‖, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact root_le (norm_nonneg _) (norm_nonneg _) (by omega) (norm_pow_le' K (by omega))

lemma spec_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E)
    (h : specRadius K < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ n : ℕ in atTop, ‖K ^ n‖ ≤ ρ ^ n := by
  obtain ⟨ρ', hρ1, hρ2⟩ := exists_between h
  refine ⟨max ρ' (1 / 2), by positivity, max_lt hρ2 (by norm_num), ?_⟩
  have hev := eventually_lt_of_limsup_lt hρ1 (spec_bdd K)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  exact le_pow_of_root (norm_nonneg _) (by omega) (hn.le.trans (le_max_left _ _))

lemma smul_nn {β : ℝ} (hβ : 0 ≤ β) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) : 0 ≤ β • f := by
  rw [← Lp.coeFn_nonneg] at hf ⊢
  filter_upwards [hf, Lp.coeFn_smul β f] with x hx h1
  rw [h1]
  exact mul_nonneg hβ hx

lemma neumann (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f)
    {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 < ρ) (hβρ : β * ρ < 1)
    (hρ : ∀ᶠ n : ℕ in atTop, ‖K ^ n‖ ≤ ρ ^ n) (f₀ : Lp ℝ 1 μ) (hf₀ : 0 ≤ f₀) :
    ∃ U : Lp ℝ 1 μ, 0 ≤ U ∧ U = f₀ + β • K U := by
  set M : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ := β • K with hM
  have hsum : Summable (fun n : ℕ => (M ^ n) f₀) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n => (β * ρ) ^ n * ‖f₀‖)
      ((summable_geometric_of_lt_one (by positivity) hβρ).mul_right _) ?_
    filter_upwards [hρ] with n hn
    have e : M ^ n = β ^ n • K ^ n := smul_pow _ _ _
    calc ‖(M ^ n) f₀‖ ≤ ‖M ^ n‖ * ‖f₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (β * ρ) ^ n * ‖f₀‖ := by
        gcongr
        rw [e, norm_smul, norm_pow, Real.norm_of_nonneg hβ.le, mul_pow]
        gcongr
  have hstep : ∀ n, (M ^ (n + 1)) f₀ = M ((M ^ n) f₀) := fun n => by
    rw [pow_succ']
    rfl
  have hpos : ∀ n, 0 ≤ (M ^ n) f₀ := by
    intro n
    induction n with
    | zero => simpa using hf₀
    | succ n ih =>
      rw [hstep]
      show 0 ≤ β • K ((M ^ n) f₀)
      exact smul_nn hβ.le (hK _ ih)
  refine ⟨∑' n, (M ^ n) f₀, tsum_nonneg hpos, ?_⟩
  have e1 : (∑' n, (M ^ n) f₀) = f₀ + ∑' n, (M ^ (n + 1)) f₀ := by
    rw [hsum.tsum_eq_zero_add]
    simp
  have e2 : (∑' n, (M ^ (n + 1)) f₀) = M (∑' n, (M ^ n) f₀) := by
    rw [M.map_tsum hsum]
    exact tsum_congr hstep
  calc (∑' n, (M ^ n) f₀) = f₀ + M (∑' n, (M ^ n) f₀) := by rw [← e2]; exact e1
    _ = f₀ + β • K (∑' n, (M ^ n) f₀) := rfl

theorem part_c [IsFiniteMeasure μ] (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) {θ : ℝ} (hθ : 0 < θ) {ξ : X → ℝ}
    (hξ : Measurable ξ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h1 : ∀ x, a ≤ ξ x)
    (h2 : ∀ x, ξ x ≤ b) (hr : specRadius K ^ (1 / θ) < 1) : ∃ g, IsFixedL1 K θ ξ g := by
  have hb : 0 < b := ha.trans_le hab
  have hξpos : ∀ x, 0 < ξ x := fun x => ha.trans_le (h1 x)
  have hr1 : specRadius K < 1 := by
    by_contra hcon
    exact absurd hr (not_lt.2 (Real.one_le_rpow (not_lt.1 hcon) (one_div_pos.2 hθ).le))
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := spec_lt K hr1
  obtain ⟨β, hβ1, hβρ⟩ : ∃ β : ℝ, 1 < β ∧ β * ρ < 1 := by
    refine ⟨(1 + ρ) / (2 * ρ), ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · have : (1 + ρ) / (2 * ρ) * ρ = (1 + ρ) / 2 := by field_simp
      rw [this]
      linarith
  have hβ0 : 0 < β := by linarith
  obtain ⟨δ, hδ, hδβ⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ θ = β := by
    refine ⟨β ^ (1 / θ) - 1, sub_pos.2 (Real.one_lt_rpow hβ1 (one_div_pos.2 hθ)), ?_⟩
    rw [add_sub_cancel, ← Real.rpow_mul hβ0.le, one_div_mul_cancel hθ.ne', Real.rpow_one]
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Lp ℝ 1 μ, f₀ =ᵐ[μ] fun _ => (b + b / δ) ^ θ :=
    ⟨(memLp_const _).toLp _, MemLp.coeFn_toLp _⟩
  have hf₀nn : 0 ≤ f₀ := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hf₀] with x hx
    rw [hx]
    exact Real.rpow_nonneg (by positivity) _
  obtain ⟨U, hUnn, hUeq⟩ := neumann K hK hβ0 hρ0 hβρ hρ f₀ hf₀nn
  have hUae : ∀ᵐ x ∂μ, U x = (b + b / δ) ^ θ + β * K U x := by
    have e : (U : X → ℝ) =ᵐ[μ] ((f₀ + β • K U : Lp ℝ 1 μ) : X → ℝ) := by rw [← hUeq]
    filter_upwards [e, Lp.coeFn_add f₀ (β • K U), Lp.coeFn_smul β (K U), hf₀] with x e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply, smul_eq_mul]
  have hK0 : ∀ᵐ x ∂μ, K (0 : Lp ℝ 1 μ) x = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  refine iter_fixed K hK hθ.ne' hξ hξpos 0 U hUnn ?_ ?_ ?_
  · filter_upwards [hK0] with x hx
    rw [hx]
    exact ⟨le_rfl, fun h => absurd h (not_lt.2 hθ.le)⟩
  · filter_upwards [hK0, Lp.coeFn_zero ℝ 1 μ] with x hx h0
    rw [hx, h0]
    exact Phi_nonneg (hξpos x) le_rfl
  · filter_upwards [hUae, (Lp.coeFn_nonneg _).2 (hK U hUnn)] with x hx hk
    rw [hx, ← hδβ]
    exact (Phi_mono_c hθ (hξpos x) (h2 x) hk).trans (alpha_beta hθ hb hδ hk)

lemma cpt_bounds {S : Set ℝ} (hS : IsCompact S) (hpos : S ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ y ∈ S, a ≤ y ∧ y ≤ b := by
  have hS' : IsCompact (insert (1 : ℝ) S) := hS.insert 1
  have hne : (insert (1 : ℝ) S).Nonempty := ⟨1, mem_insert _ _⟩
  have hmem := hS'.sInf_mem hne
  refine ⟨sInf (insert (1 : ℝ) S), sSup (insert (1 : ℝ) S), ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · rcases hmem with h | h
    · rw [h]; exact one_pos
    · exact hpos h
  · exact (csInf_le hS'.bddBelow (mem_insert _ _)).trans (le_csSup hS'.bddAbove (mem_insert _ _))
  · exact csInf_le hS'.bddBelow (mem_insert_of_mem _ hy)
  · exact le_csSup hS'.bddAbove (mem_insert_of_mem _ hy)

theorem part1 (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ)
    (hK : ∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) (ξ : X → ℝ) (hξ : Measurable ξ)
    (hS : ∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioi 0 ∧ ∀ x, ξ x ∈ S) :
    (∀ θ : ℝ, θ ≠ 0 → ∀ C C' : ℝ, 0 < C → (∀ x, C ≤ ξ x ∧ ξ x ≤ C') →
      (∃ g₀, IsFixedL1 K θ (fun _ => C) g₀) → (∃ g₁, IsFixedL1 K θ (fun _ => C') g₁) →
        ∃ g, IsFixedL1 K θ ξ g) ∧
    (∀ θ : ℝ, θ ≠ 0 → ∀ C : ℝ, 0 < C →
      ((∃ g₀, IsFixedL1 K θ (fun _ => C) g₀) ↔ ∃ g, IsFixedL1 K θ ξ g)) ∧
    (∀ θ : ℝ, 0 < θ → specRadius K ^ (1 / θ) < 1 → ∃ g, IsFixedL1 K θ ξ g) := by
  obtain ⟨S, hSc, hSpos, hSξ⟩ := hS
  obtain ⟨a, b, ha, hab, hbd⟩ := cpt_bounds hSc hSpos
  have h1 : ∀ x, a ≤ ξ x := fun x => (hbd _ (hSξ x)).1
  have h2 : ∀ x, ξ x ≤ b := fun x => (hbd _ (hSξ x)).2
  have hb : 0 < b := ha.trans_le hab
  refine ⟨?_, ?_, ?_⟩
  · rintro θ hθ C C' hC hCξ - ⟨g₁, hg₁⟩
    exact down K hK hθ hξ hC (fun x => (hCξ x).1) (fun x => (hCξ x).2) g₁ hg₁
  · intro θ hθ C hC
    constructor
    · rintro ⟨g₀, hg₀⟩
      have hsc := scale_fixed K hθ hC (div_pos hb hC) g₀ hg₀
      rw [div_mul_cancel₀ b hC.ne'] at hsc
      exact down K hK hθ hξ ha h1 h2 _ hsc
    · rintro ⟨g, hg⟩
      obtain ⟨g', hg'⟩ := down K hK hθ (ξ := fun _ => a) measurable_const ha (fun _ => le_rfl)
        h1 g hg
      have hsc := scale_fixed K hθ ha (div_pos hC ha) g' hg'
      rw [div_mul_cancel₀ C ha.ne'] at hsc
      exact ⟨_, hsc⟩
  · intro θ hθ hr
    exact part_c K hK hθ hξ ha hab h1 h2 hr

end L1c

section C1part

noncomputable def phi (x : ℝ) : ℝ := x * (2 - x)

lemma phi_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : phi x ∈ Icc (0 : ℝ) 1 := by
  unfold phi
  constructor <;> nlinarith [hx.1, hx.2]

lemma phi_deriv (x : ℝ) : HasDerivWithinAt phi (2 - 2 * x) (Icc 0 1) x := by
  have h : HasDerivAt phi (1 * (2 - x) + x * (0 - 1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x))
  have e : (1 * (2 - x) + x * (0 - 1)) = 2 - 2 * x := by ring
  rw [e] at h
  exact h.hasDerivWithinAt

lemma phi_maps : MapsTo phi (Icc (0 : ℝ) 1) (Icc 0 1) := fun _ hx => phi_mem hx

lemma phi_cont : Continuous phi := by
  unfold phi
  fun_prop

noncomputable def phiI : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
  ⟨fun x => ⟨phi x, phi_mem x.2⟩, (phi_cont.comp continuous_subtype_val).subtype_mk _⟩

noncomputable def dphi : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => 2 - 2 * (x : ℝ), by fun_prop⟩

noncomputable def extR (f : C(Icc (0 : ℝ) 1, ℝ)) : ℝ → ℝ := IccExtend (zero_le_one' ℝ) f

lemma extR_of_mem (f : C(Icc (0 : ℝ) 1, ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extR f x = f ⟨x, hx⟩ := IccExtend_of_mem _ _ hx

lemma extR_cont (f : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (extR f) := f.continuous.Icc_extend'

lemma mem_deriv (p : C1Pairs) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (extR p.1.1) (extR p.1.2 x) (Icc 0 1) x := by
  rw [extR_of_mem _ hx]
  exact p.2 ⟨x, hx⟩

noncomputable def mkC1 (f f' : ℝ → ℝ)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hc : ContinuousOn f' (Icc (0 : ℝ) 1)) : C1Pairs :=
  ⟨(⟨fun x : Icc (0 : ℝ) 1 => f x,
      continuousOn_iff_continuous_domRestrict.1 (fun x hx => (hd x hx).continuousWithinAt)⟩,
    ⟨fun x : Icc (0 : ℝ) 1 => f' x, continuousOn_iff_continuous_domRestrict.1 hc⟩),
   fun x => (hd x x.2).congr (fun y hy => IccExtend_of_mem _ _ hy) (IccExtend_of_mem _ _ x.2)⟩

lemma mkC1_apply (f f' : ℝ → ℝ)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hc : ContinuousOn f' (Icc (0 : ℝ) 1)) (x : Icc (0 : ℝ) 1) :
    (mkC1 f f' hd hc).1.1 x = f x := rfl

noncomputable def Kfun (p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) :
    C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) :=
  ((1 / 4 : ℝ) • p.1.comp phiI, (1 / 4 : ℝ) • (p.2.comp phiI * dphi))

lemma Kfun_mem {p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)} (hp : p ∈ C1Pairs) :
    Kfun p ∈ C1Pairs := by
  intro x
  have h1 : HasDerivWithinAt (IccExtend (zero_le_one' ℝ) p.1) (p.2 (phiI x)) (Icc 0 1)
      (phi x) := hp (phiI x)
  have h2 := (h1.comp (x : ℝ) (phi_deriv x) phi_maps).const_mul (1 / 4 : ℝ)
  have key : ∀ y (hy : y ∈ Icc (0 : ℝ) 1), IccExtend (zero_le_one' ℝ) (Kfun p).1 y =
      1 / 4 * (IccExtend (zero_le_one' ℝ) p.1 ∘ phi) y := by
    intro y hy
    rw [IccExtend_of_mem _ _ hy, Function.comp_apply, IccExtend_of_mem _ _ (phi_mem hy)]
    rfl
  exact h2.congr (fun y hy => key y hy) (key x x.2)

noncomputable def Klin : C1Pairs →ₗ[ℝ] C1Pairs where
  toFun p := ⟨Kfun p.1, Kfun_mem p.2⟩
  map_add' p q := by
    apply Subtype.ext
    apply Prod.ext <;> ext x <;> simp [Kfun] <;> ring
  map_smul' c p := by
    apply Subtype.ext
    apply Prod.ext <;> ext x <;> simp [Kfun] <;> ring

noncomputable def Klin' : C1 →ₗ[ℝ] C1 := Klin

lemma Klin_bound (p : C1) : ‖Klin' p‖ ≤ 1 / 2 * ‖p‖ := by
  have hn : ‖Klin' p‖ = ‖Kfun p.1‖ := rfl
  have hp : ‖p‖ = ‖p.1‖ := rfl
  rw [hn, hp, Prod.norm_def]
  have h1 : ‖p.1.1‖ ≤ ‖p.1‖ := norm_fst_le _
  have h2 : ‖p.1.2‖ ≤ ‖p.1‖ := norm_snd_le _
  have h0 : 0 ≤ ‖p.1‖ := norm_nonneg _
  refine max_le ?_ ?_
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have h3 := p.1.1.norm_coe_le_norm (phiI x)
    show ‖(1 / 4 : ℝ) * p.1.1 (phiI x)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have h3 := p.1.2.norm_coe_le_norm (phiI x)
    show ‖(1 / 4 : ℝ) * (p.1.2 (phiI x) * (2 - 2 * (x : ℝ)))‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have h4 : ‖(2 - 2 * (x : ℝ))‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [x.2.1, x.2.2]
    have h5 : ‖p.1.2 (phiI x)‖ * ‖(2 - 2 * (x : ℝ))‖ ≤ ‖p.1‖ * 2 :=
      mul_le_mul (h3.trans h2) h4 (norm_nonneg _) h0
    linarith

noncomputable def Kc : C1 →L[ℝ] C1 := Klin'.mkContinuous (1 / 2) Klin_bound

lemma Kc_apply (p : C1) (x : Icc (0 : ℝ) 1) :
    (Kc p).1.1 x = 1 / 4 * p.1.1 (phiI x) := rfl

lemma Kc_norm : ‖Kc‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

lemma spec_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E) :
    specRadius K ≤ ‖K‖ := by
  refine limsup_le_of_le ?_ ?_
  · refine IsBoundedUnder.isCoboundedUnder_le ⟨0, ?_⟩
    rw [eventually_map]
    exact Eventually.of_forall fun n => Real.rpow_nonneg (norm_nonneg _) _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact root_le (norm_nonneg _) (norm_nonneg _) (by omega) (norm_pow_le' K (by omega))

lemma spec_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E →L[ℝ] E) :
    0 ≤ specRadius K :=
  le_limsup_of_frequently_le
    (Eventually.frequently (Eventually.of_forall fun n => Real.rpow_nonneg (norm_nonneg _) _))
    (spec_bdd K)

lemma fixedEq_two {c k y : ℝ} : FixedEq 2 c k y ↔ 0 ≤ k ∧ y = (c + Real.sqrt k) ^ 2 := by
  unfold FixedEq
  rw [Real.sqrt_eq_rpow, Real.rpow_two]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, fun h => absurd h (by norm_num), h3⟩

lemma exists_h (g : C1Pairs) (hg : ∀ x, 0 < g.1.1 x) :
    ∃ h : C1Pairs, ∀ x : Icc (0 : ℝ) 1,
      h.1.1 x = ((1 + (x : ℝ)) + Real.sqrt (1 / 4 * g.1.1 (phiI x))) ^ 2 := by
  set G := extR g.1.1 with hG
  set G' := extR g.1.2 with hG'
  have hGpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < G (phi x) := fun x hx => by
    rw [hG, extR_of_mem _ (phi_mem hx)]
    exact hg _
  have hd : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => ((1 + y) + Real.sqrt (1 / 4 * G (phi y))) ^ 2)
        (2 * ((1 + x) + Real.sqrt (1 / 4 * G (phi x))) *
          (1 + (1 / 4 * (G' (phi x) * (2 - 2 * x))) / (2 * Real.sqrt (1 / 4 * G (phi x)))))
        (Icc 0 1) x := by
    intro x hx
    have h1 := mem_deriv g (phi_mem hx)
    have h2 := (h1.comp x (phi_deriv x) phi_maps).const_mul (1 / 4 : ℝ)
    have hne : 1 / 4 * (extR g.1.1 ∘ phi) x ≠ 0 := by
      have := hGpos x hx
      simp only [Function.comp_apply]
      rw [← hG]
      positivity
    have h3 := h2.sqrt hne
    have h3' : HasDerivWithinAt (fun y => Real.sqrt (1 / 4 * G (phi y)))
        (1 / 4 * (G' (phi x) * (2 - 2 * x)) / (2 * Real.sqrt (1 / 4 * G (phi x)))) (Icc 0 1) x :=
      h3
    have h4 : HasDerivWithinAt (fun y => (1 + y) + Real.sqrt (1 / 4 * G (phi y)))
        (1 + 1 / 4 * (G' (phi x) * (2 - 2 * x)) / (2 * Real.sqrt (1 / 4 * G (phi x))))
        (Icc 0 1) x :=
      ((hasDerivWithinAt_id x (Icc (0 : ℝ) 1)).const_add 1).add h3'
    have h5 : HasDerivWithinAt (fun y => ((1 + y) + Real.sqrt (1 / 4 * G (phi y))) ^ 2)
        (((2 : ℕ) : ℝ) * ((1 + x) + Real.sqrt (1 / 4 * G (phi x))) ^ (2 - 1) *
          (1 + 1 / 4 * (G' (phi x) * (2 - 2 * x)) / (2 * Real.sqrt (1 / 4 * G (phi x)))))
        (Icc 0 1) x := h4.pow 2
    refine h5.congr_deriv ?_
    norm_num
  have hc : ContinuousOn (fun x => 2 * ((1 + x) + Real.sqrt (1 / 4 * G (phi x))) *
      (1 + (1 / 4 * (G' (phi x) * (2 - 2 * x))) / (2 * Real.sqrt (1 / 4 * G (phi x)))))
      (Icc (0 : ℝ) 1) := by
    have cG : Continuous G := extR_cont _
    have cG' : Continuous G' := extR_cont _
    have cphi : Continuous phi := phi_cont
    have c1 : Continuous (fun x => Real.sqrt (1 / 4 * G (phi x))) := by fun_prop
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.add continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))
    intro x hx
    have := hGpos x hx
    positivity
  refine ⟨mkC1 _ _ hd hc, fun x => ?_⟩
  rw [mkC1_apply, hG, extR_of_mem _ (phi_mem x.2)]
  rfl

end C1part

section C1b

lemma sqrt_quarter (t : ℝ) : Real.sqrt (1 / 4 * t) = 1 / 2 * Real.sqrt t := by
  rw [Real.sqrt_mul (by norm_num)]
  congr 1
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma no_fixed (ξ : Icc (0 : ℝ) 1 → ℝ) (hξ : ∀ x, ξ x = 1 + (x : ℝ)) :
    ¬ ∃ g : C1, IsFixedC1 Kc 2 ξ g := by
  rintro ⟨g, hg⟩
  have hg' : ∀ x : Icc (0 : ℝ) 1, 0 ≤ 1 / 4 * g.1.1 (phiI x) ∧
      g.1.1 x = ((1 + (x : ℝ)) + Real.sqrt (1 / 4 * g.1.1 (phiI x))) ^ 2 := fun x => by
    have := fixedEq_two.1 (hg x)
    rw [hξ] at this
    exact this
  set G := extR g.1.1 with hG
  have hGeq : ∀ x ∈ Icc (0 : ℝ) 1,
      G x = ((1 + x) + 1 / 2 * Real.sqrt (G (phi x))) ^ 2 := by
    intro x hx
    have := (hg' ⟨x, hx⟩).2
    rw [hG, extR_of_mem _ hx, extR_of_mem _ (phi_mem hx), ← sqrt_quarter]
    exact this
  have hu : ∀ x ∈ Icc (0 : ℝ) 1,
      Real.sqrt (G x) = 1 + x + 1 / 2 * Real.sqrt (G (phi x)) := by
    intro x hx
    rw [hGeq x hx, Real.sqrt_sq]
    have := Real.sqrt_nonneg (G (phi x))
    linarith [hx.1]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hG0 : 0 < G 0 := by
    rw [hGeq 0 h0]
    have := Real.sqrt_nonneg (G (phi 0))
    positivity
  have hd0 : HasDerivWithinAt G (extR g.1.2 0) (Icc 0 1) 0 := mem_deriv g h0
  have hs : HasDerivWithinAt (fun y => Real.sqrt (G y))
      (extR g.1.2 0 / (2 * Real.sqrt (G 0))) (Icc 0 1) 0 := hd0.sqrt hG0.ne'
  set d := extR g.1.2 0 / (2 * Real.sqrt (G 0)) with hd
  have hs' : HasDerivWithinAt (fun y => Real.sqrt (G y)) d (Icc 0 1) (phi 0) := by
    rw [hphi0]
    exact hs
  have hcomp : HasDerivWithinAt (fun y => Real.sqrt (G (phi y))) (d * (2 - 2 * 0)) (Icc 0 1) 0 :=
    hs'.comp 0 (phi_deriv 0) phi_maps
  have hR : HasDerivWithinAt (fun y => 1 + y + 1 / 2 * Real.sqrt (G (phi y)))
      (1 + 1 / 2 * (d * (2 - 2 * 0))) (Icc 0 1) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Icc (0 : ℝ) 1)).const_add 1).add (hcomp.const_mul (1 / 2))
  have hL : HasDerivWithinAt (fun y => 1 + y + 1 / 2 * Real.sqrt (G (phi y))) d (Icc 0 1) 0 :=
    hs.congr (fun y hy => (hu y hy).symm) (hu 0 h0).symm
  have := (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _ hL hR
  linarith

theorem part2 : ∃ (K : C1 →L[ℝ] C1) (θ : ℝ) (ξ : C1),
    (∀ f : C1, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ K f x) ∧
    0 < θ ∧ specRadius K ^ (1 / θ) < 1 ∧
    (∀ x, 0 < ξ x) ∧
    (∀ g : C1, (∀ x, 0 < g x) →
      ∃ h : C1, (∀ x, 0 < h x) ∧ ∀ x, FixedEq θ (ξ x) (K g x) (h x)) ∧
    (∀ C : ℝ, 0 < C → ∃ g, IsFixedC1 K θ (fun _ => C) g) ∧
    ¬ ∃ g, IsFixedC1 K θ ξ g := by
  refine ⟨Kc, 2, mkC1 (fun x => 1 + x) (fun _ => 1)
    (fun x _ => ((hasDerivWithinAt_id x _).const_add 1)) continuousOn_const,
    ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf x
    show 0 ≤ 1 / 4 * f.1.1 (phiI x)
    exact mul_nonneg (by norm_num) (hf (phiI x))
  · exact Real.rpow_lt_one (spec_nonneg _)
      ((spec_le_norm _).trans_lt (Kc_norm.trans_lt (by norm_num))) (by norm_num)
  · intro x
    show 0 < 1 + (x : ℝ)
    linarith [x.2.1]
  · intro g hg
    obtain ⟨h, hh⟩ := exists_h g hg
    have hk : ∀ x : Icc (0 : ℝ) 1, 0 < 1 / 4 * g.1.1 (phiI x) := fun x =>
      mul_pos (by norm_num) (hg (phiI x))
    refine ⟨h, fun x => ?_, fun x => ?_⟩
    · show 0 < h.1.1 x
      rw [hh]
      have := Real.sqrt_nonneg (1 / 4 * g.1.1 (phiI x))
      have := x.2.1
      positivity
    · exact fixedEq_two.2 ⟨(hk x).le, hh x⟩
  · intro C hC
    refine ⟨mkC1 (fun _ => 4 * C ^ 2) (fun _ => 0) (fun x _ => hasDerivWithinAt_const x _ _)
      continuousOn_const, fun x => ?_⟩
    refine fixedEq_two.2 ⟨?_, ?_⟩
    · show 0 ≤ 1 / 4 * (4 * C ^ 2)
      positivity
    · show 4 * C ^ 2 = (C + Real.sqrt (1 / 4 * (4 * C ^ 2))) ^ 2
      rw [show (1 / 4 * (4 * C ^ 2) : ℝ) = C ^ 2 by ring, Real.sqrt_sq hC.le]
      ring
  · exact no_fixed _ (fun x => rfl)

end C1b

end OMA.S_mo_326864_c2.Sol2

open OMA.S_mo_326864_c2.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_326864_c2.main :=
  ⟨fun X _ _ _ _ μ _ K hK ξ hξ hS => part1 X μ K hK ξ hξ hS, part2⟩
