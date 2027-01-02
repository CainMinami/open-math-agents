import OMAStatements.S_mo_354730_c2

open Set Filter
open scoped Topology

namespace OMA.S_mo_354730_c2

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
  {S : ℝ → X →L[ℝ] X} {f : ℝ × X → X} {η : X} {T a b : ℝ} {y : ℝ → X}

/- 变常数积分在时间对角线附近的一阶近似。 -/
omit [IsOrderedAddMonoid X] [HasSolidNorm X] in
private lemma short_step (hS : PositiveAnalytic S)
    (hf : LocallyLipschitzOn (Ico 0 T ×ˢ (univ : Set X)) f)
    (ha : 0 ≤ a) (hb : b < T) (hy : Mild S f a b y)
    {t : ℝ} (ht : t ∈ Ico a b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] t,
      ‖y u - (S (u-t) (y t) + (u-t) • f (t, y t))‖ ≤ ε * (u-t) := by
  let F := fun p : ℝ × ℝ => S (p.1 - p.2) (f (p.2, y p.2))
  have hfy : ContinuousOn (fun s => f (s, y s)) (Icc a b) :=
    hf.continuousOn.comp (continuousOn_id.prodMk hy.1)
      (fun s hs => ⟨⟨ha.trans hs.1, hs.2.trans_lt hb⟩, mem_univ _⟩)
  have hF : ContinuousOn F (univ ×ˢ Icc a b) := by
    exact hS.strong.comp_continuousOn
      ((continuous_fst.sub continuous_snd).continuousOn.prodMk
        (hfy.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
  have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hF (x := (t,t)) ⟨mem_univ _, ht'⟩) ε he
  filter_upwards [Ioc_mem_nhdsGT ht.2, Ioo_mem_nhdsGT (lt_add_of_pos_right t hd)]
    with u hu hdu
  have hc : ContinuousOn (fun s => F (u, s)) (uIcc t u) := by
    rw [uIcc_of_le hu.1.le]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨mem_univ _, ht.1.trans hs.1, hs.2.trans hu.2⟩)
  rw [hy.2 t ht' u ⟨hu.1.le, hu.2⟩, add_sub_add_left_eq_sub]
  change ‖(∫ s in t..u, F (u,s)) - (u-t) • f (t,y t)‖ ≤ _
  rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
    hc.intervalIntegrable intervalIntegrable_const]
  have hbound : ∀ s ∈ uIoc t u, ‖F (u,s) - f (t,y t)‖ ≤ ε := by
    rw [uIoc_of_le hu.1.le]
    intro s hs
    have hdist : dist (u,s) (t,t) < δ := by
      simp only [Prod.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1),
        abs_of_pos (sub_pos.mpr hs.1), max_lt_iff]
      constructor <;> linarith [hdu.2, hs.2]
    have hh := hδ (x := (u,s)) ⟨mem_univ _, ht.1.trans hs.1.le, hs.2.trans hu.2⟩ hdist
    have hdiag : F (t,t) = f (t,y t) := by simp [F, hS.zero]
    rw [hdiag, dist_eq_norm] at hh
    exact hh.le
  simpa only [abs_of_pos (sub_pos.mpr hu.1)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/- 在解与截断解两条紧曲线的并集上选取同一个 Lipschitz 常数。 -/
omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma path_lip (hf : LocallyLipschitzOn (Ico 0 T ×ˢ (univ : Set X)) f)
    (ha : 0 ≤ a) (hb : b < T) (hy : ContinuousOn y (Icc a b)) (η : X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b,
      ‖f (t, η ⊔ y t) - f (t, y t)‖ ≤ L * ‖(η ⊔ y t) - y t‖ := by
  let p := fun t => (t, η ⊔ y t)
  let q := fun t => (t, y t)
  have hp : ContinuousOn p (Icc a b) :=
    continuousOn_id.prodMk (continuousOn_const.sup hy)
  have hq : ContinuousOn q (Icc a b) := continuousOn_id.prodMk hy
  have hc := (isCompact_Icc.image_of_continuousOn hp).union
    (isCompact_Icc.image_of_continuousOn hq)
  have hsub : p '' Icc a b ∪ q '' Icc a b ⊆ Ico 0 T ×ˢ (univ : Set X) := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
      exact ⟨⟨ha.trans ht.1, ht.2.trans_lt hb⟩, mem_univ _⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc (hf.mono hsub)
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro t ht
  have h := hL.dist_le_mul (p t) (Or.inl ⟨t,ht,rfl⟩) (q t) (Or.inr ⟨t,ht,rfl⟩)
  rw [Prod.dist_eq (x := p t) (y := q t)] at h
  simp only [p, q, dist_self, max_eq_right dist_nonneg] at h
  simpa only [dist_eq_norm] using h

/- 把锥外误差向固定终点传播，借半群律消去线性主项。 -/
omit [CompleteSpace X] in
private lemma transport {R : X →L[ℝ] X} (hR : Monotone R)
    {v d z : X} (hd : 0 ≤ d) (hz : η ≤ z) {M : ℝ} (hM : ‖R‖ ≤ M) :
    ‖R ((η ⊔ v) - v)‖ ≤ ‖R d‖ + M * ‖z - v - d‖ := by
  have hpos : 0 ≤ R ((η ⊔ v) - v) := by
    simpa using hR (show (0 : X) ≤ (η ⊔ v) - v from sub_nonneg.mpr le_sup_right)
  have hle : (η ⊔ v) - v ≤ d + |z - v - d| := by
    rw [sup_sub, sub_self]
    refine sup_le ((sub_le_sub hz (le_refl v)).trans ?_) (add_nonneg hd (abs_nonneg _))
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  calc
    _ ≤ ‖R (d + |z - v - d|)‖ := norm_le_norm_of_abs_le_abs
      (by rw [abs_of_nonneg hpos]; exact (hR hle).trans (le_abs_self _))
    _ ≤ _ := by
      rw [map_add]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      have hh := R.le_opNorm |z - v - d|
      rw [norm_abs_eq_norm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))


/- 对每个终点 c 独立估计 g c。若 d 有正值，取 d(t)/exp(Kt)
的最大点为终点，由右侧斜率比较得矛盾。 -/
private lemma comparison {d : ℝ → ℝ} (hd : ContinuousOn d (Icc a b))
    {K : ℝ} (hK : 0 ≤ K) (g : ℝ → ℝ → ℝ)
    (hg : ∀ c ∈ Icc a b, ContinuousOn (g c) (Icc a c))
    (hzero : ∀ c ∈ Icc a b, g c a = 0)
    (hdiag : ∀ c ∈ Icc a b, g c c = d c)
    (hslope : ∀ c ∈ Icc a b, ∀ t ∈ Ico a c, ∀ r : ℝ, K * d t < r →
      ∃ᶠ u in 𝓝[>] t, slope (g c) t u < r) :
    ∀ t ∈ Icc a b, d t ≤ 0 := by
  intro t ht
  by_contra! hpos
  let E := fun s : ℝ => Real.exp (K * s)
  have hE : ∀ s, 0 < E s := fun _ => Real.exp_pos _
  have hcE : Continuous E := by unfold E; fun_prop
  obtain ⟨c,hc,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (hd.div hcE.continuousOn (fun s _ => (hE s).ne'))
  let C := d c / E c
  have hC : 0 < C := (div_pos hpos (hE t)).trans_le (hmax ht)
  have hupper : ∀ s ∈ Icc a b, d s ≤ C * E s :=
    fun s hs => (div_le_iff₀ (hE s)).mp (hmax hs)
  let B := fun s => C * E s - C * E a
  have hB : Continuous B :=
    (continuous_const.mul hcE).sub continuous_const
  have hB' : ∀ s ∈ Ico a c, HasDerivWithinAt B (K * (C * E s)) (Ici s) s := by
    intro s _
    have he' : HasDerivAt E (E s * K) s := by
      simpa [E] using ((hasDerivAt_id' s).const_mul K).exp
    rw [show K * (C * E s) = C * (E s * K) by ring]
    exact ((he'.const_mul C).sub_const (C * E a)).hasDerivWithinAt
  have hstart : g c a ≤ B a := by simp [B, hzero c hc]
  have hfinish : g c c ≤ B c := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (hg c hc)
      hstart hB.continuousOn hB' ?_ (right_mem_Icc.mpr hc.1)
    intro s hs r hr
    exact hslope c hc s hs r
      ((mul_le_mul_of_nonneg_left (hupper s ⟨hs.1, hs.2.le.trans hc.2⟩) hK).trans_lt hr)
  rw [hdiag c hc] at hfinish
  have heq : C * E c = d c := div_mul_cancel₀ _ (hE c).ne'
  unfold B at hfinish
  linarith [mul_pos hC (hE a)]

omit [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] in
private lemma step_error {P : X →L[ℝ] X} {x v z w F G : X} {h ε L : ℝ}
    (hh : 0 < h) (hz : ‖z - (P x + h • F)‖ ≤ ε * h)
    (hv : ‖v - (P w + h • G)‖ ≤ ε * h) (hl : ‖F - G‖ ≤ L * ‖x - w‖) :
    ‖z - v - P (x-w)‖ ≤ (ε + ε + L * ‖x - w‖) * h := by
  have heq : z - v - P (x-w) =
      (z - (P x + h • F) - (v - (P w + h • G))) + h • (F - G) := by
    rw [map_sub, smul_sub]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hz hv))
    (mul_le_mul_of_nonneg_left hl hh.le)).trans ?_
  exact le_of_eq (by ring)

private lemma stays_above (hS : PositiveAnalytic S)
    (hf : LocallyLipschitzOn (Ico 0 T ×ˢ (univ : Set X)) f)
    (htan : Tangent S f η T) (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
    (hy : Mild S f a b y) (hi : η ≤ y a) : ∀ t ∈ Icc a b, η ≤ y t := by
  obtain ⟨M,hM,hbound⟩ := hS.bounded T ((ha.trans_lt hab).trans hb)
  obtain ⟨L,hL,hlip⟩ := path_lip hf ha hb hy.1 η
  let D := fun t => (η ⊔ y t) - y t
  let g := fun c t => ‖S (c-t) (D t)‖
  have hD : ContinuousOn D (Icc a b) :=
    (continuousOn_const.sup hy.1).sub hy.1
  have hg : ∀ c ∈ Icc a b, ContinuousOn (g c) (Icc a c) := by
    intro c hc
    exact (hS.strong.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk
        (hD.mono (Icc_subset_Icc_right hc.2)))).norm
  have hzero : ∀ c ∈ Icc a b, g c a = 0 := by
    intro c _
    simp [g, D, sup_eq_right.mpr hi]
  have hdiag : ∀ c ∈ Icc a b, g c c = ‖D c‖ := by
    intro c _
    simp [g, hS.zero]
  have hslope : ∀ c ∈ Icc a b, ∀ t ∈ Ico a c, ∀ r : ℝ, M * L * ‖D t‖ < r →
      ∃ᶠ u in 𝓝[>] t, slope (g c) t u < r := by
    intro c hc t ht r hr
    have ht' : t ∈ Ico a b := ⟨ht.1, ht.2.trans_le hc.2⟩
    have ht0 := ha.trans ht.1
    obtain ⟨ε, he, her⟩ : ∃ ε : ℝ, 0 < ε ∧ M * (ε + ε + L * ‖D t‖) < r := by
      refine ⟨(r - M * L * ‖D t‖) / (4 * M), div_pos (sub_pos.mpr hr) (by positivity), ?_⟩
      linarith only [hr, mul_div_cancel₀ (r - M * L * ‖D t‖) (show 4 * M ≠ 0 by positivity)]
    have htan' := htan t ⟨ht0, ht'.2.trans hb⟩ (η ⊔ y t) le_sup_left ε he
    have hstep := short_step hS hf ha hb hy ht' he
    have hnear : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t c := Ioc_mem_nhdsGT ht.2
    refine ((htan'.and_eventually hstep).and_eventually hnear).mono ?_
    rintro u ⟨⟨⟨z,hz,hez⟩,hey⟩,hu⟩
    have htu := sub_pos.mpr hu.1
    have huc := sub_nonneg.mpr hu.2
    have hnorm : ‖S (c-u)‖ ≤ M := hbound _ ⟨huc, by linarith [hu.1, hc.2]⟩
    have hpos : 0 ≤ S (u-t) (D t) := by
      have hd : 0 ≤ D t := sub_nonneg.mpr le_sup_right
      simpa using (hS.positive _ htu.le hd)
    have herr := step_error htu hez hey (hlip t ⟨ht'.1, ht'.2.le⟩)
    have hprop := transport (v := y u) (hS.positive _ huc) hpos hz hnorm
    rw [← hS.add _ _ huc htu.le, sub_add_sub_cancel] at hprop
    have hinc : g c u ≤ g c t + M * ((ε + ε + L * ‖D t‖) * (u-t)) :=
      hprop.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hM.le))
    rw [slope_def_field, div_lt_iff₀ htu]
    linarith only [hinc, mul_lt_mul_of_pos_right her htu]
  have hfinal := comparison hD.norm (mul_nonneg hM.le hL) g hg hzero hdiag hslope
  intro t ht
  have hz : D t = 0 := norm_eq_zero.mp (le_antisymm (hfinal t ht) (norm_nonneg _))
  exact sup_eq_right.mp (sub_eq_zero.mp hz)

end OMA.S_mo_354730_c2

open OMA.S_mo_354730_c2

theorem OMA.solution : type_of% @OMA.S_mo_354730_c2.main := by
  intro X _ _ _ _ _ _ _ T _ S f η hS hf
  constructor
  · intro htan a b ha hab hb y₀ y h₀ hya hy
    exact stays_above hS hf htan ha hab hb hy (hya.symm ▸ h₀)
  · intro hex hinv t ht x hx ε he
    obtain ⟨b,htb,hb,y,hyt,hy⟩ := hex t ht x hx
    have hi := hinv t b ht.1 htb hb x y hx hyt hy
    have hstep := short_step hS hf ht.1 hb hy (t := t) ⟨le_rfl,htb⟩ he
    rw [hyt] at hstep
    apply Eventually.frequently
    filter_upwards [hstep, Ioc_mem_nhdsGT htb] with u hu hut
    exact ⟨y u, hi u ⟨hut.1.le, hut.2⟩, hu⟩
