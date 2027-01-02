import OMAReductions.R_oeis_a222066_R1

-- Credit: @PerthMoose (AI-generated Lean formalisation by OpenAI ChatGPT)
-- Registered parent and finite-window infrastructure: @flash631.
-- The parent's finite truncation and averaging methods acknowledge @nixhound.
-- Classical periodic packing density, not the optimal packing conjecture.
-- General density formula: Andrei Okounkov, The magic of 8 and 24 (ICM 2022),
-- equation (69), DOI 10.4171/ICM2022/203 (reference, not a claim of authorship).
-- Related prior formalisation: Sphere Packing in Lean, Density of packings,
-- Theorem 2.5, PeriodicSpherePacking.density_eq.
-- https://thefundamentaltheor3m.github.io/Sphere-Packing-Lean/blueprint/sec-packings-density.html
-- References located after this proof was independently drafted; no external proof code used.
-- Root statement: @DerDomme; parent reduction #431441: @flash631.
-- Parent also acknowledges @MatthewTomas for the related integer grid formulation.
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
open OMA.S_oeis_a222066 OMA.R_oeis_a222066_R1

namespace PeriodicDensityFive

abbrev E := EuclideanSpace ℝ (Fin 5)

def Centers (a : ℝ) (S : Finset E) : Set E :=
  {z | ∃ x ∈ S, ∃ k : Fin 5 → ℤ, ∀ i, z i = x i + a * (k i : ℝ)}

abbrev Separated (a : ℝ) (S : Finset E) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ k : Fin 5 → ℤ, x ≠ y ∨ k ≠ 0 →
    4 ≤ ∑ i, (x i - y i + a * (k i : ℝ))^2

lemma translated_gap {a : ℝ} {S : Finset E} (h : Separated a S)
    {x y p q : E} (hx : x ∈ S) (hy : y ∈ S) {k l : Fin 5 → ℤ}
    (hp : ∀ i, p i = x i + a * (k i : ℝ))
    (hq : ∀ i, q i = y i + a * (l i : ℝ))
    (hne : x ≠ y ∨ k - l ≠ 0) : 2 ≤ dist p q := by
  have hg := h x hx y hy (k-l) hne
  have he : (∑ i, (x i - y i + a * ((k-l) i : ℝ))^2) = dist p q ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.dist_eq, sq_abs, hp, hq, Pi.sub_apply, Int.cast_sub]
    ring
  rw [he] at hg
  nlinarith only [hg, dist_nonneg (x := p) (y := q)]

lemma packing {a : ℝ} {S : Finset E} (h : Separated a S) :
    IsSpherePacking (Centers a S) := by
  intro p hp q hq hn
  obtain ⟨x,hx,k,hpk⟩ := hp
  obtain ⟨y,hy,l,hql⟩ := hq
  apply translated_gap h hx hy hpk hql
  by_contra! hh
  have hk := sub_eq_zero.mp hh.2
  apply hn
  ext i
  rw [hpk,hql,hh.1,hk]

def cell (a : ℝ) (c : E) : Set E :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i => Set.Ico (c i) (c i + a))

lemma mem_cell {a : ℝ} {c t : E} :
    t ∈ cell a c ↔ ∀ i, c i ≤ t i ∧ t i < c i + a := by
  change (∀ i ∈ (Set.univ : Set (Fin 5)), c i ≤ t i ∧ t i < c i + a) ↔ _
  simp

lemma cell_measurable (a : ℝ) (c : E) : MeasurableSet (cell a c) := by
  exact (PiLp.volume_preserving_ofLp (Fin 5)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma cell_volume (a : ℝ) (c : E) :
    volume (cell a c) = (ENNReal.ofReal a)^5 := by
  unfold cell
  rw [(PiLp.volume_preserving_ofLp (Fin 5)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp

lemma cell_dist {a : ℝ} (ha : 0 < a) {c t : E} (ht : t ∈ cell a c) :
    dist t c ≤ 5*a := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hc := mem_cell.mp ht
  calc
    (∑ i, ‖(t-c).ofLp i‖^2) ≤ ∑ _i : Fin 5, a^2 := by
      apply Finset.sum_le_sum
      intro i _
      change |t i-c i|^2 ≤ a^2
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [(hc i).1], by linarith [(hc i).2]⟩) 2
    _ ≤ (5*a)^2 := by simp; nlinarith [sq_nonneg a]

noncomputable def shiftIndex (a : ℝ) (t x : E) (i : Fin 5) : ℤ :=
  ⌊(t i - x i) / a⌋

noncomputable def nearestCell (a : ℝ) (t x : E) : E :=
  WithLp.toLp 2 (fun i => x i + a * (shiftIndex a t x i : ℝ))

lemma nearest_apply (a : ℝ) (t x : E) (i : Fin 5) :
    nearestCell a t x i = x i + a * (shiftIndex a t x i : ℝ) := rfl

lemma nearest_mem {a : ℝ} (ha : 0 < a) (t x : E) :
    t ∈ cell a (nearestCell a t x) := by
  apply mem_cell.mpr
  intro i
  rw [nearest_apply]
  have h₁ := (le_div_iff₀ ha).mp (Int.floor_le ((t i-x i)/a))
  have h₂ := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((t i-x i)/a))
  change (shiftIndex a t x i : ℝ) * a ≤ t i-x i at h₁
  change t i-x i < ((shiftIndex a t x i : ℝ)+1)*a at h₂
  constructor <;> nlinarith only [h₁,h₂]

lemma nearest_unique {a : ℝ} (ha : 0 < a) {t x c : E} {k : Fin 5 → ℤ}
    (hk : ∀ i, c i = x i + a * (k i : ℝ)) (ht : t ∈ cell a c) :
    nearestCell a t x = c := by
  ext i
  have hi := mem_cell.mp ht i
  rw [hk] at hi
  have hf : shiftIndex a t x i = k i := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ ha).mpr
      nlinarith only [hi.1]
    · apply (div_lt_iff₀ ha).mpr
      nlinarith only [hi.2]
  rw [nearest_apply, hf, hk]

lemma nearest_inj {a : ℝ} {S : Finset E} (h : Separated a S) (t : E) :
    Set.InjOn (nearestCell a t) (S : Set E) := by
  intro x hx y hy he
  by_contra hn
  have hg := translated_gap h hx hy (nearest_apply a t x) (nearest_apply a t y)
    (Or.inl hn)
  rw [he, dist_self] at hg
  norm_num at hg

noncomputable def centersWithin (a : ℝ) (S : Finset E) (h : Separated a S)
    (r : ℝ) : Finset E :=
  (finite_truncation (Centers a S) (packing h) r).toFinset

lemma mem_within {a : ℝ} {S : Finset E} {h : Separated a S} {r : ℝ} {c : E} :
    c ∈ centersWithin a S h r ↔ c ∈ Centers a S ∧ dist c 0 ≤ r := by
  simp [centersWithin, Set.Finite.mem_toFinset, Metric.mem_closedBall]

lemma card_bounds {a : ℝ} (S : Finset E) (ha : 0 < a) (h : Separated a S) (r : ℝ) :
    (S.card : ℝ) * (volume (Metric.ball (0 : E) (r-5*a))).toReal ≤
      ((centersWithin a S h r).card : ℝ) * a^5 ∧
    ((centersWithin a S h r).card : ℝ) * a^5 ≤
      (S.card : ℝ) * (volume (Metric.ball (0 : E) (r+5*a+1))).toReal := by
  classical
  let F := centersWithin a S h r
  let f (c : E) := (cell a c).indicator (fun _ => (1 : ENNReal))
  let L := Metric.ball (0 : E) (r-5*a)
  let U := Metric.ball (0 : E) (r+5*a+1)
  have count (t : E) : ((F.filter fun c => t ∈ cell a c).card : ENNReal) =
      ∑ c ∈ F, f c t := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      f, indicator_apply]
  have sub (t : E) : (F.filter fun c => t ∈ cell a c) ⊆ S.image (nearestCell a t) := by
    intro c hc
    obtain ⟨hcF,hct⟩ := Finset.mem_filter.mp hc
    obtain ⟨x,hx,k,hk⟩ := (mem_within.mp hcF).1
    exact Finset.mem_image.mpr ⟨x,hx,nearest_unique ha hk hct⟩
  have sub' (t : E) (ht : t ∈ L) :
      S.image (nearestCell a t) ⊆ (F.filter fun c => t ∈ cell a c) := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    have hm := nearest_mem ha t x
    refine Finset.mem_filter.mpr ⟨mem_within.mpr ⟨⟨x,hx,shiftIndex a t x,
      nearest_apply a t x⟩,?_⟩,hm⟩
    have hd := cell_dist ha hm
    have hr : dist t 0 < r-5*a := Metric.mem_ball.mp ht
    have hh := dist_triangle (nearestCell a t x) t (0 : E)
    rw [dist_comm (nearestCell a t x) t] at hh
    linarith
  have low (t : E) : L.indicator (fun _ => (S.card : ENNReal)) t ≤ ∑ c ∈ F, f c t := by
    by_cases ht : t ∈ L
    · rw [indicator_of_mem ht, ← count]
      have hh := Finset.card_le_card (sub' t ht)
      rw [Finset.card_image_of_injOn (nearest_inj h t)] at hh
      exact_mod_cast hh
    · rw [indicator_of_notMem ht]
      exact bot_le
  have high (t : E) : ∑ c ∈ F, f c t ≤ U.indicator (fun _ => (S.card : ENNReal)) t := by
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht, ← count]
      have hh := (Finset.card_le_card (sub t)).trans Finset.card_image_le
      exact_mod_cast hh
    · rw [indicator_of_notMem ht]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro c hc
      apply indicator_of_notMem
      intro htc
      apply ht
      have hh := dist_triangle t c (0 : E)
      have hd := cell_dist ha htc
      have hr := (mem_within.mp hc).2
      apply Metric.mem_ball.mpr
      linarith
  have iq (c : E) : ∫⁻ t, f c t = (ENNReal.ofReal a)^5 := by
    simp [f, lintegral_indicator (cell_measurable a c), cell_volume]
  have lo := lintegral_mono (μ := (volume : Measure E)) low
  have hi := lintegral_mono (μ := (volume : Measure E)) high
  rw [lintegral_indicator (show MeasurableSet L from measurableSet_ball),
    lintegral_finsetSum F (fun c _ => measurable_const.indicator (cell_measurable a c))] at lo
  rw [lintegral_finsetSum F (fun c _ => measurable_const.indicator (cell_measurable a c)),
    lintegral_indicator (show MeasurableSet U from measurableSet_ball)] at hi
  change (∫⁻ t, (S.card : ENNReal) ∂volume.restrict L) ≤
    ∑ c ∈ F, ∫⁻ t, f c t at lo
  change (∑ c ∈ F, ∫⁻ t, f c t) ≤
    ∫⁻ t, (S.card : ENNReal) ∂volume.restrict U at hi
  simp only [iq,Finset.sum_const,nsmul_eq_mul,lintegral_const,Measure.restrict_apply_univ] at lo hi
  have hlo := ENNReal.toReal_mono
    (by finiteness : (F.card : ENNReal) * (ENNReal.ofReal a)^5 ≠ ⊤) lo
  have hhi := ENNReal.toReal_mono
    (by finiteness : (S.card : ENNReal) * volume U ≠ ⊤) hi
  exact ⟨by simpa [F,L,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,mul_comm] using hlo,
    by simpa [F,U,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,mul_comm] using hhi⟩

lemma ball_union_measure {a : ℝ} {S : Finset E} (h : Separated a S) (r : ℝ) :
    volume (⋃ c ∈ centersWithin a S h r, Metric.ball c 1) =
      ((centersWithin a S h r).card : ENNReal) * volume (Metric.ball (0 : E) 1) := by
  classical
  let F := centersWithin a S h r
  have hd : (F : Set E).PairwiseDisjoint (fun x : E => Metric.ball x (1:ℝ)) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    simpa only [one_add_one_eq_two] using packing h x (mem_within.mp hx).1
      y (mem_within.mp hy).1 hxy
  change volume (⋃ c ∈ F, Metric.ball c 1) = _
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
  simp [Measure.addHaar_ball_center volume, Finset.sum_const, nsmul_eq_mul,F]

lemma ball_union_volume {a : ℝ} {S : Finset E} (h : Separated a S) (r : ℝ) :
    (volume (⋃ c ∈ centersWithin a S h r, Metric.ball c 1)).toReal =
      ((centersWithin a S h r).card : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal := by
  rw [ball_union_measure h r, ENNReal.toReal_mul]
  simp

lemma ball_bounds {a : ℝ} {S : Finset E} (h : Separated a S) (r : ℝ) :
    ((centersWithin a S h (r-1)).card : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal ≤
      (volume ((⋃ c ∈ Centers a S, Metric.ball c 1) ∩ Metric.ball (0 : E) r)).toReal ∧
    (volume ((⋃ c ∈ Centers a S, Metric.ball c 1) ∩ Metric.ball (0 : E) r)).toReal ≤
      ((centersWithin a S h (r+1)).card : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal := by
  let P := (⋃ c ∈ Centers a S, Metric.ball c 1) ∩ Metric.ball (0 : E) r
  have hlow : (⋃ c ∈ centersWithin a S h (r-1), Metric.ball c 1) ⊆ P := by
    intro t ht
    simp only [Set.mem_iUnion, exists_prop] at ht
    obtain ⟨c,hc,htc⟩ := ht
    have hh := mem_within.mp hc
    refine ⟨?_,?_⟩
    · simp only [Set.mem_iUnion, exists_prop]
      exact ⟨c,hh.1,htc⟩
    · apply Metric.mem_ball.mpr
      have hd := dist_triangle t c (0:E)
      linarith [Metric.mem_ball.mp htc,hh.2]
  have hupp : P ⊆ ⋃ c ∈ centersWithin a S h (r+1), Metric.ball c 1 := by
    rintro t ⟨ht,hr⟩
    simp only [Set.mem_iUnion, exists_prop] at ht ⊢
    obtain ⟨c,hc,htc⟩ := ht
    refine ⟨c,mem_within.mpr ⟨hc,?_⟩,htc⟩
    have hh := dist_triangle_left c 0 t
    linarith [Metric.mem_ball.mp hr, Metric.mem_ball.mp htc]
  have hP : volume P ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  have hU : volume (⋃ c ∈ centersWithin a S h (r+1), Metric.ball c 1) ≠ ⊤ := by
    rw [ball_union_measure h (r+1)]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  have l := ENNReal.toReal_mono hP (measure_mono hlow)
  have u := ENNReal.toReal_mono hU (measure_mono hupp)
  rw [ball_union_volume h (r-1)] at l
  rw [ball_union_volume h (r+1)] at u
  exact ⟨l,u⟩

lemma volume_radius (r : ℝ) (hr : 0 < r) :
    (volume (Metric.ball (0 : E) r)).toReal =
      r^5 * (volume (Metric.ball (0 : E) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma density {a : ℝ} (S : Finset E) (ha : 0 < a) (h : Separated a S) :
    centerDensity (Centers a S) = (S.card : ℝ) / a^5 := by
  let V := (volume (Metric.ball (0 : E) 1)).toReal
  let b := (S.card : ℝ) * V / a^5
  have hv : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  let g (r : ℝ) := (volume ((⋃ c ∈ Centers a S, Metric.ball c 1) ∩
    Metric.ball (0 : E) r)).toReal / (volume (Metric.ball (0 : E) r)).toReal
  let low (r : ℝ) := (1 - (5*a+1)/r)^5 * b
  let high (r : ℝ) := (1 + (5*a+2)/r)^5 * b
  have hlow : Tendsto low atTop (𝓝 b) := by
    have ht : Tendsto (fun r : ℝ => 1-(5*a+1)/r) atTop (𝓝 (1-0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [low] using (ht.pow 5).mul_const b
  have hhigh : Tendsto high atTop (𝓝 b) := by
    have ht : Tendsto (fun r : ℝ => 1+(5*a+2)/r) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [high] using (ht.pow 5).mul_const b
  have he : ∀ᶠ r : ℝ in atTop, low r ≤ g r ∧ g r ≤ high r := by
    filter_upwards [eventually_gt_atTop (5*a+2)] with r hr
    have hr0 : 0 < r := by linarith
    have hl0 : 0 < r-1-5*a := by linarith
    have hu0 : 0 < r+1+5*a+1 := by linarith
    obtain ⟨cl,_⟩ := card_bounds S ha h (r-1)
    obtain ⟨_,cu⟩ := card_bounds S ha h (r+1)
    obtain ⟨bl,bu⟩ := ball_bounds h r
    rw [volume_radius _ hl0] at cl
    rw [volume_radius _ hu0] at cu
    have cl' := (div_le_iff₀ (pow_pos ha 5)).2 cl
    have cu' := (le_div_iff₀ (pow_pos ha 5)).2 cu
    have cl'' := (mul_le_mul_of_nonneg_right cl' hv.le).trans bl
    have cu'' := bu.trans (mul_le_mul_of_nonneg_right cu' hv.le)
    have den : 0 < r^5 * V := mul_pos (pow_pos hr0 5) hv
    change low r ≤ g r ∧ g r ≤ high r
    unfold g
    rw [volume_radius r hr0]
    change low r ≤ _ / (r^5*V) ∧ _ / (r^5*V) ≤ high r
    constructor
    · apply (le_div_iff₀ den).2
      refine (le_of_eq ?_).trans cl''
      dsimp [low,b,V]
      field_simp [ne_of_gt ha, ne_of_gt hr0] <;> ring
    · apply (div_le_iff₀ den).2
      refine cu''.trans (le_of_eq ?_)
      dsimp [high,b,V]
      field_simp [ne_of_gt ha, ne_of_gt hr0] <;> ring
  have ht : Tendsto g atTop (𝓝 b) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlow hhigh (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
  unfold centerDensity upperDensity
  change Filter.limsup g atTop / V = _
  rw [ht.limsup_eq]
  dsimp [b]
  field_simp [ne_of_gt hv, ne_of_gt ha]

end PeriodicDensityFive

theorem OMA.solution : OMA.R_oeis_a222066_R1.H1 := by
  intro a S ha h
  exact PeriodicDensityFive.density S ha h
