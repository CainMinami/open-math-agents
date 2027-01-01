import OMAStatements.S_mo_261343_c2

open MeasureTheory Metric Set
open scoped ENNReal NNReal
noncomputable section
namespace OMA.S_mo_261343_c2

variable {n : ℕ} {m s e r : ℝ} {K : Type} [RCLike K]

private def tube (K : Type) [RCLike K] (n : ℕ) (m s e : ℝ) : Set (Coeff n) :=
  {a | a ∈ ball (0 : Coeff n) m ∧ ∃ z : K, ‖z‖ ≤ s ∧ ‖poly a z‖ < e}

private lemma tube_open : IsOpen (tube K n m s e) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro a ⟨ha, z, hz, h⟩
  have hc : Continuous (fun b : Coeff n => ‖poly b z‖) := by
    unfold poly
    fun_prop
  exact ⟨ball 0 m ∩ {b : Coeff n | ‖poly b z‖ < e},
    fun b hb => ⟨hb.1, z, hz, hb.2⟩, isOpen_ball.inter (isOpen_lt hc continuous_const),
    ha, h⟩

private lemma sound {p : Coeff n × ℝ} (hp : certified K m s e p) :
    cube p ⊆ tube K n m s e := by
  rintro b hb
  have hd : dist p.1 b ≤ p.2 := by rw [dist_comm]; exact mem_closedBall.mp hb
  obtain ⟨_, hm, z, hz, he⟩ := hp
  refine ⟨?_, z, hz, ?_⟩
  · rw [mem_ball, dist_zero_right]
    rw [dist_eq_norm] at hd
    exact (norm_le_norm_add_norm_sub p.1 b).trans_lt
      ((add_le_add_right hd _).trans_lt hm)
  refine (norm_le_norm_add_norm_sub (poly p.1 z) (poly b z)).trans_lt
    (lt_of_le_of_lt (add_le_add_right ?_ _) he)
  unfold poly
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, ← RCLike.ofReal_sub, norm_mul, norm_pow, RCLike.norm_ofReal,
    ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_right ((dist_le_pi_dist p.1 b i).trans hd) (by positivity)

private lemma fine (a : Coeff n) (ha : a ∈ tube K n m s e) (d : ℝ) (hd : 0 < d) :
    ∃ p : Coeff n × ℝ, certified K m s e p ∧ p.2 ≤ d ∧ p.1 = a := by
  obtain ⟨hm, z, hz, he⟩ := ha
  rw [mem_ball, dist_zero_right] at hm
  let L := ∑ i : Fin (n + 1), ‖z‖ ^ i.val
  have ho : IsOpen {t : ℝ | ‖a‖ + t < m ∧ ‖poly a z‖ + t * L < e} :=
    (isOpen_lt (show Continuous (fun t : ℝ => ‖a‖ + t) by fun_prop)
      (continuous_const (y := m))).inter (isOpen_lt
        (show Continuous (fun t : ℝ => ‖poly a z‖ + t * L) by fun_prop)
        (continuous_const (y := e)))
  obtain ⟨u, hu, h⟩ := Metric.isOpen_iff.mp ho 0 (by simpa using And.intro hm he)
  let t := min d (u / 2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ∈ ball (0 : ℝ) u := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_right _ _).trans_lt (half_lt_self hu)
  exact ⟨(a,t), ⟨ht, (h ht').1, z, hz, (h ht').2⟩, min_le_left _ _, rfl⟩

private lemma vol {p : Coeff n × ℝ} (hp : 0 < p.2) :
    volume (cube p) = ENNReal.ofReal ((2 * p.2) ^ (n + 1)) := by
  rw [cube, Real.volume_pi_closedBall _ hp.le, Fintype.card_fin]

private lemma tube_vol : volume (tube K n m s e) = packing K n m s e := by
  classical
  let T : Set (Coeff n × ℝ) := {p | certified K m s e p}
  have dbl : ∀ p ∈ T, volume (closedBall p.1 (3 * p.2)) ≤
      ((↑((3 : ℝ≥0) ^ (n+1))) : ℝ≥0∞) * volume (cube p) := by
    intro p hp
    have h : 0 < p.2 := hp.1
    rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin, vol h,
      ENNReal.coe_nnreal_eq]
    push_cast
    rw [show 2 * (3 * p.2) = 3 * (2 * p.2) by ring, mul_pow,
      ENNReal.ofReal_mul (by positivity)]
  apply le_antisymm
  · obtain ⟨u, hu, hc, hd, h⟩ := Vitali.exists_disjoint_covering_ae volume
      (tube K n m s e) T (3 ^ (n+1)) Prod.snd Prod.fst cube
      (fun _ _ => Subset.rfl) dbl
      (fun _ hp => (nonempty_ball.mpr hp.1).mono ball_subset_interior_closedBall)
      (fun _ _ => isClosed_closedBall) fine
    refine (measure_mono_ae (ae_le_set.mpr h)).trans ?_
    rw [measure_biUnion hc hd (fun _ _ => measurableSet_closedBall), ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let G := F.image (fun p : u => p.val)
    have hg : (↑G : Set (Coeff n × ℝ)) ⊆ u := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    refine le_iSup_of_le G (le_iSup_of_le ⟨fun _ hp _ hq hne => hd (hg hp) (hg hq) hne, fun _ hp => hu (hg hp)⟩ ?_)
    unfold G
    rw [Finset.sum_image Subtype.val_injective.injOn]
    exact le_of_eq (Finset.sum_congr rfl fun p _ => vol (hu p.property).1)
  · refine iSup_le fun F => iSup_le fun h => ?_
    have hsub : (⋃ p ∈ F, cube p) ⊆ tube K n m s e :=
      iUnion₂_subset fun p hp => sound (h.2 p hp)
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset h.1 (fun _ _ => measurableSet_closedBall)]
    exact le_of_eq (Finset.sum_congr rfl fun p hp => (vol (h.2 p hp).1).symm)

private def stepSize (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

private lemma decreasing : Antitone stepSize := by
  intro i j hij
  unfold stepSize
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private lemma compact_test [ProperSpace K] (a : Coeff n) :
    (∀ k : ℕ, ∃ z : K, ‖z‖ ≤ s ∧ ‖poly a z‖ < stepSize k) ↔
      ∃ z : K, ‖z‖ ≤ s ∧ poly a z = 0 := by
  constructor
  · intro h
    obtain ⟨w, hw, _⟩ := h 0
    have hc : Continuous (fun z : K => ‖poly a z‖) := by unfold poly; fun_prop
    obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : K) s).exists_isMinOn
      ⟨w, by simpa using hw⟩ hc.continuousOn
    refine ⟨z, by simpa using hz, ?_⟩
    by_contra hn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
    obtain ⟨v, hv, hv'⟩ := h k
    exact (not_lt_of_ge (hmin (show v ∈ closedBall (0 : K) s by simpa using hv)))
      (hv'.trans hk)
  · rintro ⟨z, hz, h⟩ k
    exact ⟨z, hz, by rw [h, norm_zero]; unfold stepSize; positivity⟩

private lemma evaluate [ProperSpace K] (hm : 0 < m) :
    law n m (hit K n r) = answer K n m r := by
  let U := fun (j k : ℕ) => tube K n m (r - stepSize j) (stepSize k)
  have down (j : ℕ) : Antitone (U j) := by
    intro i k hik a ha
    obtain ⟨hb, z, hz, he⟩ := ha
    exact ⟨hb, z, hz, he.trans_le (decreasing hik)⟩
  have up : Monotone (fun j => ⋂ k, U j k) := by
    intro i j hij a ha
    refine mem_iInter.mpr fun k => ?_
    obtain ⟨hb, z, hz, he⟩ := mem_iInter.mp ha k
    exact ⟨hb, z, hz.trans (sub_le_sub_left (decreasing hij) r), he⟩
  have ae : ∀ᵐ a : Coeff n ∂volume, a (Fin.last n) ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) (Fin.last n) 0
  have eq : (hit K n r ∩ ball (0 : Coeff n) m : Set (Coeff n)) =ᵐ[volume] ⋃ j, ⋂ k, U j k := by
    filter_upwards [ae] with a ha
    apply propext
    constructor
    · rintro ⟨⟨_, z, hz, hp⟩, hb⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      have hz' : ‖z‖ ≤ r - stepSize j := by unfold stepSize; linarith
      exact mem_iUnion.mpr ⟨j, mem_iInter.mpr fun k =>
        ⟨hb, (compact_test (K := K) a).mpr ⟨z, hz', hp⟩ k⟩⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have h' : ∀ k, a ∈ U j k := mem_iInter.mp hj
      obtain ⟨z, hz, hp⟩ := (compact_test (K := K) (s := r - stepSize j) a).mp
        (fun k => (h' k).2)
      exact ⟨⟨ha, z, hz.trans_lt (sub_lt_self _ (by unfold stepSize; positivity)), hp⟩,
        (h' 0).1⟩
  rw [law, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball,
    Real.volume_pi_ball _ hm, Fintype.card_fin, measure_congr eq, up.measure_iUnion, answer]
  congr 1
  refine iSup_congr fun j => ?_
  have hf : volume (U j 0) ≠ ∞ :=
    ((measure_mono (show U j 0 ⊆ ball (0 : Coeff n) m from fun _ h => h.1)).trans_lt
      measure_ball_lt_top).ne
  rw [(down j).measure_iInter (fun _ => tube_open.measurableSet.nullMeasurableSet) ⟨0,hf⟩]
  exact iInf_congr fun k => tube_vol

end OMA.S_mo_261343_c2

open OMA.S_mo_261343_c2

theorem OMA.solution : type_of% @OMA.S_mo_261343_c2.main := by
  intro n m r hr hrm
  have hm : 0 < m := by linarith
  refine ⟨⟨?_⟩, evaluate hm, evaluate hm⟩
  rw [law, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball,
    univ_inter, Real.volume_pi_ball _ hm]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
