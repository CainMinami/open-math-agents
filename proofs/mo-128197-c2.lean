import OMAStatements.S_mo_128197_c2

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal
noncomputable section
namespace OMA.S_mo_128197_c2

variable {N : ℕ} {r : ℝ} {c : Config N} {i : Fin N}
  {d : ℕ → Point} {n m k : ℕ} {x y : Point}

/- 每一步的转移核可测，未达到指定盘数的样本不贡献质量。 -/
lemma add_cont : Continuous (fun z : Config N × Point => addDisc z.1 z.2) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => simpa only [addDisc, Fin.cons_zero] using
      (continuous_snd : Continuous (fun z : Config N × Point => z.2))
  | succ j =>
      simp only [addDisc, Fin.cons_succ]
      exact (continuous_apply j).comp continuous_fst

lemma add_meas (c : Config N) : Measurable (addDisc c) :=
  (add_cont.comp (continuous_const.prodMk continuous_id)).measurable

lemma avail_meas (r : ℝ) :
    MeasurableSet {z : Config N × Point | z.2 ∈ available r z.1} := by
  change MeasurableSet ((Prod.snd ⁻¹' room r) ∩
    {z : Config N × Point | ∀ j, (2*r)^2 < sqDist z.2 (z.1 j)})
  refine (measurable_snd measurableSet_Icc).inter ?_
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply measurableSet_lt measurable_const
  unfold sqDist
  fun_prop

lemma deposit_apply {B : Set (Config (N+1))} (hB : MeasurableSet B) :
    deposit r c B = (volume (available r c))⁻¹ *
      volume (addDisc c ⁻¹' B ∩ available r c) := by
  rw [deposit, Measure.smul_apply, smul_eq_mul, Measure.map_apply (add_meas c) hB,
    Measure.restrict_apply ((add_meas c) hB)]

lemma deposit_meas (r : ℝ) : Measurable (deposit (N := N) r) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [deposit_apply hB]
  exact (measurable_measure_prodMk_left (ν := volume) (avail_meas (N := N) r)).inv.mul
    (measurable_measure_prodMk_left (ν := volume)
      ((add_cont.measurable hB).inter (avail_meas r)))

lemma deposit_mass (r : ℝ) (c : Config N) :
    deposit r c univ = (volume (available r c))⁻¹ * volume (available r c) := by
  rw [deposit_apply MeasurableSet.univ, preimage_univ, univ_inter]

lemma rsa_mass (r : ℝ) (n : ℕ) : rsa r n univ ≤ 1 := by
  induction n with
  | zero => simp [rsa]
  | succ n ih =>
    rw [rsa, Measure.bind_apply MeasurableSet.univ (deposit_meas r).aemeasurable]
    calc
      _ ≤ ∫⁻ _c, (1 : ℝ≥0∞) ∂rsa r n := by
        apply lintegral_mono
        intro c
        change deposit r c univ ≤ 1
        rw [deposit_mass]
        exact ENNReal.inv_mul_le_one _
      _ ≤ 1 := by simpa using ih

lemma law_prob (h : 0 < rsa r N univ) : IsProbabilityMeasure (law r N) := by
  rw [isProbabilityMeasure_iff, law, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h.ne' ((rsa_mass r N).trans_lt ENNReal.one_lt_top).ne

/- 可用方形的判据在盘心构型上是开条件。 -/
lemma clear_open (r : ℝ) (i : Fin N) :
    IsOpen {z : Config N × Point | clearOfOthers r z.1 i z.2} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change ∀ᶠ w : Config N × Point in 𝓝 z, ∀ j, j ≠ i → (2*r)^2 < sqDist w.2 (w.1 j)
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j = i
  · simp [hj]
  · have h : Continuous (fun w : Config N × Point => sqDist w.2 (w.1 j)) := by
      unfold sqDist
      fun_prop
    exact ((isOpen_lt continuous_const h).eventually_mem (hz j hj)).mono fun _ h' _ => h'

lemma clip_mem {l u : ℝ} (h : l ≤ u) (t : ℝ) : clip l u t ∈ Icc l u :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma clip_fix {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) : clip l u t = t := by
  rw [clip, min_eq_right hu, max_eq_right hl]

lemma clip_min {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) (z : ℝ) :
    (clip l u z - z)^2 ≤ (t-z)^2 := by
  rcases le_total z l with h|h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2
  rcases le_total z u with h'|h'
  · rw [clip_fix h h', sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [clip, min_eq_left h', max_eq_right (hl.trans hu), sub_sq_comm u, sub_sq_comm t]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h') (by linarith) 2

lemma box_mem {p : Point} {s : ℝ} :
    x ∈ closedBall p s ↔
      x.1 ∈ Icc (p.1-s) (p.1+s) ∧ x.2 ∈ Icc (p.2-s) (p.2+s) := by
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
    abs_le, abs_le, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,e,f⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨a,b⟩,e,f⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma safe_iff : safe d r c i k ↔
    ∀ x ∈ closedBall (d k.unpair.1) (sideRadius k), clearOfOthers r c i x := by
  constructor
  · intro hs z hz j hj
    obtain ⟨h₁,h₂⟩ := box_mem.mp hz
    exact lt_of_lt_of_le (hs j hj) (add_le_add (clip_min h₁.1 h₁.2 (c j).1)
      (clip_min h₂.1 h₂.2 (c j).2))
  · intro h j hj
    apply h _ _ j hj
    have ht : 0 < sideRadius k := by unfold sideRadius; positivity
    exact box_mem.mpr ⟨clip_mem (by linarith) _,clip_mem (by linarith) _⟩

lemma sample_near (hd : DenseRange d) (hx : x ∈ room r) {P : Point → Prop}
    (hP : ∀ᶠ z in 𝓝 x, P z) : ∃ a, sample d r a ∈ room r ∧ P (sample d r a) := by
  let g := fun z : Point => (clip r (1-r) z.1, clip r (1-r) z.2)
  have hg : Continuous g := by unfold g clip; fun_prop
  have hfix : g x = x := by
    simp only [g, clip_fix hx.1.1 hx.2.1, clip_fix hx.1.2 hx.2.2]
  have hv : ∀ᶠ z in 𝓝 x, P (g z) := hg.continuousAt.eventually (by rw [hfix]; exact hP)
  obtain ⟨a,ha⟩ := hd.mem_nhds (show {z | P (g z)} ∈ 𝓝 x from hv)
  have hb : r ≤ 1-r := hx.1.1.trans hx.2.1
  have h₁ := clip_mem hb (d a).1
  have h₂ := clip_mem hb (d a).2
  exact ⟨a, ⟨⟨h₁.1,h₂.1⟩,⟨h₁.2,h₂.2⟩⟩,ha⟩

lemma safe_event (h : safe d r c i k) : ∀ᶠ b in 𝓝 c, safe d r b i k := by
  simp only [safe_iff] at h ⊢
  exact (isCompact_closedBall (d k.unpair.1) (sideRadius k)).eventually_forall_of_forall_eventually
    (P := fun b q => clearOfOthers r b i q) fun q hq =>
      (clear_open r i).eventually_mem (show (c,q) ∈ _ from h q hq)

lemma patch_cover (hd : DenseRange d) (h : clearOfOthers r c i x) :
    ∃ k, safe d r c i k ∧ x ∈ patch d k := by
  have ho : IsOpen {y | clearOfOthers r c i y} :=
    (clear_open r i).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho x h
  obtain ⟨b,hb⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨a,ha⟩ := hd.exists_dist_lt x (show 0 < 1 / ((b : ℝ)+1) by positivity)
  refine ⟨Nat.pair a b, ?_, ?_⟩
  · apply safe_iff.mpr
    intro y hy
    simp only [sideRadius, Nat.unpair_pair, mem_closedBall] at hy
    apply hsub
    rw [mem_ball, dist_comm]
    linarith [dist_triangle x (d a) y, dist_comm y (d a)]
  · simpa only [patch, sideRadius, Nat.unpair_pair, mem_ball] using ha

lemma Reaches.enlarge (h : Reaches d n r c i y) (hn : n ≤ m) : Reaches d m r c i y := by
  induction h with
  | start hk hs hp hq => exact .start (hk.trans_le hn) hs hp hq
  | step ha _ hx hk hs hp hq ih => exact .step (ha.trans_le hn) ih hx (hk.trans_le hn) hs hp hq

lemma Reaches.vary_config (h : Reaches d n r c i y) :
    ∀ᶠ b in 𝓝 c, Reaches d n r b i y := by
  induction h with
  | @start k y hk hs hp hq =>
    have ht : ∀ᶠ b : Config N in 𝓝 c, b i ∈ patch d k :=
      (continuous_apply i).continuousAt.eventually (isOpen_ball.eventually_mem hp)
    filter_upwards [safe_event hs, ht] with b hb hb'
    exact .start hk hb hb' hq
  | step ha _ hx hk hs hp hq ih =>
    filter_upwards [safe_event hs, ih] with b hb hb'
    exact .step ha hb' hx hk hb hp hq

lemma Reaches.vary_endpoint (h : Reaches d n r c i y) :
    ∀ᶠ z in 𝓝 y, Reaches d n r c i z := by
  cases h with
  | start hk hs hp hq =>
    exact (isOpen_ball.eventually_mem hq).mono fun _ hz => .start hk hs hp hz
  | step ha h hx hk hs hp hq =>
    exact (isOpen_ball.eventually_mem hq).mono fun _ hz => .step ha h hx hk hs hp hz

lemma patch_join (hs : safe d r c i k) (hx : x ∈ room r) (hp : x ∈ patch d k)
    (hy : y ∈ room r) (hq : y ∈ patch d k) : JoinedIn (free r c i) x y := by
  have hc : Convex ℝ (room r ∩ patch d k) :=
    (convex_Icc _ _).inter (convex_ball _ _)
  have hpath := (hc.isPathConnected ⟨x,hx,hp⟩).joinedIn x ⟨hx,hp⟩ y ⟨hy,hq⟩
  exact hpath.mono fun z hz => ⟨hz.1, safe_iff.mp hs z (ball_subset_closedBall hz.2)⟩

lemma Reaches.join (h : Reaches d n r c i y) (hp : c i ∈ room r) (hy : y ∈ room r) :
    JoinedIn (free r c i) (c i) y := by
  induction h with
  | start _ hs ha hb => exact patch_join hs hp ha hy hb
  | step _ _ hx _ hs ha hb ih => exact (ih hx).trans (patch_join hs hx ha hy hb)

/- 以全部可用方形覆盖路径分支。若有终点未被任何有限图到达，
可达开集及所有与它在墙内不相交的可用方形将分离该分支。 -/
lemma exhaust (hd : DenseRange d) (h : JoinedIn (free r c i) (c i) y) :
    ∃ n, Reaches d n r c i y := by
  let U : Set Point := {z | ∃ n, Reaches d n r c i z}
  let V : Set Point := {z | ∃ k, safe d r c i k ∧ z ∈ patch d k ∧
    ∀ w ∈ room r, w ∈ patch d k → w ∉ U}
  let S := pathComponentIn (free r c i) (c i)
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨n,hn⟩
    exact hn.vary_endpoint.mono fun _ hw => ⟨n,hw⟩
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨k,hk,hz,ha⟩
    exact (isOpen_ball.eventually_mem hz).mono fun _ hw => ⟨k,hk,hw,ha⟩
  have cover : S ⊆ U ∪ V := by
    intro z hz
    have hz' : z ∈ free r c i := pathComponentIn_subset hz
    obtain ⟨k,hk,hp⟩ := patch_cover hd hz'.2
    by_cases hzu : z ∈ U
    · exact Or.inl hzu
    refine Or.inr ⟨k,hk,hp,?_⟩
    rintro w hw hw' ⟨n,hn⟩
    have ht : ∀ᶠ z in 𝓝 w, Reaches d n r c i z ∧ z ∈ patch d k :=
      hn.vary_endpoint.and (isOpen_ball.eventually_mem hw')
    obtain ⟨a,ha,hu,hv⟩ := sample_near hd hw ht
    exact hzu ⟨n+k+a+1, .step (by omega) (hu.enlarge (by omega)) ha (by omega) hk hv hp⟩
  obtain ⟨a,ha,hp⟩ := patch_cover hd h.source_mem.2
  have h0 : (S ∩ U).Nonempty :=
    ⟨c i, mem_pathComponentIn_self h.source_mem, a+1, .start (by omega) ha hp hp⟩
  by_contra hy
  have hv : y ∈ V := (cover (show y ∈ S from h)).resolve_left hy
  have hc : IsPreconnected S := (isPathConnected_pathComponentIn h.source_mem).isConnected.2
  obtain ⟨z,hz,hu,k,_,hp',hn⟩ := hc U V hU hV cover h0 ⟨y,h,hv⟩
  exact hn z (show z ∈ free r c i from pathComponentIn_subset hz).1 hp' hu

lemma graph_mono (d : ℕ → Point) (r : ℝ) (i : Fin N) :
    Monotone (fun n => graphTravel d n r i) := by
  intro n m hnm c
  change graphTravel d n r i c ≤ graphTravel d m r i c
  unfold graphTravel
  by_cases h : c i ∈ room r
  · rw [indicator_of_mem (show c ∈ {b : Config N | b i ∈ room r} from h),
        indicator_of_mem (show c ∈ {b : Config N | b i ∈ room r} from h)]
    refine iSup_le fun a => iSup_le fun hq => ?_
    refine le_iSup_of_le (⟨a.val,a.isLt.trans_le hnm⟩ : Fin m) ?_
    exact le_iSup_of_le (show sample d r a ∈ room r ∧ Reaches d m r c i (sample d r a) from
      ⟨hq.1,hq.2.enlarge hnm⟩) le_rfl
  · simp [h]

lemma graph_exact (hd : DenseRange d) (r : ℝ) (i : Fin N) (c : Config N) :
    travel r i c = ⨆ n, graphTravel d n r i c := by
  apply le_antisymm
  · refine iSup_le fun q => iSup_le fun hq => ?_
    have hj : JoinedIn (free r c i) (c i) q := hq
    obtain ⟨n,hn⟩ := exhaust hd hj
    apply le_of_forall_lt
    intro t ht
    have hcont : Continuous (fun z => displacement (c i) z) := by
      unfold displacement sqDist
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    have hv : ∀ᶠ z in 𝓝 q, Reaches d n r c i z ∧ t < displacement (c i) z :=
      hn.vary_endpoint.and ((isOpen_lt continuous_const hcont).eventually_mem ht)
    obtain ⟨a,ha,hw,hlt⟩ := sample_near hd hj.target_mem.1 hv
    refine lt_of_lt_of_le hlt (le_iSup_of_le (n+a+1) ?_)
    rw [graphTravel, indicator_of_mem (show c ∈ {b : Config N | b i ∈ room r} from hj.source_mem.1)]
    refine le_iSup_of_le (⟨a,by omega⟩ : Fin (n+a+1)) ?_
    exact le_iSup_of_le (show sample d r a ∈ room r ∧ Reaches d (n+a+1) r c i (sample d r a)
      from ⟨ha, hw.enlarge (by omega)⟩) le_rfl
  · refine iSup_le fun n => ?_
    unfold graphTravel
    by_cases h : c i ∈ room r
    · rw [indicator_of_mem (show c ∈ {b : Config N | b i ∈ room r} from h)]
      refine iSup_le fun a => iSup_le fun hq => ?_
      exact le_iSup_of_le (sample d r a) (le_iSup_of_le
        (show sample d r a ∈ pathComponentIn (free r c i) (c i) from hq.2.join h hq.1) le_rfl)
    · simp [h]

lemma graph_meas (d : ℕ → Point) (n : ℕ) (r : ℝ) (i : Fin N) :
    Measurable (graphTravel d n r i) := by
  refine Measurable.indicator ?_ ((continuous_apply i).measurable measurableSet_Icc)
  apply measurable_of_Ioi
  intro a
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  intro c hc
  simp only [mem_preimage, mem_Ioi, lt_iSup_iff] at hc
  obtain ⟨a',⟨hq,hr⟩,hlt⟩ := hc
  let q := sample d r a'
  have hcont : Continuous (fun b : Config N => displacement (b i) q) := by
    unfold displacement sqDist
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have hdist : ∀ᶠ b : Config N in 𝓝 c, a < displacement (b i) q :=
    (isOpen_lt continuous_const hcont).eventually_mem hlt
  filter_upwards [hr.vary_config, hdist] with b hb hd
  simp only [mem_preimage, mem_Ioi, lt_iSup_iff]
  exact ⟨a',⟨hq,hb⟩,hd⟩

lemma travel_meas (r : ℝ) (i : Fin N) : Measurable (travel r i) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq Point
  have he : travel r i = fun c => ⨆ n, graphTravel d n r i c :=
    funext (graph_exact hd r i)
  rw [he]
  exact Measurable.iSup fun n => graph_meas d n r i

lemma travel_bound (r : ℝ) (i : Fin N) (c : Config N) :
    travel r i c ≤ ENNReal.ofReal (Real.sqrt 2 * (1-2*r)) := by
  refine iSup_le fun q => iSup_le fun hq => ?_
  have hj : JoinedIn (free r c i) (c i) q := hq
  have hp := hj.source_mem.1
  have ht := hj.target_mem.1
  have hb : ∀ a b : ℝ, r ≤ a → a ≤ 1-r → r ≤ b → b ≤ 1-r → (a-b)^2 ≤ (1-2*r)^2 := by
    intro a b ha ha' hb hb'
    apply sq_le_sq' <;> linarith
  have h1 := hb _ _ hp.1.1 hp.2.1 ht.1.1 ht.2.1
  have h2 := hb _ _ hp.1.2 hp.2.2 ht.1.2 ht.2.2
  apply ENNReal.ofReal_le_ofReal
  rw [Real.sqrt_le_iff, sqDist, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) (by linarith [hp.1.1,hp.2.1]), by linarith⟩

/- 可用方形中总有别的合法圆心，哪怕起点在墙角。 -/
lemma travel_pos (hr : r < 1-r) (hc : c i ∈ free r c i) :
    0 < travel r i c := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq Point
  obtain ⟨k,hk,hp⟩ := patch_cover hd hc.2
  have hconv : Convex ℝ (room r) := convex_Icc _ _
  have hconn := (hconv.isPathConnected ⟨c i,hc.1⟩).isConnected.2
  have hother : (room r ∩ {c i}ᶜ).Nonempty := by
    have hle : (r,r) ≤ (1-r,1-r) := ⟨hr.le,hr.le⟩
    by_cases h : (r,r) = c i
    · refine ⟨(1-r,1-r), right_mem_Icc.mpr hle, ?_⟩
      rw [← h]
      exact fun he => hr.ne (congrArg Prod.fst (Eq.symm he))
    · exact ⟨(r,r), left_mem_Icc.mpr hle, h⟩
  have hcover : room r ⊆ patch d k ∪ {c i}ᶜ := by
    intro z _
    by_cases h : z = c i
    · exact Or.inl (h.symm ▸ hp)
    · exact Or.inr h
  obtain ⟨z,hz,ha,hne⟩ := hconn (patch d k) {c i}ᶜ isOpen_ball
    isClosed_singleton.isOpen_compl hcover ⟨c i,hc.1,hp⟩ hother
  have hj : z ∈ pathComponentIn (free r c i) (c i) := patch_join hk hc.1 hp hz ha
  have hs : 0 < sqDist (c i) z := by
    by_contra! h
    have h1 : z.1 = (c i).1 := by
      unfold sqDist at h
      nlinarith [sq_nonneg ((c i).2-z.2)]
    have h2 : z.2 = (c i).2 := by
      unfold sqDist at h
      nlinarith [sq_nonneg ((c i).1-z.1)]
    exact hne (Prod.ext h1 h2)
  exact lt_of_lt_of_le (show 0 < displacement (c i) z from
    ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hs)) (le_iSup_of_le z (le_iSup_of_le hj le_rfl))

lemma mean_pos (hr : 0 < r) (hn : 0 < N) (hq : coverage r N ≤ 543/1000)
    (hp : IsProbabilityMeasure (law r N)) (hl : ∀ᵐ c ∂law r N, ∀ i, c i ∈ free r c i) :
    0 < mean (N := N) r (travel r) := by
  have hdiam : r < 1-r := by
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    have h₁ : 3 ≤ (N:ℝ) * Real.pi :=
      Real.pi_gt_three.le.trans (le_mul_of_one_le_left Real.pi_pos.le hn')
    have h₂ : 3 * r^2 ≤ 543/1000 := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg r)).trans hq
    nlinarith
  let j : Fin N := ⟨0,hn⟩
  have hpos : 0 < ∫⁻ c, travel r j c ∂law r N := by
    apply pos_iff_ne_zero.mpr
    intro he
    have he' := (lintegral_eq_zero_iff (travel_meas r j)).mp he
    obtain ⟨c,hc,hz⟩ := (hl.and he').exists
    exact (travel_pos hdiam (hc j)).ne' hz
  refine ENNReal.div_pos (ne_of_gt (hpos.trans_le ?_)) (by finiteness)
  exact Finset.single_le_sum (f := fun i => ∫⁻ c, travel r i c ∂law r N)
    (fun _ _ => bot_le) (Finset.mem_univ j)

lemma mean_bound (r : ℝ) (hn : 0 < N) (hp : IsProbabilityMeasure (law r N)) :
    mean (N := N) r (travel r) ≤ ENNReal.ofReal (Real.sqrt 2 * (1-2*r)) := by
  let D := ENNReal.ofReal (Real.sqrt 2 * (1-2*r))
  unfold mean
  apply (ENNReal.div_le_iff (by positivity) (by finiteness)).mpr
  calc
    _ ≤ ∑ _i : Fin N, ∫⁻ _c, D ∂law r N :=
      Finset.sum_le_sum fun i _ => lintegral_mono (travel_bound r i)
    _ = D * (N : ℝ≥0∞) := by simp [mul_comm]

lemma mean_mono (r : ℝ) (N : ℕ) (d : ℕ → Point) :
    Monotone (fun n => mean (N := N) r (graphTravel d n r)) := by
  intro n m hnm
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ =>
    lintegral_mono (graph_mono d r i hnm)) _

lemma mean_exact (r : ℝ) (N : ℕ) (hd : DenseRange d) :
    mean (N := N) r (travel r) = ⨆ n, mean (N := N) r (graphTravel d n r) := by
  let f (i : Fin N) (n : ℕ) := ∫⁻ c, graphTravel d n r i c ∂law r N
  have hm (i : Fin N) : Monotone (f i) :=
    fun _ _ h => lintegral_mono (graph_mono d r i h)
  have he (i : Fin N) : (∫⁻ c, travel r i c ∂law r N) = iSup (f i) := by
    simp_rw [graph_exact hd r i]
    exact lintegral_iSup (fun n => graph_meas d n r i) (graph_mono d r i)
  unfold mean
  simp_rw [he]
  rw [ENNReal.finsetSum_iSup_of_monotone hm, ENNReal.iSup_div]

/- 半径为 1/4 时，一盘必能放下。放置两盘的成功概率也严格为正。 -/
lemma square_area (a b : ℝ) (h : a ≤ b) :
    volume (Icc (a,a) (b,b)) = ENNReal.ofReal ((b-a)*(b-a)) := by
  rw [← Icc_prod_Icc, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ENNReal.ofReal_mul (sub_nonneg.mpr h)]

lemma room_area : volume (room (1/4)) = ENNReal.ofReal (1/4) := by
  rw [room, square_area _ _ (by norm_num)]
  norm_num

lemma first_mass : rsa (1/4) 1 univ = 1 := by
  rw [rsa, rsa, Measure.dirac_bind (deposit_meas _), deposit_mass]
  have he (c : Config 0) : available (1/4) c = room (1/4) := by
    ext x
    simp [available]
  rw [he, room_area, ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top]
  exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

lemma first_event (A : Set Point) (hA : MeasurableSet A) (hs : A ⊆ room (1/4)) :
    rsa (1/4) 1 {c | c 0 ∈ A} = (ENNReal.ofReal (1/4))⁻¹ * volume A := by
  rw [rsa, rsa, Measure.dirac_bind (deposit_meas _)]
  have hB : MeasurableSet {c : Config 1 | c 0 ∈ A} := (continuous_apply 0).measurable hA
  rw [deposit_apply hB]
  have he (c : Config 0) : available (1/4) c = room (1/4) := by
    ext x
    simp [available]
  have hf (c : Config 0) : addDisc c ⁻¹' {b : Config 1 | b 0 ∈ A} = A := by
    ext x
    simp [addDisc]
  rw [he, hf, inter_eq_self_of_subset_left hs, room_area]

lemma mid_sub : middle ⊆ room (1/4) := by
  apply Icc_subset_Icc
  · constructor <;> norm_num
  · constructor <;> norm_num

lemma direct_value : direct (1/4) middle = ENNReal.ofReal (1/9) := by
  rw [direct, law, Measure.smul_apply, smul_eq_mul, first_mass, inv_one, one_mul,
    first_event middle measurableSet_Icc mid_sub, middle, square_area _ _ (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1/4),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma corner_avail (c : Config 1) (hc : c 0 ∈ Icc ((1:ℝ)/4, (1:ℝ)/4) (3/10,3/10)) :
    Icc ((7:ℝ)/10,(7:ℝ)/10) (3/4,3/4) ⊆ available (1/4) c := by
  intro p hp
  have ht : Icc ((7:ℝ)/10,(7:ℝ)/10) (3/4,3/4) ⊆ room (1/4) := by
    apply Icc_subset_Icc
    · constructor <;> norm_num
    · constructor <;> norm_num
  refine ⟨ht hp, ?_⟩
  intro j
  rw [Subsingleton.elim j 0, sqDist]
  have h1 : 2/5 ≤ p.1 - (c 0).1 := by linarith [hp.1.1, hc.2.1]
  have h2 : 2/5 ≤ p.2 - (c 0).2 := by linarith [hp.1.2, hc.2.2]
  nlinarith [sq_le_sq' (by linarith : -(p.1 - (c 0).1) ≤ 2/5) h1,
    sq_le_sq' (by linarith : -(p.2 - (c 0).2) ≤ 2/5) h2]

lemma second_pos : 0 < rsa (1/4) 2 univ := by
  rw [rsa, Measure.bind_apply MeasurableSet.univ (deposit_meas _).aemeasurable]
  have hm : Measurable (fun c : Config 1 => deposit (1/4) c univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (deposit_meas _)
  rw [lintegral_pos_iff_support hm]
  let L : Set Point := Icc (1/4,1/4) (3/10,3/10)
  have hl : L ⊆ room (1/4) := by
    apply Icc_subset_Icc
    · constructor <;> norm_num
    · constructor <;> norm_num
  have hpos : 0 < rsa (1/4) 1 {c | c 0 ∈ L} := by
    rw [first_event L measurableSet_Icc hl]
    refine ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne' ?_
    unfold L
    rw [square_area _ _ (by norm_num)]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  refine hpos.trans_le (measure_mono ?_)
  intro c hc
  change deposit (1/4) c univ ≠ 0
  have hp : 0 < volume (available (1/4) c) := by
    apply lt_of_lt_of_le _ (measure_mono (corner_avail c hc))
    rw [square_area _ _ (by norm_num)]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hf : volume (available (1/4) c) < ∞ := by
    have hs : available (1/4) c ⊆ room (1/4) := fun _ h => h.1
    exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top
  rw [deposit_mass, ENNReal.inv_mul_cancel hp.ne' hf.ne]
  exact one_ne_zero

lemma legal_meas (r : ℝ) (N : ℕ) :
    MeasurableSet {c : Config N | ∀ i, c i ∈ free r c i} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact ((continuous_apply i).measurable measurableSet_Icc).inter
    (((clear_open r i).preimage (continuous_id.prodMk (continuous_apply i))).measurableSet)

lemma legal_add (hc : ∀ i, c i ∈ free r c i) (hx : x ∈ available r c) :
    ∀ j, addDisc c x j ∈ free r (addDisc c x) j := by
  intro j
  cases j using Fin.cases with
  | zero =>
    refine ⟨hx.1, ?_⟩
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => simpa only [addDisc, Fin.cons_zero, Fin.cons_succ] using hx.2 j
  | succ i =>
    refine ⟨?_, ?_⟩
    · simpa only [addDisc, Fin.cons_succ] using (hc i).1
    intro j hj
    cases j using Fin.cases with
    | zero =>
      simp only [addDisc, Fin.cons_succ, Fin.cons_zero]
      have h : sqDist (c i) x = sqDist x (c i) := by unfold sqDist; ring
      rw [h]
      exact hx.2 i
    | succ j =>
      simp only [addDisc, Fin.cons_succ]
      exact (hc i).2 j fun h => hj (congrArg Fin.succ h)

lemma rsa_legal (r : ℝ) (N : ℕ) : ∀ᵐ c ∂rsa r N, ∀ i, c i ∈ free r c i := by
  induction N with
  | zero => exact Eventually.of_forall fun _ i => Fin.elim0 i
  | succ n ih =>
    let B := {c : Config (n+1) | ∀ i, c i ∈ free r c i}ᶜ
    have hB : MeasurableSet B := (legal_meas r (n+1)).compl
    rw [ae_iff]
    change rsa r (n+1) B = 0
    rw [rsa, Measure.bind_apply hB (deposit_meas _).aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ih] with c hc
    change deposit r c B = 0
    have he : addDisc c ⁻¹' B ∩ available r c = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h.1 (legal_add hc h.2)
    rw [deposit_apply hB, he, measure_empty, mul_zero]

lemma near_mid (hx : x ∈ middle) (hy : y ∈ room (1/4)) :
    sqDist x y ≤ (2 * ((1:ℝ)/4))^2 := by
  have h : ∀ a b : ℝ, 5/12 ≤ a → a ≤ 7/12 → 1/4 ≤ b → b ≤ 1-1/4 →
      (a-b)^2 ≤ (1/3 : ℝ)^2 := by
    intro a b ha ha' hb hb'
    apply sq_le_sq' <;> linarith
  unfold sqDist
  linarith [h _ _ hx.1.1 hx.2.1 hy.1.1 hy.2.1, h _ _ hx.1.2 hx.2.2 hy.1.2 hy.2.2]

lemma no_middle (i : Fin 2) : law (1/4) 2 {c | c i ∈ middle} = 0 := by
  rw [law, Measure.smul_apply, smul_eq_mul]
  suffices h : rsa (1/4) 2 {c | c i ∈ middle} = 0 by rw [h, mul_zero]
  apply measure_mono_null (t := {c : Config 2 | ¬ ∀ j, c j ∈ free (1/4) c j}) _
    (ae_iff.mp (rsa_legal (1/4) 2))
  intro c hi hc
  obtain ⟨j,hj⟩ := exists_ne i
  exact (not_lt.mpr (near_mid hi (hc j).1)) ((hc i).2 j hj)

end OMA.S_mo_128197_c2

open OMA.S_mo_128197_c2

theorem OMA.solution : type_of% @OMA.S_mo_128197_c2.main := by
  constructor
  · intro r N hr hn hq h
    have hp := law_prob h
    have hl : ∀ᵐ c ∂law r N, ∀ i, c i ∈ free r c i := Measure.ae_smul_measure (rsa_legal r N) _
    exact ⟨hp, hl, travel_meas r, mean_pos hr hn hq hp hl, mean_bound r hn hp,
      fun d hd => ⟨mean_mono r N d, mean_exact r N hd⟩⟩
  · refine ⟨?_, ?_, ?_, second_pos, direct_value, ?_⟩
    · norm_num [coverage]
      linarith [Real.pi_pos]
    · norm_num [coverage]
      linarith [Real.pi_lt_four]
    · rw [first_mass]
      exact zero_lt_one
    · rw [pruned, no_middle, no_middle, add_zero, ENNReal.zero_div]
