import OMAStatements.S_mo_351359_c2

open Set MeasureTheory Filter Topology
open OMA.S_mo_351359_c2
namespace Election
noncomputable section
variable {m n : ℕ}

private lemma tol_pos (p : ℕ) : 0 < tol p := by unfold tol; positivity

private lemma tol_lim : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma width_pos (q : ℕ) : 0 < width q := mul_pos (by norm_num) (tol_pos q)

private lemma width_lim : Tendsto width atTop (𝓝 0) := by
  change Tendsto (fun q => 2 * tol q) atTop (𝓝 0)
  simpa only [mul_zero] using tol_lim.const_mul 2

private lemma width_mul (q : ℕ) : ((q : ℝ) + 1) * width q = 2 := by
  unfold width tol
  field_simp

private lemma site_mem (q : ℕ) (w : Fin m → Fin (q + 2)) : site q w ∈ compass m := by
  constructor
  · intro i
    change -1 ≤ ((w i).val : ℝ) * width q - 1
    have := width_pos q
    have : 0 ≤ ((w i).val : ℝ) * width q := by positivity
    linarith
  · intro i
    have h : (w i).val ≤ q + 1 := Nat.le_of_lt_succ (w i).isLt
    have h' : ((w i).val : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast h
    change ((w i).val : ℝ) * width q - 1 ≤ 1
    linarith [mul_le_mul_of_nonneg_right h' (width_pos q).le, width_mul q]

private def idx (q : ℕ) (x : ℝ) := ⌊(x + 1) / width q⌋₊

private def snap (q : ℕ) (x : Point m) : Point m := fun i => node q (idx q (x i))

private lemma snap_grid (q : ℕ) {x : Point m} (hx : x ∈ compass m) :
    ∃ w : Fin m → Fin (q + 2), snap q x = site q w := by
  have h (i : Fin m) : idx q (x i) ≤ q + 1 := by
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ (width_pos q), Nat.cast_add, Nat.cast_one, width_mul]
    have hi : x i ≤ 1 := hx.2 i
    linarith
  exact ⟨fun i => ⟨_, Nat.lt_succ_of_le (h i)⟩, rfl⟩

private lemma idx_bounds (q : ℕ) {x : ℝ} (hx : -1 ≤ x) :
    node q (idx q x) ≤ x ∧ x < node q (idx q x) + width q := by
  have hp := width_pos q
  have h0 : 0 ≤ (x + 1) / width q := div_nonneg (by linarith) hp.le
  have hl := (le_div_iff₀ hp).mp (Nat.floor_le h0)
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((x + 1) / width q))
  unfold node idx
  constructor <;> linarith

private lemma snap_lim {x : Point m} (hx : x ∈ compass m) :
    Tendsto (fun q => snap q x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) width_lim
  apply (dist_pi_le_iff (width_pos q).le).mpr
  intro i
  obtain ⟨hl, hu⟩ := idx_bounds q (show -1 ≤ x i from hx.1 i)
  rw [Real.dist_eq, abs_le]
  unfold snap
  constructor <;> linarith [width_pos q]

/- 小方格在立方体内互不相交。上端面为零测集。 -/
private def cell (q : ℕ) (u : Fin m → Fin (q + 1)) : Set (Point m) :=
  univ.pi fun i => Ico (site q u i) (site q u i + width q)

private lemma cell_meas (q : ℕ) (u : Fin m → Fin (q + 1)) :
    MeasurableSet (cell q u) :=
  MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico

private lemma cell_sub (q : ℕ) (u : Fin m → Fin (q + 1)) :
    cell q u ⊆ compass m := by
  intro x hx
  have h (i : Fin m) := hx i (mem_univ i)
  constructor
  · intro i
    apply le_trans _ (h i).1
    change -1 ≤ ((u i).val : ℝ) * width q - 1
    have := width_pos q
    have : 0 ≤ ((u i).val : ℝ) * width q := by positivity
    linarith
  · intro i
    apply le_trans (h i).2.le
    change ((u i).val : ℝ) * width q - 1 + width q ≤ 1
    have hi : (u i).val ≤ q := Nat.le_of_lt_succ (u i).isLt
    have hi' : ((u i).val : ℝ) ≤ q := by exact_mod_cast hi
    linarith [mul_le_mul_of_nonneg_right hi' (width_pos q).le, width_mul q]

private lemma cell_vol (q : ℕ) (u : Fin m → Fin (q + 1)) :
    (volume.restrict (compass m)).real (cell q u) = width q ^ m := by
  rw [measureReal_restrict_apply (cell_meas q u), inter_eq_left.mpr (cell_sub q u)]
  have h : site q u ≤ fun i => site q u i + width q :=
    fun _ => le_add_of_nonneg_right (width_pos q).le
  simpa [measureReal_def, cell] using Real.volume_pi_Ico_toReal h

private def stepVote (q : ℕ) (a : Profile m n) (k : Fin n) (x : Point m) : ℝ :=
  ∑ u : Fin m → Fin (q + 1), (cell q u).indicator (fun _ => lottery (pref a (site q u)) k) x

private lemma cell_int (q : ℕ) (u : Fin m → Fin (q + 1)) (z : ℝ) :
    Integrable ((cell q u).indicator (fun _ => z)) (volume.restrict (compass m)) :=
  (show Integrable (fun _ => z) (volume.restrict (compass m)) from
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)).indicator (cell_meas q u)

private lemma step_int (q : ℕ) (a : Profile m n) (k : Fin n) :
    (∫ x in compass m, stepVote q a k x) / 2 ^ m = tally q a k := by
  unfold stepVote tally
  rw [integral_finsetSum _ (fun u _ => cell_int q u _)]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_indicator_const _ (cell_meas q u), cell_vol, smul_eq_mul]

private lemma ae_interior (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (compass m), ∀ i, x i ∈ Ico (-1 : ℝ) 1 := by
  have h : (univ.pi fun _ : Fin m => Ico (-1 : ℝ) 1) =ᵐ[volume] compass m :=
    Measure.univ_pi_Ico_ae_eq_Icc
  rw [← Measure.restrict_congr_set h]
  filter_upwards [ae_restrict_mem
    (show MeasurableSet (univ.pi fun _ : Fin m => Ico (-1 : ℝ) 1) from
      MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ico)] with x hx
  exact fun i => hx i (mem_univ _)

private lemma step_eq (q : ℕ) (a : Profile m n) (k : Fin n) {x : Point m}
    (hx : ∀ i, x i ∈ Ico (-1 : ℝ) 1) :
    stepVote q a k x = lottery (pref a (snap q x)) k := by
  have hi (i : Fin m) : idx q (x i) < q + 1 := by
    apply (Nat.floor_lt' (Nat.succ_ne_zero q)).mpr
    rw [div_lt_iff₀ (width_pos q), Nat.cast_succ, width_mul]
    linarith [(hx i).2]
  let u : Fin m → Fin (q + 1) := fun i => ⟨_, hi i⟩
  have hu : x ∈ cell q u := fun i _ => idx_bounds q (hx i).1
  unfold stepVote
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [indicator_of_mem hu]
    rfl
  · intro v _ hv
    apply indicator_of_notMem
    intro h
    apply hv
    funext i
    apply Fin.ext
    change (v i).val = idx q (x i)
    symm
    apply (Nat.floor_eq_iff (div_nonneg (by linarith [(hx i).1]) (width_pos q).le)).mpr
    have h' : node q (v i).val ≤ x i ∧ x i < node q (v i).val + width q :=
      h i (mem_univ i)
    unfold node at h'
    rw [le_div_iff₀ (width_pos q), div_lt_iff₀ (width_pos q)]
    constructor <;> linarith

private lemma lottery_bound (s : Finset (Fin n)) (i : Fin n) : ‖lottery s i‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  unfold lottery
  split
  · rename_i h
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast (Finset.card_pos.mpr ⟨i, h⟩)
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num) hc |>.trans (by norm_num)
  · simp

/- 不同位置的等距面是严格仿射子空间。重合位置不在这里剔除。 -/
private lemma sq_pos {a b : Point m} (hab : a ≠ b) : 0 < sqDist a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

private lemma bisector_null {a b : Point m} (hab : a ≠ b) :
    ∀ᵐ x ∂volume, sqDist x a ≠ sqDist x b := by
  let A : AffineSubspace ℝ (Point m) := {
    carrier := {x | sqDist x a = sqDist x b}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      change sqDist x a = sqDist x b at hx
      change sqDist y a = sqDist y b at hy
      change sqDist z a = sqDist z b at hz
      change sqDist (c • (x - y) + z) a = sqDist (c • (x - y) + z) b
      have e :
          sqDist (c • (x - y) + z) a - sqDist (c • (x - y) + z) b =
          c * ((sqDist x a - sqDist x b) - (sqDist y a - sqDist y b)) +
            (sqDist z a - sqDist z b) := by
        simp only [sqDist, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hx, hy, hz] at e
      linarith }
  have hp := sq_pos hab
  have hA : A ≠ ⊤ := by
    intro ht
    have ha : a ∈ A := ht.symm ▸ AffineSubspace.mem_top ℝ (Point m) a
    change sqDist a a = sqDist a b at ha
    have h0 : sqDist a a = 0 := by simp [sqDist]
    exact hp.ne (h0.symm.trans ha)
  rw [ae_iff]
  simp only [not_not, ne_eq]
  exact Measure.addHaar_affineSubspace volume A hA

private lemma regular (a : Profile m n) :
    ∀ᵐ x ∂volume.restrict (compass m), ∀ i j,
      a i = a j ∨ sqDist x (a i) ≠ sqDist x (a j) := by
  apply ae_restrict_of_ae
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : a i = a j
  · exact Eventually.of_forall fun _ => Or.inl h
  · exact (bisector_null h).mono fun _ h' => Or.inr h'

private lemma sq_lim {x y : ℕ → Point m} {a b : Point m}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun l => sqDist (x l) (y l)) atTop (𝓝 (sqDist a b)) := by
  unfold sqDist
  exact tendsto_finsetSum Finset.univ fun i _ =>
    ((hx.apply_nhds i).sub (hy.apply_nhds i)).pow 2

/-- 重合的位置在逼近序列中最终也重合，故所有距离比较几乎处处稳定。 -/
private lemma pref_stable {a : Profile m n} {c : ℕ → Profile m n}
    {x : Point m} {y : ℕ → Point m} (hc : Tendsto c atTop (𝓝 a))
    (he : ∀ i j, a i = a j → ∀ᶠ l in atTop, c l i = c l j)
    (hy : Tendsto y atTop (𝓝 x))
    (hx : ∀ i j, a i = a j ∨ sqDist x (a i) ≠ sqDist x (a j)) :
    ∀ᶠ l in atTop, pref (c l) (y l) = pref a x := by
  have h : ∀ᶠ l in atTop, ∀ i j,
      sqDist (y l) (c l i) ≤ sqDist (y l) (c l j) ↔ sqDist x (a i) ≤ sqDist x (a j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases hx i j with hij | hij
    · filter_upwards [he i j hij] with l hl
      simp [hl, hij]
    · have hi := sq_lim hy (hc.apply_nhds i)
      have hj := sq_lim hy (hc.apply_nhds j)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · filter_upwards [hi.eventually_lt hj hlt] with l hl
        exact iff_of_true hl.le hlt.le
      · filter_upwards [hj.eventually_lt hi hgt] with l hl
        exact iff_of_false hl.not_ge hgt.not_ge
  filter_upwards [h] with l hl
  exact Finset.filter_congr fun i _ => forall_congr' (hl i)

private lemma tally_lim {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    {a : Profile m n} {c : ℕ → Profile m n} (hc : Tendsto c atTop (𝓝 a))
    (he : ∀ i j, a i = a j → ∀ᶠ l in atTop, c l i = c l j) (k : Fin n) :
    Tendsto (fun l => tally (q l) (c l) k) atTop (𝓝 (share a k)) := by
  simp_rw [← step_int, share]
  apply Tendsto.div_const
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro l
    apply Integrable.aestronglyMeasurable
    unfold stepVote
    exact integrable_finsetSum _ fun u _ => cell_int _ u _
  · exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  · intro l
    filter_upwards [ae_interior m] with x hx
    rw [step_eq _ _ _ hx]
    exact lottery_bound _ _
  · filter_upwards [ae_interior m, regular a, ae_restrict_mem
      (show MeasurableSet (compass m) from measurableSet_Icc)] with x hx hr hx'
    have hy := (snap_lim hx').comp hq
    apply tendsto_const_nhds.congr'
    filter_upwards [pref_stable hc he hy hr] with l hl
    change pref (c l) (snap (q l) x) = pref a x at hl
    rw [step_eq _ _ _ hx, hl]

/- 在固定的正间隔下取极限。 -/
private lemma collisions {a : Profile m n} {c : ℕ → Profile m n} {r : ℕ}
    (hc : Tendsto c atTop (𝓝 a)) (hs : ∀ l, spaced r (c l)) :
    ∀ i j, a i = a j → ∀ᶠ l in atTop, c l i = c l j := by
  intro i j hij
  have h := (hc.apply_nhds i).dist (hc.apply_nhds j)
  rw [hij, dist_self] at h
  filter_upwards [h.eventually (gt_mem_nhds (tol_pos r))] with l hl
  exact (hs l i j).resolve_right (not_le.mpr hl)

private lemma mem_leaders {v : Fin n → ℝ} {i : Fin n} :
    i ∈ leaders v ↔ ∀ j, v j ≤ v i := by simp [leaders]

private lemma band_limit {v : Fin n → ℝ} {f : ℕ → Fin n → ℝ} {s : Finset (Fin n)}
    {p : ℕ → ℕ} {r : ℕ} (hp : Tendsto p atTop atTop)
    (hf : ∀ i, Tendsto (fun l => f l i) atTop (𝓝 (v i)))
    (h : ∀ l, band s r (p l) (f l)) : leaders v = s := by
  have outside (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∉ s) : v j < v i := by
    have H : v j + tol r ≤ v i := le_of_tendsto_of_tendsto' ((hf j).add_const _) (hf i)
      fun l => ((h l).2 i hi j).2 hj
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (tol_pos r)) H
  ext i
  rw [mem_leaders]
  constructor
  · intro hi
    by_contra hn
    obtain ⟨j, hj⟩ := (h 0).1
    exact (outside j hj i hn).not_ge (hi j)
  · intro hi j
    by_cases hj : j ∈ s
    · have H : v j ≤ v i + 0 := le_of_tendsto_of_tendsto' (hf j)
        ((hf i).add (tol_lim.comp hp)) fun l => ((h l).2 i hi j).1 hj
      simpa using H
    · exact (outside i hi j hj).le

/-- 一个闭集中的每个点都具有指定的当选者集合，并有一次真正的有利偏离。 -/
private lemma forbidden_gain {a : Profile m n} {k : Fin n} {s t : Finset (Fin n)} {r : ℕ}
    (ha : a ∈ forbidden m k s t r) :
    ∃ b ∈ compass m, leaders (share a) = s ∧
      leaders (share (Function.update a k b)) = t ∧ payoff a k < payoff (Function.update a k b) k := by
  have h (p : ℕ) : ∃ (q : ℕ) (c : Profile m n) (b : Point m),
      p ≤ q ∧ dist c a < tol p ∧ b ∈ compass m ∧ lottery s k < lottery t k ∧
      spaced r c ∧ spaced r (Function.update c k b) ∧
      band s r p (tally q c) ∧ band t r p (tally q (Function.update c k b)) := by
    have hm := mem_iInter.mp ha p
    obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.mp hm _ (tol_pos p)
    obtain ⟨q, hq⟩ := mem_iUnion.mp hc
    obtain ⟨hp, u, w, _, hg, h₁, h₂, h₃, h₄⟩ := mem_iUnion.mp hq
    exact ⟨q, c, site q w, hp, (dist_comm c a).trans_lt hd, site_mem q w,
      hg, h₁, h₂, h₃, h₄⟩
  choose q c b hp hdist hmem hgain hsep hsep' hband hband' using h
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono (fun p => hp p) tendsto_id
  have hc : Tendsto c atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun p => (hdist p).le) tol_lim)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (show IsCompact (compass m) from isCompact_Icc).tendsto_subseq
    (x := b) hmem
  have hqφ := hq.comp hφ.tendsto_atTop
  have hcφ := hc.comp hφ.tendsto_atTop
  have hdφ := hcφ.update k hlim
  have hs : leaders (share a) = s :=
    band_limit (f := fun l => tally (q (φ l)) (c (φ l))) hφ.tendsto_atTop
      (tally_lim hqφ hcφ (collisions hcφ (r := r) fun l => hsep (φ l)))
      (fun l => hband (φ l))
  have ht : leaders (share (Function.update a k x)) = t :=
    band_limit (f := fun l => tally (q (φ l)) (Function.update (c (φ l)) k (b (φ l))))
      hφ.tendsto_atTop
      (tally_lim hqφ hdφ (collisions hdφ (r := r) fun l => hsep' (φ l)))
      (fun l => hband' (φ l))
  refine ⟨x, hx, hs, ht, ?_⟩
  rw [payoff, payoff, hs, ht]
  exact hgain 0

/- 反方向同时取整所有位置，确保完全重合处仍然重合。 -/
private def rounded (a : Profile m n) (q : ℕ) : Profile m n := fun i => snap q (a i)

private lemma rounded_lim {a : Profile m n} (ha : a ∈ legal m n) :
    Tendsto (rounded a) atTop (𝓝 a) :=
  tendsto_pi_nhds.mpr fun i => snap_lim (ha i)

private lemma rounded_spaced {a : Profile m n} (ha : a ∈ legal m n) :
    ∀ᶠ r in atTop, ∀ᶠ q in atTop, spaced r (rounded a q) := by
  have h : ∀ i j, ∀ᶠ r in atTop, ∀ᶠ q in atTop,
      rounded a q i = rounded a q j ∨ tol r ≤ dist (rounded a q i) (rounded a q j) := by
    intro i j
    by_cases hij : a i = a j
    · exact Eventually.of_forall fun r => Eventually.of_forall fun q =>
        Or.inl (congrArg (snap q) hij)
    · have hp := dist_pos.mpr hij
      filter_upwards [tol_lim.eventually (gt_mem_nhds hp)] with r hr
      have hd := ((rounded_lim ha).apply_nhds i).dist ((rounded_lim ha).apply_nhds j)
      filter_upwards [hd.eventually (lt_mem_nhds hr)] with q hq
      exact Or.inr (le_of_lt hq)
  simp only [spaced, eventually_all]
  exact h

private lemma rounded_tally {a : Profile m n} (ha : a ∈ legal m n) (i : Fin n) :
    Tendsto (fun q => tally q (rounded a q) i) atTop (𝓝 (share a i)) :=
  tally_lim tendsto_id (rounded_lim ha)
    (fun _ _ h => Eventually.of_forall fun q => congrArg (snap q) h) i

private lemma band_eventually {v : Fin n → ℝ} {f : ℕ → Fin n → ℝ} (k : Fin n)
    (hf : ∀ i, Tendsto (fun q => f q i) atTop (𝓝 (v i))) :
    ∀ᶠ r in atTop, ∀ p, ∀ᶠ q in atTop, band (leaders v) r p (f q) := by
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image v ⟨k, Finset.mem_univ _⟩
  have hn : (leaders v).Nonempty := ⟨w, mem_leaders.mpr fun j => hw j (Finset.mem_univ _)⟩
  have gap : ∀ᶠ r in atTop, ∀ i ∈ leaders v, ∀ j,
      j ∉ leaders v → v j + tol r < v i := by
    refine (eventually_all_finset _).mpr fun i hi => eventually_all.mpr fun j => ?_
    by_cases hj : j ∈ leaders v
    · exact Eventually.of_forall fun _ h => False.elim (h hj)
    have hlt : v j < v i := lt_of_not_ge fun h =>
      hj (mem_leaders.mpr fun l => (mem_leaders.mp hi l).trans h)
    have ht := tol_lim.const_add (v j)
    rw [add_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hlt)] with r hr
    exact fun _ => hr
  filter_upwards [gap] with r hr
  intro p
  unfold band
  refine (Eventually.of_forall (fun _ => hn)).and ?_
  refine (eventually_all_finset _).mpr fun i hi => eventually_all.mpr fun j => ?_
  by_cases hj : j ∈ leaders v
  · have hlt := lt_of_le_of_lt (mem_leaders.mp hi j) (lt_add_of_pos_right _ (tol_pos p))
    filter_upwards [(hf j).eventually_lt ((hf i).add_const _) hlt] with q hq
    exact ⟨fun _ => hq.le, fun h => False.elim (h hj)⟩
  · filter_upwards [((hf j).add_const _).eventually_lt (hf i) (hr i hi j hj)] with q hq
    exact ⟨fun h => False.elim (hj h), fun _ => hq.le⟩

private lemma gain_forbidden {a : Profile m n} (ha : a ∈ legal m n)
    {k : Fin n} {b : Point m} (hb : b ∈ compass m)
    (hg : payoff a k < payoff (Function.update a k b) k) :
    ∃ r, a ∈ forbidden m k (leaders (share a)) (leaders (share (Function.update a k b))) r := by
  let d := Function.update a k b
  have hd : d ∈ legal m n := by
    intro i
    by_cases hi : i = k
    · simpa [d, hi] using hb
    · simpa [d, hi] using ha i
  have hA := band_eventually (f := fun q => tally q (rounded a q)) k (rounded_tally ha)
  have hD := band_eventually (f := fun q => tally q (rounded d q)) k (rounded_tally hd)
  obtain ⟨r, ⟨hs, ht⟩, h₁, h₂⟩ := (((rounded_spaced ha).and (rounded_spaced hd)).and
    (hA.and hD)).exists
  refine ⟨r, mem_iInter.mpr fun p => mem_closure_of_tendsto (rounded_lim ha) ?_⟩
  filter_upwards [eventually_ge_atTop p, hs, ht, h₁ p, h₂ p] with q hp hs' ht' h₁' h₂'
  choose u hu using fun i => snap_grid q (ha i)
  obtain ⟨w, hw⟩ := snap_grid q hb
  have he : Function.update (rounded a q) k (site q w) = rounded d q := by
    rw [← hw]
    exact (Function.comp_update (snap q) a k b).symm
  refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hp, u, w, funext hu, ?_⟩⟩
  dsimp only
  rw [he]
  exact ⟨hg, hs', ht', h₁', h₂'⟩

private lemma classification (m n : ℕ) :
    {a : Profile m n | IsNash a} = classified m n := by
  ext a
  simp only [mem_ofPred_eq, IsNash, classified, mem_inter_iff, mem_iInter, mem_compl_iff]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun k s t r he => ?_⟩
    obtain ⟨b, hb, _, _, hg⟩ := forbidden_gain he
    exact hg.not_ge (h k b hb)
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun k b hb => le_of_not_gt fun hg => ?_⟩
    obtain ⟨r, hr⟩ := gain_forbidden ha hb hg
    exact h k _ _ r hr

private lemma classified_gdelta (m n : ℕ) : IsGδ (classified m n) := by
  have hl : IsClosed (legal m n) := by
    have he : legal m n = ⋂ i : Fin n, (fun a : Profile m n => a i) ⁻¹' compass m := by
      ext a
      simp [legal]
    rw [he]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  refine hl.isGδ.inter (IsGδ.iInter fun k => IsGδ.iInter fun s =>
    IsGδ.iInter fun t => IsGδ.iInter_of_isOpen fun r => ?_)
  exact (isClosed_iInter fun _ => isClosed_closure).isOpen_compl

/- 对手同址时，得票只取决于两个开半空间截出的体积。 -/
private def region (a b : Point m) := {x ∈ compass m | sqDist x a < sqDist x b}

private lemma region_meas (a b : Point m) : MeasurableSet (region a b) := by
  have h (z : Point m) : Continuous (fun x => sqDist x z) := by unfold sqDist; fun_prop
  exact measurableSet_Icc.inter (isOpen_lt (h a) (h b)).measurableSet

private lemma region_fin (a b : Point m) : volume (region a b) ≠ ⊤ :=
  measure_ne_top_of_subset (show region a b ⊆ compass m from fun _ h => h.1)
    isCompact_Icc.measure_lt_top.ne

private lemma region_integral {a b : Point m} (hab : a ≠ b) {f : Point m → ℝ} {v : ℝ}
    (h : ∀ x, sqDist x a < sqDist x b → f x = v)
    (h' : ∀ x, sqDist x b < sqDist x a → f x = 0) :
    (∫ x in compass m, f x) = volume.real (region a b) * v := by
  rw [← integral_indicator (show MeasurableSet (compass m) from measurableSet_Icc),
    ← smul_eq_mul, ← integral_indicator_const v (region_meas a b)]
  apply integral_congr_ae
  filter_upwards [bisector_null hab] with x hx
  by_cases hc : x ∈ compass m
  · rw [indicator_of_mem hc]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [indicator_of_mem (show x ∈ region a b from ⟨hc, hlt⟩), h x hlt]
    · rw [indicator_of_notMem (show x ∉ region a b from fun h => hgt.not_ge h.2.le), h' x hgt]
  · rw [indicator_of_notMem hc, indicator_of_notMem (show x ∉ region a b from fun h => hc h.1)]

private lemma wins_against_cluster {a : Profile m n} {k : Fin n} {u v : Point m}
    (hk : a k = u) (h : ∀ j, j ≠ k → a j = v) (hne : u ≠ v)
    (hwin : volume.real (region v u) < volume.real (region u v) * ((n - 1 : ℕ) : ℝ)) :
    leaders (share a) = {k} := by
  have hp (x : Point m) (hx : sqDist x u < sqDist x v) : pref a x = {k} := by
    ext i
    simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hi'
      have he := hi k
      rw [h i hi', hk] at he
      exact hx.not_ge he
    · rintro rfl j
      by_cases hj : j = i
      · simp [hj]
      · rw [hk, h j hj]
        exact hx.le
  have hj (j : Fin n) (hjk : j ≠ k) : share a j < share a k := by
    have ho (x : Point m) (hx : sqDist x v < sqDist x u) :
        pref a x = Finset.univ.erase k := by
      ext i
      simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hi he
        have H := hi j
        rw [he, hk, h j hjk] at H
        exact hx.not_ge H
      · intro hi l
        rw [h i hi]
        by_cases hl : l = k
        · rw [hl, hk]
          exact hx.le
        · rw [h l hl]
    have hk' : (∫ x in compass m, lottery (pref a x) k) = volume.real (region u v) * 1 :=
      region_integral hne (fun x hx => by simp [hp x hx, lottery])
        (fun x hx => by simp [ho x hx, lottery])
    have hj' : (∫ x in compass m, lottery (pref a x) j) =
        volume.real (region v u) * (1 / ((n - 1 : ℕ) : ℝ)) :=
      region_integral hne.symm
        (fun x hx => by simp [ho x hx, lottery, hjk, Finset.card_erase_of_mem])
        (fun x hx => by simp [hp x hx, lottery, hjk])
    have hn : 0 < ((n - 1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this
    unfold share
    rw [hk', hj', mul_one, ← mul_div_assoc, mul_one]
    exact div_lt_div_of_pos_right ((div_lt_iff₀ hn).mpr hwin) (by positivity)
  ext i
  rw [mem_leaders, Finset.mem_singleton]
  constructor
  · intro hi
    exact of_not_not fun hne' => (hj i hne').not_ge (hi k)
  · intro hi j
    rw [hi]
    by_cases h' : j = k
    · exact h' ▸ le_rfl
    · exact (hj j h').le

private lemma zero_mem : (0 : Point m) ∈ compass m :=
  ⟨fun _ => by norm_num, fun _ => by norm_num⟩

/-- 原点战胜任意非零同址对手。反射后的对手区域包含在原点区域内，且漏掉原点的一个邻域。 -/
private lemma origin_area {v : Point m} (hv : v ≠ 0) :
    volume.real (region v 0) < volume.real (region 0 v) := by
  let R := Neg.neg ⁻¹' region v 0
  have hR : volume R = volume (region v 0) := Measure.measure_preimage_neg _ _
  have hsub : R ⊆ region 0 v := by
    intro x hx
    change -x ∈ region v 0 at hx
    have he : sqDist x v + sqDist (-x) v =
        sqDist x 0 + sqDist (-x) 0 + 2 * sqDist 0 v := by
      simp only [sqDist, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.neg_apply, Pi.zero_apply]
      ring
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · have h : -x i ≤ 1 := hx.1.2 i
      change -1 ≤ x i
      linarith
    · have h : -1 ≤ -x i := hx.1.1 i
      change x i ≤ 1
      linarith
    · linarith [hx.2, sq_pos hv.symm]
  have hnhds : region 0 v \ R ∈ 𝓝 (0 : Point m) := by
    have hc : compass m ∈ 𝓝 (0 : Point m) :=
      pi_Icc_mem_nhds (fun _ => by norm_num) (fun _ => by norm_num)
    have h (z : Point m) : Continuous (fun x => sqDist x z) := by unfold sqDist; fun_prop
    have ho := isOpen_lt (h 0) (h v)
    have hz : sqDist (0 : Point m) 0 < sqDist 0 v := by simpa [sqDist] using sq_pos hv.symm
    have hs : {x | sqDist x 0 < sqDist x v} ∈ 𝓝 (0 : Point m) := ho.mem_nhds hz
    have hn : Tendsto (fun x : Point m => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : Point m))
    filter_upwards [hc, hs, hn.eventually hs] with x hx hx' hx''
    exact ⟨⟨hx, hx'⟩, fun hr => (show sqDist (-x) 0 < sqDist (-x) v from hx'').not_ge hr.2.le⟩
  have hd : 0 < volume.real (region 0 v \ R) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume hnhds).ne'
      (measure_ne_top_of_subset sdiff_subset (region_fin 0 v))
  have hm : MeasurableSet R := (region_meas v 0).preimage measurable_neg
  rw [measureReal_sdiff hsub hm (region_fin 0 v)] at hd
  have er : volume.real R = volume.real (region v 0) := congrArg ENNReal.toReal hR
  linarith


private lemma origin_wins (hn : 2 ≤ n) {a : Profile m n} {k : Fin n} {v : Point m}
    (hk : a k = 0) (h : ∀ j, j ≠ k → a j = v) (hv : v ≠ 0) :
    leaders (share a) = {k} := by
  apply wins_against_cluster hk h hv.symm
  have hn' : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  exact (origin_area hv).trans_le (le_mul_of_one_le_right measureReal_nonneg hn')

private lemma slab_vol (i : Fin m) {l u : Point m} (h : l ≤ u)
    (h' : ∀ j, j ≠ i → u j - l j = 2) :
    volume.real (Icc l u) = (u i - l i) * 2 ^ (m - 1) := by
  rw [measureReal_def, Real.volume_Icc_pi_toReal h,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Finset.prod_eq_pow_card (b := (2 : ℝ))
    (fun j hj => h' j (Finset.mem_erase.mp hj).1)]
  simp [Finset.card_erase_of_mem]

/-- 沿第 i 轴移到 1/2，分界面为 x i = 1/4。用 3/10 起的闭长方体作严格下界。 -/
private lemma beat_zero (hm : 0 < m) (hn : 3 ≤ n) :
    ∃ u ∈ compass m, u ≠ 0 ∧
      volume.real (region 0 u) < volume.real (region u 0) * ((n - 1 : ℕ) : ℝ) := by
  let i : Fin m := ⟨0, hm⟩
  let u : Point m := fun j => if j = i then 1/2 else 0
  have hu : u ∈ compass m := by
    constructor <;> intro j <;> simp only [u] <;> split <;> norm_num
  have hne : u ≠ 0 := fun h => by simpa [u] using congrFun h i
  have eq (x : Point m) : sqDist x u - sqDist x 0 = 1/4 - x i := by
    unfold sqDist
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [u]
      ring
    · intro j _ hj
      simp [u, hj]
  let lo : Point m := fun j => if j = i then 3/10 else -1
  let hi : Point m := fun j => if j = i then 1/4 else 1
  let one : Point m := fun _ => 1
  have low : Icc lo one ⊆ region u 0 := by
    intro x hx
    have hxi : 3/10 ≤ x i := by simpa [lo] using hx.1 i
    refine ⟨⟨?_, hx.2⟩, by linarith [eq x]⟩
    intro j
    apply le_trans _ (hx.1 j)
    unfold lo
    split <;> norm_num
  have high : region 0 u ⊆ Icc (-one) hi := by
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    intro j
    by_cases hj : j = i
    · simp only [hi, hj, if_true]
      linarith [eq x, hx.2]
    · simpa [hi, hj] using hx.1.2 j
  have hL := measureReal_mono low (region_fin u 0)
  have hH := measureReal_mono (μ := volume) high isCompact_Icc.measure_lt_top.ne
  rw [slab_vol i (by intro j; simp [lo, one]; split <;> norm_num)
    (by intro j hj; norm_num [one, lo, hj])] at hL
  rw [slab_vol i (by intro j; simp [hi, one]; split <;> norm_num)
    (by intro j hj; norm_num [one, hi, hj])] at hH
  simp only [one, hi, lo, if_true, Pi.neg_apply] at hL hH
  have hn' : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
  refine ⟨u, hu, hne, lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hn' measureReal_nonneg)⟩
  linarith [show 0 < (2 : ℝ) ^ (m - 1) by positivity]

private lemma uniform (x : Point m) (k : Fin n) :
    payoff (fun _ => x) k = 1 / (n : ℝ) := by
  have hp (y : Point m) : pref (fun _ : Fin n => x) y = Finset.univ := by
    ext i
    simp [pref]
  have hl : leaders (share (fun _ : Fin n => x)) = Finset.univ := by
    ext i
    simp only [mem_leaders, Finset.mem_univ, iff_true]
    intro j
    simp [share, hp, lottery]
  simp [payoff, hl, lottery]

private lemma payoff_of_win {a : Profile m n} {k : Fin n} (h : leaders (share a) = {k}) :
    payoff a k = 1 := by simp [payoff, h, lottery]

private lemma rivals (hm : 0 < m) (hn : 3 ≤ n) {a : Profile m n} (ha : IsNash a)
    (k : Fin n) (x : Point m) (h : ∀ j, j ≠ k → a j = x) : payoff a k = 1 := by
  have exists_win : ∃ b ∈ compass m, leaders (share (Function.update a k b)) = {k} := by
    by_cases hx : x = 0
    · obtain ⟨u, hu, hne, hvol⟩ := beat_zero hm hn
      exact ⟨u, hu, wins_against_cluster (Function.update_self k u a)
        (fun j hj => by rw [Function.update_of_ne hj, h j hj, hx]) hne hvol⟩
    · exact ⟨0, zero_mem, origin_wins (by omega) (Function.update_self k 0 a)
        (fun j hj => by rw [Function.update_of_ne hj, h j hj]) hx⟩
  obtain ⟨b, hb, hwin⟩ := exists_win
  have hp := ha.2 k b hb
  rw [payoff_of_win hwin] at hp
  exact le_antisymm ((le_abs_self _).trans (lottery_bound _ _)) hp

private lemma no_cluster (hm : 0 < m) (hn : 3 ≤ n) (x : Point m) :
    ¬ IsNash (fun _ : Fin n => x) := by
  intro ha
  let k : Fin n := ⟨0, by omega⟩
  have he := rivals hm hn ha k x (fun _ _ => rfl)
  rw [uniform] at he
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) h]


private lemma single_candidate (m : ℕ) (a : Profile m 1) : IsNash a ↔ a ∈ legal m 1 := by
  have h (c : Profile m 1) (k : Fin 1) : payoff c k = 1 := by
    have he : c = fun _ => c k := funext fun i => congrArg c (Subsingleton.elim i k)
    calc
      payoff c k = payoff (fun _ => c k) k := congrArg (fun d => payoff d k) he
      _ = 1 := by simp [uniform]
  exact ⟨And.left, fun ha => ⟨ha, fun k b _ => by rw [h, h]⟩⟩

private lemma other (k : Fin 2) : ∃ j : Fin 2, j ≠ k := by
  by_cases hk : k = 0
  · exact ⟨1, by omega⟩
  · exact ⟨0, Ne.symm hk⟩

private lemma two_candidates (m : ℕ) (a : Profile m 2) :
    IsNash a ↔ a 0 = 0 ∧ a 1 = 0 := by
  constructor
  · intro ha
    have tie : leaders (share a) = Finset.univ := by
      ext k
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := other k
      have he : Function.update a k (a i) = fun _ => a i := by
        funext j
        by_cases hj : j = k
        · simp [hj]
        · rw [Function.update_of_ne hj, show j = i by omega]
      have hp := ha.2 k (a i) (ha.1 i)
      rw [he, uniform] at hp
      by_contra hk
      norm_num [payoff, lottery, hk] at hp
    have hz (i : Fin 2) : a i = 0 := by
      by_contra hi
      obtain ⟨k, hk⟩ := other i
      have hw : leaders (share (Function.update a k 0)) = {k} := by
        apply origin_wins (v := a i) le_rfl (Function.update_self k 0 a) _ hi
        intro j hj
        rw [Function.update_of_ne hj, show j = i by omega]
      have hp := ha.2 k 0 zero_mem
      rw [payoff_of_win hw] at hp
      norm_num [payoff, lottery, tie] at hp
    exact ⟨hz 0, hz 1⟩
  · rintro ⟨h₀, h₁⟩
    have he : a = fun _ => 0 := by
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    rw [he]
    refine ⟨fun _ => zero_mem, fun k b _ => ?_⟩
    by_cases hb : b = 0
    · have ha : Function.update (fun _ : Fin 2 => (0 : Point m)) k b = fun _ => 0 := by
        funext i
        by_cases hi : i = k <;> simp [hi, hb]
      rw [ha]
    obtain ⟨i, hi⟩ := other k
    have hw : leaders (share (Function.update (fun _ : Fin 2 => (0 : Point m)) k b)) = {i} := by
      apply origin_wins (v := b) le_rfl _ _ hb
      · simp [hi]
      intro j hj
      rw [show j = k by omega, Function.update_self]
    rw [uniform]
    norm_num [payoff, hw, lottery, Ne.symm hi]

end
end Election

theorem OMA.solution : type_of% @OMA.S_mo_351359_c2.main := by
  refine ⟨?_, Election.single_candidate, Election.two_candidates,
    fun _ _ hm hn _ ha => Election.rivals hm hn ha, fun _ _ => Election.no_cluster⟩
  intro m n
  refine ⟨Election.classification m n, ?_⟩
  rw [Election.classification]
  exact Election.classified_gdelta m n
