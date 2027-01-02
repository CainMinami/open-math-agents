import OMAStatements.S_mo_402538_c2

open MeasureTheory Set OMA.S_mo_402538_c2
noncomputable section
namespace GreedySquare

abbrev P := ℝ × ℝ
abbrev Cloud (N : ℕ) := Fin N → P
abbrev Q : Set P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
abbrev U := volume.restrict (Icc (0 : ℝ) 1)

local instance : IsProbabilityMeasure U := by
  constructor
  simp [U, Real.volume_Icc]

local instance : IsProbabilityMeasure uniformSquare := by
  change IsProbabilityMeasure (U.prod U)
  infer_instance

local instance (N : ℕ) : IsProbabilityMeasure (samples N) := by
  unfold samples
  infer_instance

lemma all_inside (N : ℕ) : ∀ᵐ x ∂samples N, ∀ j, x j ∈ Q := by
  rw [ae_all_iff]
  intro j
  have h : ∀ᵐ p ∂uniformSquare, p ∈ Q := by
    rw [uniformSquare, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  exact (measurePreserving_eval (fun _ : Fin N => uniformSquare) j).quasiMeasurePreserving.ae h

lemma length_bounds (p r : ℝ) (hr : 0 ≤ r) :
    U.real (Icc (p-r) (p+r)) ≤ 2*r ∧
    (p ∈ Icc (0 : ℝ) 1 → r ≤ 1 → r ≤ U.real (Icc (p-r) (p+r))) := by
  rw [U, measureReal_restrict_apply measurableSet_Icc, Icc_inter_Icc, Real.volume_real_Icc]
  constructor
  · exact max_le (by grind) (by linarith)
  · simp only [mem_Icc]
    grind

lemma area_bounds (p : P) (r : ℝ) (hr : 0 ≤ r) :
    uniformSquare.real (Metric.closedBall p r) ≤ 4*r^2 ∧
    (p ∈ Q → r ≤ 1 → r^2 ≤ uniformSquare.real (Metric.closedBall p r)) := by
  have he : Metric.closedBall p r =
      Icc (p.1-r) (p.1+r) ×ˢ Icc (p.2-r) (p.2+r) := by
    ext q
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le,
      mem_prod, mem_Icc]
    grind
  rw [he, uniformSquare, measureReal_prod_prod]
  constructor
  · have h := mul_le_mul (length_bounds p.1 r hr).1 (length_bounds p.2 r hr).1
      measureReal_nonneg (by positivity)
    exact h.trans (by nlinarith)
  · intro hp h1
    rw [sq]
    exact mul_le_mul ((length_bounds p.1 r hr).2 hp.1 h1)
      ((length_bounds p.2 r hr).2 hp.2 h1) hr measureReal_nonneg

variable {n : ℕ}

def fill (j : Fin (n+1)) (y : Cloud n) (z : P) : Cloud (n+1) :=
  j.insertNth (α := fun _ => P) z y

@[simp] lemma fill_self (j : Fin (n+1)) (y : Cloud n) (z : P) : fill j y z j = z :=
  Fin.insertNth_apply_same _ _ _

lemma fill_other {j a : Fin (n+1)} (h : a ≠ j) (y : Cloud n) (z w : P) :
    fill j y z a = fill j y w a := by
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq h
  simp [fill]

def slice (j : Fin (n+1)) (A : Set (Cloud (n+1))) (y : Cloud n) : ℝ :=
  uniformSquare.real (fill j y ⁻¹' A)

lemma fubini (j : Fin (n+1)) {A : Set (Cloud (n+1))} (hA : MeasurableSet A) :
    Integrable (slice j A) (samples n) ∧
    (∫ y, slice j A y ∂samples n) = (samples (n+1)).real A := by
  let e : Cloud (n+1) ≃ᵐ P × Cloud n := MeasurableEquiv.piFinSuccAbove (fun _ => P) j
  have mp : MeasurePreserving e (samples (n+1)) (uniformSquare.prod (samples n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => uniformSquare) j
  let B := e.symm ⁻¹' A
  have hB : MeasurableSet B := e.symm.measurable hA
  have hi : Integrable (B.indicator (1 : P × Cloud n → ℝ)) (uniformSquare.prod (samples n)) :=
    (integrable_const (1 : ℝ)).indicator hB
  have he : slice j A = fun y => ∫ z, B.indicator (1 : P × Cloud n → ℝ) (z,y) ∂uniformSquare := by
    funext y
    have hm : MeasurableSet (fill j y ⁻¹' A) :=
      (measurable_id.prodMk (measurable_const (a := y))) hB
    unfold slice
    rw [← integral_indicator_one hm]
    rfl
  rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi, integral_indicator_one hB]
  exact congrArg ENNReal.toReal (mp.symm e |>.measure_preimage hA.nullMeasurableSet)

variable {N : ℕ}

def near (m : Finset (Fin N)) (r : ℝ) (j : Fin N) : Set (Cloud N) :=
  {x | ∃ a ∈ m.erase j, dist (x j) (x a) ≤ r}

lemma fixedProp (p : Prop) : MeasurableSet { _x : Cloud N | p } := by
  by_cases h : p <;> simp [h]

lemma dist_meas (a b : Fin N) : Measurable fun x : Cloud N => dist (x a) (x b) := by
  fun_prop

lemma near_meas (m : Finset (Fin N)) (r : ℝ) (j : Fin N) :
    MeasurableSet (near m r j) := by
  simp only [near, ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun a => (fixedProp _).inter
    (measurableSet_le (dist_meas j a) measurable_const)

def pack (N k : ℕ) (r : ℝ) : Set (Cloud N) :=
  {x | ∃ s : Finset (Fin N), k ≤ s.card ∧ (∀ a ∈ s, x a ∈ Q) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2*r < dist (x a) (x b)}

lemma pack_meas (N k : ℕ) (r : ℝ) : MeasurableSet (pack N k r) := by
  simp only [pack, ofPred_exists, ofPred_and, ofPred_forall]
  refine MeasurableSet.iUnion fun s => MeasurableSet.inter (fixedProp _)
    (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply a) (measurableSet_Icc.prod measurableSet_Icc)
  · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const (dist_meas a b)

/- 逐点积分计数。 -/
open scoped Classical

def count (m : Finset (Fin N)) (A : Fin N → Set (Cloud N)) (x : Cloud N) : ℝ :=
  ((m.filter fun j => x ∈ A j).card : ℝ)

lemma mean_count (m : Finset (Fin N)) (A : Fin N → Set (Cloud N))
    (hA : ∀ j, MeasurableSet (A j)) :
    Measurable (count m A) ∧ Integrable (count m A) (samples N) ∧
    (∫ x, count m A x ∂samples N) = ∑ j ∈ m, (samples N).real (A j) := by
  have he : count m A = fun x => ∑ j ∈ m, (A j).indicator (1 : Cloud N → ℝ) x := by
    funext x
    simp [count, Set.indicator, Finset.sum_boole]
  have hi (i : Fin N) (_ : i ∈ m) : Integrable ((A i).indicator (1 : Cloud N → ℝ)) (samples N) :=
    (integrable_const (1 : ℝ)).indicator (hA i)
  rw [he]
  refine ⟨Finset.measurable_fun_sum _ (fun j _ => measurable_const.indicator (hA j)),
    integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j _ => integral_indicator_one (hA j)

lemma near_bound (m : Finset (Fin (n+1))) (r : ℝ) (hr : 0 < r) (j : Fin (n+1)) :
    (samples (n+1)).real (near m (2*r) j) ≤ m.card * (16*r^2) := by
  obtain ⟨hi, he⟩ := fubini j (near_meas m (2*r) j)
  rw [← he]
  have h (y : Cloud n) : slice j (near m (2*r) j) y ≤ m.card * (16*r^2) := by
    let B := fun a => Metric.closedBall (fill j y 0 a) (2*r)
    have hs : fill j y ⁻¹' near m (2*r) j ⊆ ⋃ a ∈ m, B a := by
      rintro z ⟨a, ha, hz⟩
      obtain ⟨hne, ham⟩ := Finset.mem_erase.mp ha
      rw [fill_self, fill_other hne y z 0] at hz
      exact mem_iUnion₂.mpr ⟨a, ham, hz⟩
    refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le m B).trans ?_)
    calc
      _ ≤ ∑ _a ∈ m, 16*r^2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact (area_bounds _ (2*r) (by positivity)).1.trans (by nlinarith)
      _ = _ := by simp
  simpa using integral_mono hi (integrable_const _) h

/- 只需 k 个中心覆盖时，任意子样本中至多有 k 个孤立点。 -/
lemma few_isolated (x : Cloud N) (m s : Finset (Fin N)) (r : ℝ)
    (hc : ∀ j, ∃ a ∈ s, dist (x j) (x a) ≤ r) :
    (m.card : ℝ) - s.card ≤ count m (near m (2*r)) x := by
  choose f hf hd using hc
  let p := fun j => x ∈ near m (2*r) j
  have hu : (m.filter fun j => ¬p j).card ≤ s.card := by
    refine Finset.card_le_card_of_injOn f (fun j _ => hf j) ?_
    intro i hi j hj hij
    by_contra hne
    apply (Finset.mem_filter.mp hi).2
    refine ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hne, (Finset.mem_filter.mp hj).1⟩, ?_⟩
    have hdj := hd j
    rw [← hij, dist_comm] at hdj
    linarith [dist_triangle (x i) (x (f i)) (x j), hd i]
  have hc' := Finset.card_filter_add_card_filter_not (s := m) p
  rw [sub_le_iff_le_add]
  unfold count
  exact_mod_cast (show m.card ≤ (m.filter p).card + s.card by omega)

/- 有 k 个相距大于 2r 的点时，其中有邻居的点可单射到其余点中。 -/
def crowded (N k : ℕ) (r : ℝ) (j : Fin N) := pack N k r ∩ near Finset.univ r j

lemma crowded_meas (N k : ℕ) (r : ℝ) (j : Fin N) :
    MeasurableSet (crowded N k r j) :=
  (pack_meas N k r).inter (near_meas _ _ _)

lemma few_crowded (x : Cloud N) (k : ℕ) (hk : k ≤ N) (r : ℝ) (hr : 0 < r) :
    count Finset.univ (crowded N k r) x ≤ 2*((N : ℝ)-k) := by
  let t := Finset.univ.filter fun j => x ∈ crowded N k r j
  suffices h : t.card ≤ 2 * (N-k) by
    unfold count
    rw [← Nat.cast_sub hk]
    exact_mod_cast h
  by_cases ht : t.Nonempty
  · obtain ⟨j, hj⟩ := ht
    obtain ⟨s, hs, _, hsep⟩ := (Finset.mem_filter.mp hj).2.1
    have hnei : ∀ a ∈ t, ∃ b, b ≠ a ∧ dist (x a) (x b) ≤ r := by
      intro a ha
      obtain ⟨b, hb, hd⟩ := (Finset.mem_filter.mp ha).2.2
      exact ⟨b, (Finset.mem_erase.mp hb).1, hd⟩
    have : Nonempty (Fin N) := ⟨j⟩
    choose! f hf hd using hnei
    have hi : (t ∩ s).card ≤ sᶜ.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro a ha
        obtain ⟨hat, has⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_compl.mpr fun hb =>
          (hsep a has _ hb (hf a hat).symm).not_ge (by linarith [hd a hat])
      · intro a ha b hb hab
        obtain ⟨hat, has⟩ := Finset.mem_inter.mp ha
        obtain ⟨hbt, hbs⟩ := Finset.mem_inter.mp hb
        by_contra hn
        have hdb := hd b hbt
        rw [← hab, dist_comm] at hdb
        linarith [hsep a has b hbs hn, dist_triangle (x a) (x (f a)) (x b), hd a hat]
    have ho : (t \ s).card ≤ sᶜ.card :=
      Finset.card_le_card fun a ha => Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2
    have he := Finset.card_sdiff_add_card_inter t s
    rw [Finset.card_compl, Fintype.card_fin] at hi ho
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

lemma side_le {p q : P} (hp : p ∈ Q) (hq : q ∈ Q) : dist p q ≤ 1 := by
  simp only [Q, mem_prod, mem_Icc] at hp hq
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]
  grind

/- 固定其余样本。若某个补点能得到 k+1 个分离点，去掉它至少还剩 k 个。
   这些点周围的 r 方框互不相交，每个都提供至少 r² 的重抽概率。 -/
lemma slice_lower (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r) (j : Fin (n+1)) (y : Cloud n) :
    slice j (pack (n+1) (k+1) r) y * (k*r^2) ≤ slice j (crowded (n+1) k r j) y := by
  by_cases h : (fill j y ⁻¹' pack (n+1) (k+1) r).Nonempty
  · obtain ⟨w, s, hs, hq, hd⟩ := h
    obtain ⟨a, ha, b, hb, hn⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    have hr1 : r ≤ 1 := by linarith [hd a ha b hb hn, side_le (hq a ha) (hq b hb)]
    let t := s.erase j
    have ht : k ≤ t.card := by
      unfold t
      by_cases hj : j ∈ s
      · rw [Finset.card_erase_of_mem hj]; omega
      · rw [Finset.erase_eq_of_notMem hj]; omega
    let B := fun i => Metric.closedBall (fill j y w i) r
    have hdis : PairwiseDisjoint (↑t : Set (Fin (n+1))) B := by
      intro i hi l hl hne
      refine disjoint_left.mpr ?_
      intro z hzi hzl
      have h1 := Metric.mem_closedBall.mp hzi
      have h2 := Metric.mem_closedBall.mp hzl
      rw [dist_comm] at h1
      exact (hd i (Finset.mem_of_mem_erase hi) l (Finset.mem_of_mem_erase hl) hne).not_ge
        ((dist_triangle _ z _).trans (by linarith))
    have hsub : (⋃ i ∈ t, B i) ⊆ fill j y ⁻¹' crowded (n+1) k r j := by
      intro z hz
      obtain ⟨i, hi, hiz⟩ := mem_iUnion₂.mp hz
      have he : ∀ l ∈ t, fill j y z l = fill j y w l :=
        fun l hl => fill_other (Finset.mem_erase.mp hl).1 y z w
      refine ⟨⟨t, ht, ?_, ?_⟩, i, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
        Finset.mem_univ _⟩, ?_⟩
      · intro l hl
        rw [he l hl]
        exact hq l (Finset.mem_of_mem_erase hl)
      · intro l hl m hm hne
        rw [he l hl, he m hm]
        exact hd l (Finset.mem_of_mem_erase hl) m (Finset.mem_of_mem_erase hm) hne
      · rw [fill_self, he i hi]
        exact hiz
    calc
      _ ≤ 1 * (k*r^2) := mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ ≤ t.card * r^2 := by rw [one_mul]; gcongr
      _ = ∑ _i ∈ t, r^2 := by simp
      _ ≤ ∑ i ∈ t, uniformSquare.real (B i) := by
        exact Finset.sum_le_sum fun i hi =>
          (area_bounds _ _ hr.le).2 (hq i (Finset.mem_of_mem_erase hi)) hr1
      _ = uniformSquare.real (⋃ i ∈ t, B i) :=
        (measureReal_biUnion_finset hdis (fun _ _ => measurableSet_closedBall)
          (fun _ _ => measure_ne_top _ _)).symm
      _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
  · rw [slice, Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty, zero_mul]
    exact measureReal_nonneg

lemma pack_bound (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (hr : 0 < r) :
    (samples (n+1)).real (pack (n+1) (k+1) r) * (n+1 : ℕ) * k * r^2 ≤
      2 * ((n+1 : ℕ) - (k : ℝ)) := by
  let A := pack (n+1) (k+1) r
  let C := crowded (n+1) k r
  let μ := samples (n+1)
  have h (j : Fin (n+1)) : μ.real A * (k*r^2) ≤ μ.real (C j) := by
    obtain ⟨hi, he⟩ := fubini j (pack_meas (n+1) (k+1) r)
    obtain ⟨hi', he'⟩ := fubini j (crowded_meas (n+1) k r j)
    have hh := integral_mono (hi.mul_const (k*r^2)) hi' (slice_lower k hk r hr j)
    rw [integral_mul_const, he, he'] at hh
    exact hh
  obtain ⟨_, hi, he⟩ := mean_count Finset.univ C (crowded_meas _ _ _)
  calc
    _ = ∑ _j : Fin (n+1), μ.real A * (k*r^2) := by
      simp [μ, A]; ring
    _ ≤ ∑ j, μ.real (C j) := Finset.sum_le_sum fun j _ => h j
    _ = ∫ x, count Finset.univ C x ∂μ := he.symm
    _ ≤ _ := by
      simpa using integral_mono hi (integrable_const _)
        (fun x => few_crowded x k (by omega) r hr)

lemma mark_count (m : Finset (Fin (n+1))) (k : ℕ) (hm : k ≤ m.card) (r : ℝ) (hr : 0 < r)
    (A : Set (Cloud (n+1))) (ha : ∀ x ∈ A, (m.card : ℝ) - k ≤ count m (near m (2*r)) x) :
    (samples (n+1)).real A * ((m.card : ℝ)-k) ≤ 16 * m.card^2 * r^2 := by
  let μ := samples (n+1)
  let C := near m (2*r)
  let c := (m.card : ℝ) - k
  have hc : 0 ≤ c := sub_nonneg.mpr (by exact_mod_cast hm)
  let B := {x | c ≤ count m C x}
  obtain ⟨hmeas, hi, he⟩ := mean_count m C (near_meas _ _)
  have hb : MeasurableSet B := measurableSet_le measurable_const hmeas
  calc
    _ ≤ μ.real B * c := mul_le_mul_of_nonneg_right
        (measureReal_mono (show A ⊆ B from fun x hx => ha x hx) (measure_ne_top _ _)) hc
    _ = ∫ x, B.indicator (fun _ => c) x ∂μ := by
      rw [integral_indicator hb, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x, count m C x ∂μ := by
      refine integral_mono ((integrable_const c).indicator hb) hi fun x => ?_
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]; exact hx
      · rw [indicator_of_notMem hx]; unfold count; positivity
    _ = ∑ j ∈ m, μ.real (C j) := he
    _ ≤ ∑ _j ∈ m, m.card * (16*r^2) := Finset.sum_le_sum fun j _ => near_bound m r hr j
    _ = _ := by simp; ring

/- 从欧氏距离平方转到坐标最大距离，后者的球正是坐标方框。 -/
lemma close_of_sq {p q : P} {r : ℝ} (hr : 0 < r) (h : squared p q < r^2) :
    dist p q ≤ r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
  unfold squared at h
  constructor
  · constructor <;> nlinarith [sq_nonneg (p.2-q.2)]
  · constructor <;> nlinarith [sq_nonneg (p.1-q.1)]

lemma far_of_sq {p q : P} {r : ℝ} (h : 8*r^2 < squared p q) : 2*r < dist p q := by
  by_contra! hh
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at hh
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hh
  unfold squared at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]

lemma radius_le (x : Cloud (n+1)) (s : Finset (Fin (n+1))) (j : Fin (n+1)) :
    radiusSq x (insert j s) ≤ radiusSq x s := by
  refine Finset.sup'_le _ _ (fun i hi => ?_)
  refine le_trans ?_ (Finset.le_sup' (nearest x s) hi)
  refine Finset.le_inf' _ _ (fun a ha => ?_)
  exact Finset.inf'_le _ (by simp only [Finset.mem_insert] at ha ⊢; tauto)

lemma prefix_size (x : Cloud (n+1)) (t : ℕ) (s : Finset (Fin (n+1))) (hs : s ∈ prefixes x t) :
    0 ∈ s ∧ s.card ≤ t+1 := by
  induction t generalizing s with
  | zero =>
    simp only [prefixes, mem_singleton_iff] at hs
    simp [hs]
  | succ t ih =>
    rw [prefixes] at hs
    obtain ⟨u, hu, j, _, rfl⟩ := hs
    obtain ⟨h0, hcard⟩ := ih u hu
    exact ⟨Finset.mem_insert_of_mem h0, (Finset.card_insert_le _ _).trans (by omega)⟩

lemma cover (x : Cloud (n+1)) (s : Finset (Fin (n+1))) (h0 : 0 ∈ s) (r : ℝ)
    (hr : 0 < r) (hd : radiusSq x s < r^2) :
    ∀ j, ∃ a ∈ s, dist (x j) (x a) ≤ r := by
  intro j
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty 0 s)
    (fun i => squared (x j) (x i))
  have hj : nearest x s j < r^2 := (Finset.le_sup' (nearest x s) (Finset.mem_univ j)).trans_lt hd
  rw [Finset.insert_eq_of_mem h0] at ha
  exact ⟨a, ha, close_of_sq hr (he ▸ hj : squared (x j) (x a) < r^2)⟩

/- 若下一次的插入距离仍大，连同下一点的整个前缀都是分离集。 -/
lemma separated_next (x : Cloud (n+1)) (r : ℝ) (hr : 0 < r) (t : ℕ)
    (s : Finset (Fin (n+1))) (hs : s ∈ prefixes x t) (hd : 8*r^2 < radiusSq x s)
    (j : Fin (n+1)) (he : nearest x s j = radiusSq x s) :
    (insert j s : Finset _).card = t+1+1 ∧
    ∀ a ∈ insert j s, ∀ b ∈ insert j s, a ≠ b → 2*r < dist (x a) (x b) := by
  suffices prev : s.card = t+1 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2*r < dist (x a) (x b) by
    have hj (a) (ha : a ∈ s) : 2*r < dist (x j) (x a) := by
      apply far_of_sq
      rw [← he] at hd
      exact hd.trans_le (Finset.inf'_le _ (Finset.mem_insert_of_mem ha))
    have hn : j ∉ s := by
      intro h
      have := hj j h
      rw [dist_self] at this
      linarith
    refine ⟨by rw [Finset.card_insert_of_notMem hn, prev.1], ?_⟩
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with hja | ha'
    · subst a
      exact hj b (Finset.mem_of_mem_insert_of_ne hb hne.symm)
    rcases Finset.mem_insert.mp hb with hjb | hb'
    · subst b
      rw [dist_comm]
      exact hj a ha'
    exact prev.2 _ ha' _ hb' hne
  clear he j
  cases t with
  | zero =>
    simp only [prefixes, mem_singleton_iff] at hs
    simp [hs]
  | succ t =>
    rw [prefixes] at hs
    obtain ⟨u, hu, j, he, rfl⟩ := hs
    have hlu := hd.trans_le (radius_le x u j)
    exact separated_next x r hr t u hu hlu j he
termination_by t

lemma lower_tail (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (hr : 0 < r) :
    (samples (n+1)).real {x | ∃ s ∈ prefixes x (k-1), radiusSq x s < r^2} *
      ((n+1 : ℕ) - (k : ℝ)) ≤ (64 : ℝ) * (n+1 : ℕ) * k * r^2 := by
  let A : Set (Cloud (n+1)) := {x | ∃ s ∈ prefixes x (k-1), radiusSq x s < r^2}
  let p := (samples (n+1)).real A
  have estimate (l : ℕ) (hl : k ≤ l) (hl' : l ≤ n+1) :
      p * ((l : ℝ)-k) ≤ 16 * (l : ℝ)^2 * r^2 := by
    obtain ⟨m, _, hm⟩ := Finset.exists_subset_card_eq
      (show l ≤ (Finset.univ : Finset (Fin (n+1))).card by simpa)
    rw [← hm] at hl ⊢
    apply mark_count m k hl r hr A
    rintro x ⟨s, hs, hd⟩
    obtain ⟨h0, hc⟩ := prefix_size x _ s hs
    have hsk : (s.card : ℝ) ≤ k := by exact_mod_cast (show s.card ≤ k by omega)
    exact (sub_le_sub_left hsk _).trans (few_isolated x m s r (cover x s h0 r hr hd))
  by_cases h : n+1 ≤ 2*k
  · refine (estimate (n+1) (by omega) le_rfl).trans ?_
    have hh : ((n+1 : ℕ) : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (n+1))]
  · have he := estimate (2*k) (by omega) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at he
    have hp : p ≤ 64*k*r^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < (k : ℝ) by exact_mod_cast hk)
      linarith
    have hpos : 0 ≤ p := measureReal_nonneg
    calc
      _ ≤ p * (n+1 : ℕ) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hpos
      _ ≤ (64*k*r^2) * (n+1 : ℕ) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by ring

lemma upper_tail (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (hr : 0 < r) :
    (samples (n+1)).real {x | ∃ s ∈ prefixes x (k-1), 8*r^2 < radiusSq x s} *
      (n+1 : ℕ) * (k : ℝ) * r^2 ≤ 2 * ((n+1 : ℕ) - (k : ℝ)) := by
  refine le_trans ?_ (pack_bound k hk hkn r hr)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [all_inside (n+1)] with x hx
  rintro ⟨s, hs, hd⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (nearest x s)
  have hj' : nearest x s j = radiusSq x s := hj.symm
  obtain ⟨hc, hsep⟩ := separated_next x r hr _ s hs hd j hj'
  exact ⟨insert j s, by omega, fun a _ => hx a, hsep⟩

lemma run_exists (x : Cloud (n+1)) (t : ℕ) : (prefixes x t).Nonempty := by
  induction t with
  | zero => exact ⟨{0}, by simp [prefixes]⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (nearest x s)
    rw [prefixes]
    exact ⟨insert j s, s, hs, j, hj.symm, rfl⟩

end GreedySquare

theorem OMA.solution : type_of% @OMA.S_mo_402538_c2.main := by
  intro n k hk hkn
  refine ⟨fun x => GreedySquare.run_exists x (k-1), ?_⟩
  intro r hr
  exact ⟨GreedySquare.lower_tail k hk hkn r hr, GreedySquare.upper_tail k hk hkn r hr⟩
