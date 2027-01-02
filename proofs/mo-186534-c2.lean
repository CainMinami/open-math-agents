import OMAStatements.S_mo_186534_c2

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_186534_c2

namespace CuboidPacking
noncomputable section
open scoped Classical

variable {d : ℕ} {n : ℝ} {A B : Set (Point d)}

lemma boxVol (d : ℕ) (hn : 0 < n) :
    volume (box d n) = ENNReal.ofReal (n ^ d) := by
  simp [box, Real.volume_Icc_pi, ENNReal.ofReal_pow hn.le]

lemma boxPos (d : ℕ) (hn : 0 < n) : volume (box d n) ≠ 0 := by
  rw [boxVol d hn]
  positivity

lemma boxFin (d : ℕ) (hn : 0 < n) : volume (box d n) ≠ ∞ := by
  rw [boxVol d hn]
  exact ENNReal.ofReal_ne_top

lemma blockVol (x : Point d) : volume (blocked x) = 2 ^ d := by
  unfold blocked
  rw [Real.volume_pi_Ioo (a := fun i => x i - 1) (b := fun i => x i + 1)]
  simp [show ∀ a : ℝ, a + 1 - (a - 1) = 2 from fun a => by ring]

lemma blockMeas (x : Point d) : MeasurableSet (blocked x) :=
  (measurableSet_pi (Set.to_countable _)).2 (.inl fun _ _ => measurableSet_Ioo)

/-- 每次接受后，从容器里扣除体积为一的内部。 -/
def unitBox (x : Point d) : Set (Point d) :=
  Set.pi univ (fun i => Ioo (x i) (x i + 1))

lemma unitVol (x : Point d) : volume (unitBox x) = 1 := by
  unfold unitBox
  rw [Real.volume_pi_Ioo (a := x) (b := fun i => x i + 1)]
  simp

def Fits (A B : Set (Point d)) : Prop := ∀ x ∈ A, unitBox x ⊆ B

lemma initialFits (d : ℕ) (n : ℝ) : Fits (box d n) (box d (n + 1)) := by
  intro x hx y hy
  constructor
  · exact fun i => (hx.1 i).trans (hy i (mem_univ _)).1.le
  · exact fun i => (hy i (mem_univ _)).2.le.trans (add_le_add_left (hx.2 i) 1)

lemma nextFits (hf : Fits A B) (x : Point d) :
    Fits (A \ blocked x) (B \ unitBox x) := by
  intro y hy z hz
  refine ⟨hf y hy.1 hz, fun hx => hy.2 ?_⟩
  intro i _
  have h₁ : x i < z i ∧ z i < x i + 1 := hx i (mem_univ _)
  have h₂ : y i < z i ∧ z i < y i + 1 := hz i (mem_univ _)
  exact ⟨by linarith, by linarith⟩

lemma unitSplit (hf : Fits A B) {x : Point d} (hx : x ∈ A) :
    1 + volume (B \ unitBox x) = volume B := by
  have hm : MeasurableSet (unitBox x) :=
    (measurableSet_pi (Set.to_countable _)).2 (.inl fun _ _ => measurableSet_Ioo)
  rw [← unitVol x, measure_add_sdiff hm.nullMeasurableSet, union_eq_self_of_subset_left (hf x hx)]

def trials (n : ℝ) : ℕ → Set (Point d) → ℝ≥0∞
  | 0, _ => 0
  | t + 1, A => (∫⁻ x in box d n, if x ∈ A then 1 + trials n t (A \ blocked x)
                                 else trials n t A) / volume (box d n)

def total (n : ℝ) (A : Set (Point d)) : ℝ≥0∞ := ⨆ t, trials n t A

def step (f : Set (Point d) → ℝ≥0∞) (A : Set (Point d)) (x : Point d) :=
  if x ∈ A then 1 + f (A \ blocked x) else f A

lemma stepMono {f g : Set (Point d) → ℝ≥0∞} (h : f ≤ g) (A : Set (Point d)) :
    step f A ≤ step g A := by
  intro x
  unfold step
  split
  · exact add_le_add_right (h _) _
  · exact h _

lemma trialMono (n : ℝ) : Monotone (trials (d := d) n) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t with
  | zero => intro A; simp [trials]
  | succ t ih =>
    intro A
    conv_lhs => rw [trials]
    conv_rhs => rw [trials]
    exact ENNReal.div_le_div_right (lintegral_mono (stepMono ih A)) _

lemma trialBound (hn : 0 < n) (t : ℕ) (hf : Fits A B) :
    trials n t A ≤ volume B := by
  induction t generalizing A B with
  | zero => simp [trials]
  | succ t ih =>
    rw [trials, ENNReal.div_le_iff (boxPos d hn) (boxFin d hn), ← setLIntegral_const]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      exact (add_le_add_right (ih (nextFits hf x)) 1).trans_eq (unitSplit hf hx)
    · rw [if_neg hx]
      exact ih hf

lemma measurableBlock {α : Type} [MeasurableSpace α] {X Y : α → Point d}
    (hx : Measurable X) (hy : Measurable Y) :
    MeasurableSet {p | Y p ∈ blocked (X p)} := by
  simp only [blocked, mem_pi, mem_univ, forall_const, mem_Ioo, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_lt (((measurable_pi_apply i).comp hx).sub measurable_const)
    ((measurable_pi_apply i).comp hy)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp hy)
      (((measurable_pi_apply i).comp hx).add measurable_const))

lemma trialMeas (n : ℝ) (t : ℕ) {α : Type} [MeasurableSpace α] (S : α → Set (Point d))
    (hs : MeasurableSet {p : α × Point d | p.2 ∈ S p.1}) :
    Measurable (fun a => trials n t (S a)) := by
  induction t generalizing α with
  | zero => simp only [trials]; exact measurable_const
  | succ t ih =>
    simp only [trials]
    apply Measurable.div_const
    apply Measurable.lintegral_prod_right
    apply Measurable.ite hs
    · refine measurable_const.add (ih (fun p : α × Point d => S p.1 \ blocked p.2) ?_)
      exact (hs.preimage ((measurable_fst.fst).prodMk measurable_snd)).diff
        (measurableBlock measurable_fst.snd measurable_snd)
    · exact (ih S hs).comp measurable_fst

lemma stepMeas (n : ℝ) (t : ℕ) (hm : MeasurableSet A) :
    Measurable (step (trials n t) A) := by
  unfold step
  refine Measurable.ite hm (measurable_const.add
    (trialMeas n t (fun x => A \ blocked x) ?_)) measurable_const
  exact (hm.preimage measurable_snd).diff (measurableBlock measurable_fst measurable_snd)

/-- 单调收敛使第一次投放的分解在无限时间仍成立。 -/
lemma balance (hn : 0 < n) (hm : MeasurableSet A) :
    total n A * volume (box d n) = ∫⁻ x in box d n, step (total n) A x := by
  have hmon : Monotone (fun t => trials n t A) := fun _ _ h => trialMono n h A
  have hstep : Monotone (fun t => step (trials n t) A) :=
    fun _ _ h => stepMono (trialMono n h) A
  have heq : step (total n) A = fun x => ⨆ t, step (trials n t) A x := by
    funext x
    by_cases hx : x ∈ A
    · simp only [step, if_pos hx, total, ENNReal.add_iSup]
    · simp only [step, if_neg hx, total]
  rw [heq, lintegral_iSup (fun t => stepMeas n t hm) hstep]
  unfold total
  rw [← hmon.iSup_nat_add 1, ENNReal.iSup_mul]
  apply iSup_congr
  intro t
  rw [trials, ENNReal.div_mul_cancel (boxPos d hn) (boxFin d hn)]
  rfl

lemma splitStep (n : ℝ) (hm : MeasurableSet A) (ha : A ⊆ box d n)
    (f : Set (Point d) → ℝ≥0∞) :
    (∫⁻ x in box d n, step f A x) =
    (∫⁻ x in A, 1 + f (A \ blocked x)) + f A * volume (box d n \ A) := by
  have hc : MeasurableSet (box d n \ A) := measurableSet_Icc.diff hm
  have h := lintegral_union (μ := volume) (f := step f A) hc
    (disjoint_sdiff_right (s := A))
  rw [union_sdiff_cancel ha] at h
  rw [h, ← setLIntegral_const]
  exact congrArg₂ (· + ·)
    (setLIntegral_congr_fun hm (fun x hx => if_pos hx))
    (setLIntegral_congr_fun hc (fun x hx => if_neg hx.2))

lemma totalZero (hm : MeasurableSet A) (ha : A ⊆ box d n)
    (hz : volume A = 0) : total n A = 0 := by
  have hz' : ∀ t, trials n t A = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (∫⁻ x in box d n, step (trials n t) A x) / volume (box d n) = 0
      rw [splitStep n hm ha, Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure, ih]
      simp
  simp [total, hz']

lemma totalBound (hn : 0 < n) (hf : Fits A B) : total n A ≤ volume B :=
  iSup_le fun t => trialBound hn t hf

/-- 消去首次拒绝后返回原状态的项。 -/
lemma acceptEq (hn : 0 < n) (hm : MeasurableSet A) (ha : A ⊆ box d n)
    (hf : Fits A B) (hb : volume B ≠ ∞) (hz : volume A ≠ 0) :
    total n A = (∫⁻ x in A, 1 + total n (A \ blocked x)) / volume A := by
  have he := balance hn hm
  rw [splitStep n hm ha] at he
  have hv : volume A + volume (box d n \ A) = volume (box d n) := by
    rw [measure_add_sdiff hm.nullMeasurableSet, union_eq_self_of_subset_left ha]
  conv_lhs at he => rw [← hv, mul_add]
  have ht := (totalBound hn hf).trans_lt (lt_top_iff_ne_top.mpr hb)
  have hc : volume (box d n \ A) ≠ ∞ :=
    ne_top_of_le_ne_top (boxFin d hn) (measure_mono sdiff_subset)
  have he' := (ENNReal.add_left_inj (ENNReal.mul_ne_top ht.ne hc)).mp he
  rw [← he', ENNReal.mul_div_cancel_right hz
    (ne_top_of_le_ne_top (boxFin d hn) (measure_mono ha))]

/-- 容器剩余体积严格小于 k+1 时，至多还需 k 层积分。每次接受
删除的候选角体积至多为 2^d，这同时给出剩余期望的下界。 -/
lemma finiteFormula (hn : 0 < n) (k : ℕ) (hm : MeasurableSet A) (ha : A ⊆ box d n)
    (hf : Fits A B) (hc : volume B < (k : ℝ≥0∞) + 1) :
    total n A = quadrature k A ∧ volume A / 2 ^ d ≤ total n A := by
  induction k generalizing A B with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hc
    have he : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      rw [← unitSplit hf hx] at hc
      exact (not_lt_of_ge le_self_add) hc
    have hz : volume A = 0 := by simp [he]
    simp [totalZero hm ha hz, hz, quadrature]
  | succ k ih =>
    by_cases hz : volume A = 0
    · rw [totalZero hm ha hz, quadrature, Measure.restrict_eq_zero.mpr hz,
        lintegral_zero_measure, hz]
      simp
    have hb : volume B ≠ ∞ := ne_top_of_lt hc
    have hnext : ∀ x ∈ A, total n (A \ blocked x) = quadrature k (A \ blocked x) ∧
        volume (A \ blocked x) / 2 ^ d ≤ total n (A \ blocked x) := by
      intro x hx
      apply ih (hm.diff (blockMeas x)) (sdiff_subset.trans ha) (nextFits hf x)
      rw [← unitSplit hf hx, Nat.cast_succ, add_comm ((k : ℝ≥0∞) + 1) 1] at hc
      exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp hc
    rw [acceptEq hn hm ha hf hb hz]
    constructor
    · rw [quadrature]
      exact congrArg (· / volume A) (setLIntegral_congr_fun hm
        (fun x hx => congrArg (1 + ·) (hnext x hx).1))
    · have hav := ne_top_of_le_ne_top (boxFin d hn) (measure_mono ha)
      rw [ENNReal.le_div_iff_mul_le (.inl hz) (.inl hav), ← setLIntegral_const]
      apply setLIntegral_mono' hm
      intro x hx
      have hsmall : volume (A \ blocked x) ≤ total n (A \ blocked x) * 2 ^ d :=
        (ENNReal.div_le_iff (by positivity) (ENNReal.pow_ne_top (by norm_num))).mp (hnext x hx).2
      rw [ENNReal.div_le_iff (by positivity) (ENNReal.pow_ne_top (by norm_num)),
        add_mul, one_mul]
      calc
        volume A ≤ volume (blocked x ∪ A) := measure_mono subset_union_right
        _ = 2 ^ d + volume (A \ blocked x) := by
          rw [← measure_add_sdiff (blockMeas x).nullMeasurableSet, blockVol]
        _ ≤ _ := add_le_add_right hsmall _

/-- 分离独立序列的第一个投放点。 -/
def prepend {X : Type} (p : X × (ℕ → X)) : ℕ → X
  | 0 => p.1
  | i + 1 => p.2 i

lemma prependMeas {X : Type} [MeasurableSpace X] :
    Measurable (prepend (X := X)) := by
  apply measurable_pi_lambda
  rintro (_ | i)
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

lemma prependLaw {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map prepend =
      Measure.infinitePi (fun _ : ℕ => μ) := by
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply prependMeas (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  let r := (s.erase 0).image Nat.pred
  have hr (i : ℕ) : i ∈ r ↔ i + 1 ∈ s := by
    simp only [r, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨j, ⟨hj, h⟩, e⟩
      subst i
      exact (Nat.succ_pred_eq_of_ne_zero hj).symm ▸ h
    · exact fun h => ⟨i + 1, ⟨by omega, h⟩, rfl⟩
  have hpre : prepend ⁻¹' ((↑s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else univ) ×ˢ ((↑r : Set ℕ).pi (fun i => t (i + 1))) := by
    ext p
    constructor
    · intro hp
      refine ⟨?_, fun i hi => hp (i + 1) ((hr i).mp hi)⟩
      split
      · exact hp 0 ‹0 ∈ s›
      · exact mem_univ _
    · rintro ⟨h0, hs⟩ (_ | i) hi
      · change 0 ∈ s at hi
        rw [if_pos hi] at h0
        exact h0
      · exact hs i ((hr i).mpr hi)
  have he : ∏ i ∈ r, μ (t (i + 1)) = ∏ i ∈ s.erase 0, μ (t i) := by
    refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      exact Finset.mem_erase.mpr ⟨by omega, (hr i).mp hi⟩
    · intros; omega
    · rintro (_ | i) hi
      · simp at hi
      · exact ⟨i, (hr i).mpr (Finset.mem_erase.mp hi).2, rfl⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht (i + 1)), he]
  by_cases h : 0 ∈ s
  · rw [if_pos h]
    exact Finset.mul_prod_erase s (fun i => μ (t i)) h
  · rw [if_neg h, measure_univ, one_mul, Finset.erase_eq_of_notMem h]

lemma acceptedParam (t : ℕ) {α : Type} [MeasurableSpace α]
    (S : α → Set (Point d)) (hs : MeasurableSet {p : α × Point d | p.2 ∈ S p.1})
    (w : α → ℕ → Point d) (hw : Measurable w) :
    Measurable fun a => accepted t (S a) (w a) := by
  induction t generalizing S w with
  | zero => simp only [accepted]; exact measurable_const
  | succ t ih =>
    have h0 : Measurable (fun a => w a 0) := (measurable_pi_apply 0).comp hw
    have htail : Measurable (fun a i => w a (i+1)) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply (i+1)).comp hw)
    simp only [accepted]
    refine Measurable.ite (hs.preimage (measurable_id.prodMk h0))
      (measurable_const.add (ih (fun a => S a \ blocked (w a 0)) ?_ _ htail))
      (ih S hs _ htail)
    exact hs.diff (measurableBlock (h0.comp measurable_fst) measurable_snd)

lemma acceptedMeas (t : ℕ) (hm : MeasurableSet A) : Measurable (accepted t A) :=
  acceptedParam t (fun _ => A) (hm.preimage measurable_snd) id measurable_id

lemma acceptedMono (A : Set (Point d)) : Monotone (fun t => accepted t A) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing A with
  | zero => intro ω; simp [accepted]
  | succ t ih =>
    intro ω
    conv_lhs => rw [accepted]
    conv_rhs => rw [accepted]
    split
    · exact add_le_add_right (ih _ _) _
    · exact ih _ _

lemma probBox (d : ℕ) (hn : 0 < n) : IsProbabilityMeasure (uniformBox d n) := by
  constructor
  rw [uniformBox, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (boxPos d hn) (boxFin d hn)]

/-- 对无限乘积测度作第一次投放的条件分解。 -/
lemma finiteMean (hn : 0 < n) (t : ℕ) (hm : MeasurableSet A) :
    (∫⁻ ω, accepted t A ω ∂Measure.infinitePi (fun _ : ℕ => uniformBox d n)) =
      trials n t A := by
  let _ := probBox d hn
  induction t generalizing A with
  | zero => simp [accepted, trials]
  | succ t ih =>
    rw [← prependLaw (uniformBox d n), lintegral_map (acceptedMeas (t+1) hm) prependMeas,
      lintegral_prod (fun a => accepted (t+1) A (prepend a))
        ((acceptedMeas (t+1) hm).comp prependMeas).aemeasurable]
    have hinner (x : Point d) :
        (∫⁻ ω, accepted (t+1) A (prepend (x, ω))
          ∂Measure.infinitePi (fun _ : ℕ => uniformBox d n)) = step (trials n t) A x := by
      change (∫⁻ ω, if x ∈ A then 1 + accepted t (A \ blocked x) ω else accepted t A ω
        ∂Measure.infinitePi (fun _ : ℕ => uniformBox d n)) = step (trials n t) A x
      by_cases hx : x ∈ A
      · simp only [if_pos hx, step]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          ih (hm.diff (blockMeas x))]
      · simp only [if_neg hx, step]
        exact ih hm
    simp_rw [hinner]
    rw [uniformBox, lintegral_smul_measure, smul_eq_mul, mul_comm, trials, div_eq_mul_inv]
    rfl

lemma expectedEq (d : ℕ) (hn : 0 < n) : expected d n = total n (box d n) := by
  unfold expected total
  rw [lintegral_iSup (fun t => acceptedMeas t (show MeasurableSet (box d n) from
    measurableSet_Icc)) (acceptedMono _)]
  exact iSup_congr fun t => finiteMean hn t measurableSet_Icc

lemma answer (d : ℕ) (hn : 0 < n) :
    expected d n = quadrature ⌊(n + 1) ^ d⌋₊ (box d n) ∧
    ENNReal.ofReal (n ^ d) / 2 ^ d ≤ expected d n ∧
    expected d n ≤ ENNReal.ofReal ((n + 1) ^ d) := by
  have hn' : 0 < n + 1 := by linarith
  have hc : volume (box d (n+1)) < (⌊(n+1)^d⌋₊ : ℝ≥0∞) + 1 := by
    have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Nat.lt_floor_add_one ((n+1)^d))
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at h
    rwa [boxVol d hn']
  have h := finiteFormula hn _ measurableSet_Icc (Subset.refl _) (initialFits d n) hc
  rw [expectedEq d hn, ← boxVol d hn, ← boxVol d hn']
  exact ⟨h.1, h.2, totalBound hn (initialFits d n)⟩

end
end CuboidPacking

open CuboidPacking Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_186534_c2.main := by
  intro d _
  refine ⟨fun _ hn => answer d hn, ?_, ?_⟩
  · apply isBigO_iff.mpr
    refine ⟨2 ^ d, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    have hp : 0 < n := by linarith
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (answer d hp).2.2
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (by positivity),
      ← mul_pow]
    exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · apply isBigO_iff.mpr
    refine ⟨2 ^ d, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    have h := answer d hn
    have hb := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2.2) h.2.1
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] at hb
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ENNReal.toReal_nonneg,
      mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hb
