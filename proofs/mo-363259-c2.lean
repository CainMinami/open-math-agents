import OMAStatements.S_mo_363259_c2

/-!
Start with the t-ball A at zero and keep the reachable part of D, the R-ball.
Each new summand z contributes the points y of D outside A with y - z in A.
If a, u, c are the masses of A, D and the (1-R)-ball, Fubini gives
u E[gain] ≥ c a (u-a). Since the gain is at most a, the expected ratio
(uncovered mass)/(covered mass) contracts by a factor at most 1-c/2.
The block induction uses this estimate with denominators cleared.
-/

open MeasureTheory Metric Set OMA.S_mo_363259_c2
noncomputable section
namespace SubsetCover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (V : Measure E) [Measure.IsAddHaarMeasure V]

local instance proper : ProperSpace E := FiniteDimensional.proper_real E

def U := ProbabilityTheory.cond V (closedBall 0 1)

local instance uniformProb : IsProbabilityMeasure (U V) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos V 0 zero_lt_one).ne' measure_closedBall_lt_top.ne

abbrev law (n : ℕ) := Measure.pi fun _ : Fin n => U V

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure V] in
lemma mass {A : Set E} (h : A ⊆ closedBall 0 1) :
    U V A = (V (closedBall 0 1))⁻¹ * V A := by
  rw [U, ProbabilityTheory.cond_apply measurableSet_closedBall, inter_eq_self_of_subset_right h]

lemma ballMass {x : E} {s : ℝ} (hs : 0 ≤ s) (h : closedBall x s ⊆ closedBall 0 1) :
    (U V).real (closedBall x s) = s ^ Module.finrank ℝ E := by
  have h0 : 0 < V.real (closedBall 0 1) := ENNReal.toReal_pos
    (measure_closedBall_pos V 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  rw [measureReal_def, mass V h, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, V.addHaar_real_closedBall' x hs]
  field_simp

def moves (A Y : Set E) : Set (E × E) := {p | p.2 ∈ Y ∧ p.2 - p.1 ∈ A}

lemma moves_mble {A Y : Set E} (ha : MeasurableSet A) (hy : MeasurableSet Y) :
    MeasurableSet (moves A Y) :=
  (measurable_snd hy).inter ((measurable_snd.sub measurable_fst) ha)

lemma moveMass {A Y : Set E} (ha : MeasurableSet A) (hy : MeasurableSet Y)
    (hA : A ⊆ closedBall 0 1)
    (hclose : ∀ a ∈ A, ∀ y ∈ Y, ‖y - a‖ ≤ 1) :
    ((U V).prod (U V)).real (moves A Y) = (U V).real A * (U V).real Y := by
  rw [← measureReal_prod_prod, measureReal_def, measureReal_def,
    Measure.prod_apply_symm (moves_mble ha hy), Measure.prod_apply_symm (ha.prod hy)]
  congr 1
  apply lintegral_congr
  intro y
  by_cases h : y ∈ Y
  · have sub : (fun z => y - z) ⁻¹' A ⊆ closedBall 0 1 := by
      intro z hz
      simpa using hclose (y - z) hz y h
    have he := (V.measurePreserving_sub_left y).measure_preimage ha.nullMeasurableSet
    simp only [moves, preimage_ofPred_eq, h, true_and]
    change U V ((fun z => y - z) ⁻¹' A) = U V {z | (z,y) ∈ A ×ˢ Y}
    simp only [mem_prod, h, and_true, ofPred_mem_eq]
    rw [mass V sub, mass V hA, he]
  · simp [moves, Set.preimage, h]

lemma moveLe {A Y : Set E} (hA : A ⊆ closedBall 0 1) (z : E) :
    (U V).real (Prod.mk z ⁻¹' moves A Y) ≤ (U V).real A := by
  apply measureReal_mono (show Prod.mk z ⁻¹' moves A Y ⊆ (fun y => -z + y) ⁻¹' A from
    fun y hy => by simpa [sub_eq_neg_add] using (show y - z ∈ A from hy.2)) |>.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [U, ProbabilityTheory.cond_apply measurableSet_closedBall,
      ProbabilityTheory.cond_apply measurableSet_closedBall, inter_eq_self_of_subset_right hA]
  exact mul_le_mul_of_nonneg_left ((measure_mono inter_subset_right).trans_eq
    (measure_preimage_add V (-z) A)) (by positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure V] in
lemma sectionIntegral {F : Type} [MeasurableSpace F] (μ : Measure F) [IsFiniteMeasure μ]
    {B : Set (E × F)} (hb : MeasurableSet B) :
    (∫ x, μ.real (Prod.mk x ⁻¹' B) ∂U V) = ((U V).prod μ).real B := by
  simp only [measureReal_def]
  rw [Measure.prod_apply hb, integral_toReal (measurable_measure_prodMk_left hb).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]

def join {n : ℕ} (p : E × (Fin n → E)) : Fin (n+1) → E :=
  Fin.cons p.1 p.2

omit [BorelSpace E] in
lemma splitLaw (n : ℕ) : MeasurePreserving join ((U V).prod (law V n)) (law V (n+1)) := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => E)
    (fun _ => U V) 0).symm (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0)
  convert h using 1
  funext p
  change Fin.cons p.1 p.2 = Fin.insertNth (α := fun _ => E) 0 p.1 p.2
  simp

lemma measurableGood {n : ℕ} (k : ℕ) (r ε : ℝ) :
    MeasurableSet {z : Fin n → E | covers k r ε z} := by
  classical
  suffices IsClosed {z : Fin n → E | covers k r ε z} from this.measurableSet
  simp only [covers, ofPred_forall, ofPred_exists]
  refine isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_iUnion_of_finite fun S => ?_
  by_cases h : 1 ≤ S.card ∧ S.card ≤ k
  · simp only [h.1, h.2, true_and]
    exact isClosed_le (by fun_prop) continuous_const
  · simp only [← and_assoc, h, false_and, ofPred_false, isClosed_empty]


lemma meanStep {n : ℕ} {B : Set (Fin (n+1) → E)} (hb : MeasurableSet B)
    {M : Set (E × E)} (hm : MeasurableSet M) (α β γ : ℝ)
    (step : ∀ z : E, α * (law V n).real (Prod.mk z ⁻¹' (join ⁻¹' B)) +
      β * (U V).real (Prod.mk z ⁻¹' M) ≤ γ) :
    α * (law V (n+1)).real B + β * ((U V).prod (U V)).real M ≤ γ := by
  have hj := (splitLaw V n).measurable hb
  have h := integral_mono
    (((Measure.integrable_measure_prodMk_left hj
      (measure_ne_top ((U V).prod (law V n)) _)).const_mul α).add
      ((Measure.integrable_measure_prodMk_left hm
        (measure_ne_top ((U V).prod (U V)) _)).const_mul β))
    (integrable_const γ) step
  simp only [Pi.add_apply] at h
  rw [integral_add ((Measure.integrable_measure_prodMk_left hj
      (measure_ne_top ((U V).prod (law V n)) _)).const_mul α)
      ((Measure.integrable_measure_prodMk_left hm
        (measure_ne_top ((U V).prod (U V)) _)).const_mul β),
    integral_const_mul, integral_const_mul, sectionIntegral V _ hj, sectionIntegral V _ hm,
    (splitLaw V n).measureReal_preimage hb.nullMeasurableSet, integral_const, probReal_univ,
    one_smul] at h
  exact h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma distSum {x y : E} {r s : ℝ} (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 s)
    (hrs : r + s ≤ 1) : ‖y - x‖ ≤ 1 := by
  simp only [mem_closedBall, dist_zero_right] at hx hy
  exact (norm_sub_le _ _).trans (by linarith)

-- Every point of the inner ball C can communicate with all of D in one step.
lemma growth {R : ℝ} (hr : 1/2 ≤ R) (hr' : R < 1)
    {A : Set E} (ha : MeasurableSet A) (hA : A ⊆ closedBall 0 R) :
    let D := closedBall (0 : E) R
    let C := closedBall (0 : E) (1-R)
    (U V).real C * (U V).real A * ((U V).real D - (U V).real A) ≤
      (U V).real D * ((U V).prod (U V)).real (moves A (D \ A)) := by
  intro D C
  have hC : C ⊆ D := closedBall_subset_closedBall (by linarith)
  have hD : D ⊆ closedBall 0 1 := closedBall_subset_closedBall hr'.le
  have h₁ := moveMass V ha (measurableSet_closedBall.diff ha :
      MeasurableSet (C \ A)) (hA.trans hD)
    (fun _ hx _ hy => distSum (hA hx) hy.1 (by linarith))
  have h₂ := moveMass V (measurableSet_closedBall.inter ha : MeasurableSet (C ∩ A))
    (measurableSet_closedBall.diff ha : MeasurableSet (D \ A))
    (inter_subset_right.trans (hA.trans hD))
    (fun _ hx _ hy => distSum hx.1 hy.1 (by linarith))
  have a : (U V).real A * (U V).real (C \ A) ≤
      ((U V).prod (U V)).real (moves A (D \ A)) :=
    h₁ ▸ measureReal_mono (fun _ h => ⟨⟨hC h.1.1, h.1.2⟩, h.2⟩ :
      moves A (C \ A) ⊆ moves A (D \ A))
  have b : (U V).real (C ∩ A) * (U V).real (D \ A) ≤
      ((U V).prod (U V)).real (moves A (D \ A)) :=
    h₂ ▸ measureReal_mono (fun _ h => ⟨h.1, h.2.2⟩ :
      moves (C ∩ A) (D \ A) ⊆ moves A (D \ A))
  rw [← measureReal_sdiff hA ha, ← measureReal_sdiff_add_inter (s := C) ha]
  have e := measureReal_sdiff (μ := U V) hA ha
  linarith only [mul_le_mul_of_nonneg_right a
    (measureReal_nonneg (μ := U V) (s := D \ A)),
    mul_le_mul_of_nonneg_right b (measureReal_nonneg (μ := U V) (s := A)),
    congrArg (fun v => v * ((U V).prod (U V)).real (moves A (D \ A))) e]


-- The same hole must survive all admissible translations, including the empty one.
def Miss {n : ℕ} (z : Fin n → E) (j : ℕ) (A D : Set E) (d : ℝ) : Prop :=
  ∃ W : Set E, W ⊆ D ∧ d ≤ (U V).real W ∧
    ∀ y ∈ W, ∀ S : Finset (Fin n), S.card ≤ j → y - ∑ i ∈ S, z i ∉ A

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tailBad {n k : ℕ} {r ε : ℝ} {z : E} {w : Fin n → E}
    (h : ¬ covers k r ε (join (z,w))) : ¬ covers k r ε w := by
  intro hw
  apply h
  intro x hx
  obtain ⟨S, h1, h2, h3⟩ := hw x hx
  exact ⟨S.map (Fin.succEmb n), by simpa using h1, by simpa using h2,
    by simpa [Finset.sum_map, join] using h3⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure V] in
lemma tailMiss {n j : ℕ} {A D : Set E} {z : E} {w : Fin n → E} {d : ℝ}
    (h : Miss V (join (z,w)) (j+1) A D d) :
    Miss V w j (A ∪ (Prod.mk z ⁻¹' moves A (D \ A))) D d := by
  obtain ⟨W, hw, hd, hf⟩ := h
  refine ⟨W, hw, hd, fun y hy S hs => ?_⟩
  let T := S.map (Fin.succEmb n)
  have st : ∑ i ∈ T, join (z,w) i = ∑ i ∈ S, w i := by simp [T, Finset.sum_map, join]
  rintro (ha | ha)
  · exact hf y hy T (by simp [T]; omega) (by rwa [st])
  · have ht : (0 : Fin (n+1)) ∉ T := by simp [T]
    apply hf y hy (insert 0 T) (by rw [Finset.card_insert_of_notMem ht]; simpa [T])
    rw [Finset.sum_insert ht, st]
    have hh : (y - ∑ i ∈ S, w i) - z ∈ A := ha.2
    rw [show join (z,w) 0 = z by simp [join], add_comm, ← sub_sub]
    exact hh

lemma linearStep {a g u H p d : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hg' : g ≤ a)
    (hu : a+g ≤ u) (hH : 0 ≤ H)
    (h : d * (a+g) * p ≤ H * (u - (a+g))) :
    (2*a*(d*a)) * p + (H*u) * g ≤ 2*a*H*(u-a) := by
  apply le_of_mul_le_mul_left _ (show 0 < a+g by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a*a by positivity),
    show 0 ≤ H*u*g*(a-g) by
      have : 0 ≤ u := by linarith
      exact mul_nonneg (by positivity) (by linarith)]

lemma linearFinish {a G u H p d c : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hg : c*a*(u-a) ≤ u*G)
    (h : (2*a*(d*a))*p + H*u*G ≤ 2*a*H*(u-a)) :
    d*a*p ≤ H*(1-c/2)*(u-a) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left hg hH]


abbrev bad (n k : ℕ) (r ε : ℝ) := {z : Fin n → E | covers k r ε z}ᶜ

-- We integrate only affine upper estimates for the conditional probability.
-- This avoids any measurability requirement on a choice of a missing ball.
lemma block {R r ε d b : ℝ} {k : ℕ} (hr : 1/2 ≤ R) (hr' : R < 1)
    (hd : 0 < d) (hb : 0 ≤ b) {n j : ℕ} (hj : j ≤ n)
    (ht : (law V (n-j)).real (bad (n-j) k r ε) ≤ b)
    {A : Set E} (ha : MeasurableSet A) (hA : A ⊆ closedBall 0 R) (hp : 0 < (U V).real A)
    {B : Set (Fin n → E)} (hm : MeasurableSet B) (hB : B ⊆ bad n k r ε)
    (hw : ∀ z ∈ B, Miss V z j A (closedBall 0 R) d) :
    d * (U V).real A * (law V n).real B ≤
      b * (1 - (U V).real (closedBall 0 (1-R))/2)^j *
        ((U V).real (closedBall 0 R) - (U V).real A) := by
  let D := closedBall (0 : E) R
  let C := closedBall (0 : E) (1-R)
  have hq : 0 ≤ 1 - (U V).real C / 2 := by
    linarith [show (U V).real C ≤ 1 from measureReal_le_one]
  induction j generalizing n A with
  | zero =>
    rw [pow_zero, mul_one]
    simp only [Nat.sub_zero] at ht
    have hs := measureReal_mono (μ := U V) hA
    rcases B.eq_empty_or_nonempty with h | ⟨z,hz⟩
    · rw [h, measureReal_empty, mul_zero]
      exact mul_nonneg hb (sub_nonneg.mpr hs)
    obtain ⟨W,hW,hW',hf⟩ := hw z hz
    have hsub : W ⊆ D \ A := fun y hy => ⟨hW hy, by simpa using hf y hy ∅ (by simp)⟩
    have dl := hW'.trans (measureReal_mono hsub)
    rw [measureReal_sdiff hA ha] at dl
    have pl := (measureReal_mono hB).trans ht
    rw [mul_comm b]
    exact mul_le_mul ((mul_le_of_le_one_right hd.le measureReal_le_one).trans dl) pl
      measureReal_nonneg (hd.le.trans dl)
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub] at ht
      rw [pow_succ, ← mul_assoc]
      have hH : 0 ≤ b * (1 - (U V).real C / 2)^j := by positivity
      refine linearFinish hp hH (growth V hr hr' ha hA) ?_
      have hM := moves_mble ha (measurableSet_closedBall.diff ha : MeasurableSet (D \ A))
      refine meanStep V hm hM _ _ _ fun z => ?_
      let G := Prod.mk z ⁻¹' moves A (D \ A)
      have mg : MeasurableSet G := measurable_prodMk_left hM
      have gs : G ⊆ D \ A := fun _ h => h.1
      have ds : A ∪ G ⊆ D := union_subset hA (gs.trans sdiff_subset)
      have he : (U V).real (A ∪ G) = (U V).real A + (U V).real G :=
        measureReal_union (disjoint_left.mpr fun _ ha' hg => (gs hg).2 ha') mg
      have hv := ih (n := n) (Nat.le_of_succ_le_succ hj) ht (ha.union mg) ds
        (hp.trans_le (measureReal_mono subset_union_left))
        (measurable_prodMk_left ((splitLaw V n).measurable hm))
        (fun w hw' => tailBad (hB hw')) (fun w hw' => tailMiss V (hw _ hw'))
      rw [he] at hv
      exact linearStep hp measureReal_nonneg
        (moveLe V (hA.trans (closedBall_subset_closedBall hr'.le)) z)
        (he ▸ measureReal_mono ds) hH hv


lemma singles {R t : ℝ} (hs : t + R ≤ 1) (ht : t ≤ 1)
    {n : ℕ} {B : Set (Fin n → E)} (hb : MeasurableSet B) {Y : Set E}
    (hy : MeasurableSet Y) (hY : Y ⊆ closedBall 0 R)
    (hw : ∀ z ∈ B, Miss V z 1 (closedBall 0 t) Y ((U V).real (closedBall 0 t))) :
    (U V).real (closedBall 0 t) * (law V n).real B ≤
      (1 - (U V).real (closedBall 0 t))^n * (U V).real Y := by
  let A := closedBall (0 : E) t
  have hq : 0 ≤ 1 - (U V).real A := sub_nonneg.mpr measureReal_le_one
  induction n generalizing Y with
  | zero =>
    rw [pow_zero, one_mul]
    rcases B.eq_empty_or_nonempty with h | ⟨z,hz⟩
    · rw [h, measureReal_empty, mul_zero]
      exact measureReal_nonneg
    obtain ⟨W,hW,hW',-⟩ := hw z hz
    exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
      (hW'.trans (measureReal_mono hW))
  | succ n ih =>
    have hm := moves_mble (measurableSet_closedBall : MeasurableSet A) hy
    have h := meanStep V hb hm ((U V).real A) ((1-(U V).real A)^n)
      ((1-(U V).real A)^n * (U V).real Y) (by
        intro z
        let G := Prod.mk z ⁻¹' moves A Y
        have mg : MeasurableSet G := measurable_prodMk_left hm
        have gs : G ⊆ Y := fun _ h => h.1
        have hc := ih (measurable_prodMk_left ((splitLaw V n).measurable hb))
          (hy.diff mg) (sdiff_subset.trans hY) (by
            intro w hw'
            obtain ⟨W,hW,hW',hf⟩ := hw (join (z,w)) hw'
            refine ⟨W, ?_, hW', ?_⟩
            · intro y hy'
              refine ⟨hW hy', fun hg => ?_⟩
              apply hf y hy' {0} (by simp)
              simpa [join, A] using (show y - z ∈ A from hg.2)
            · intro y hy' S hS
              simpa [Finset.sum_map, join] using
                hf y hy' (S.map (Fin.succEmb n)) (by simpa using hS))
        rw [measureReal_sdiff gs mg] at hc
        exact (add_le_add_left hc _).trans_eq (by dsimp [A, G]; ring))
    rw [moveMass V measurableSet_closedBall hy (closedBall_subset_closedBall ht)
      (fun _ hx _ hy' => distSum hx (hY hy') hs)] at h
    rw [pow_succ]
    dsimp [A] at h
    linarith only [h]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma innerBall {x : E} {t R : ℝ} (hx : ‖x‖ ≤ R) (hR : 0 < R)
    (ht : 0 < t) (ht' : 2*t ≤ R) :
    ∃ u : E, closedBall u (2*t) ⊆ closedBall (0 : E) R ∧ ‖u - x‖ ≤ 2*t := by
  let a := (2*t)/R
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one hR).mpr ht'
  have he : a*R = 2*t := div_mul_cancel₀ _ hR.ne'
  refine ⟨(1-a) • x, ?_, ?_⟩
  · intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall, dist_zero_right]
    have hn := norm_add_le (y - (1-a) • x) ((1-a) • x)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha')] at hn
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha')]
  · rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hx ha).trans_eq he

-- Remove the seed ball from the witness. This excludes the empty sum even at x = 0.
lemma hole [Nontrivial E] {n k j : ℕ} {r R ε t : ℝ} (hr : r ≤ R) (hR : 0 < R)
    (hR' : R ≤ 1) (ht : 0 < t) (htR : 2*t ≤ R) (he : 5*t ≤ ε)
    (hj : j ≤ k) {z : Fin n → E} (hz : z ∈ bad n k r ε) :
    Miss V z j (closedBall 0 t) (closedBall 0 R) ((U V).real (closedBall 0 t)) := by
  change ¬ covers k r ε z at hz
  unfold covers at hz
  push Not at hz
  obtain ⟨x,hx,hf⟩ := hz
  obtain ⟨u,hu,hu'⟩ := innerBall (hx.trans hr) hR ht htR
  refine ⟨closedBall u (2*t) \ closedBall 0 t, sdiff_subset.trans hu, ?_, ?_⟩
  · have h := le_measureReal_sdiff (μ := U V) (s₁ := closedBall u (2*t))
        (s₂ := closedBall 0 t)
    have h2 : (2:ℝ) ≤ 2 ^ Module.finrank ℝ E :=
      le_self_pow₀ (by norm_num) Module.finrank_pos.ne'
    have hbig : 2 * (U V).real (closedBall 0 t) ≤ (U V).real (closedBall u (2*t)) := by
      rw [ballMass V ht.le (closedBall_subset_closedBall (by linarith)),
        ballMass V (by positivity) (hu.trans (closedBall_subset_closedBall hR')), mul_pow]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  · intro y hy S hs hm
    by_cases h : S = ∅
    · exact hy.2 (by simpa [h] using hm)
    have hn := hf S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)) (hs.trans hj)
    rw [mem_closedBall, dist_zero_right, norm_sub_rev] at hm
    have hy' := hy.1
    rw [mem_closedBall, dist_eq_norm] at hy'
    linarith [norm_sub_le_norm_sub_add_norm_sub (∑ i ∈ S, z i) y x,
      norm_sub_le_norm_sub_add_norm_sub y u x]


lemma blocks [Nontrivial E] {n k : ℕ} {r R ε t : ℝ} (hr : r ≤ R) (hR : 1/2 ≤ R)
    (hR' : R < 1) (ht : 0 < t) (htR : 2*t ≤ R) (he : 5*t ≤ ε) (hk : 1 ≤ k) :
    (law V n).real (bad n k r ε) ≤
      ((1 - (U V).real (closedBall 0 (1-R))/2)^k /
        ((U V).real (closedBall 0 t))^2)^(n/k) := by
  let A := closedBall (0 : E) t
  let d := (U V).real A
  let q := 1 - (U V).real (closedBall 0 (1-R))/2
  have hd : 0 < d := by
    unfold d A
    rw [ballMass V ht.le (closedBall_subset_closedBall (by linarith))]
    positivity
  have hq : 0 ≤ q := by
    unfold q
    linarith [show (U V).real (closedBall 0 (1-R)) ≤ 1 from measureReal_le_one]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : k ≤ n
    · have hi := ih (n-k) (by omega)
      let b := (q^k / d^2)^((n-k)/k)
      have hb : 0 ≤ b := by unfold b; positivity
      have hm : MeasurableSet (bad (E := E) n k r ε) := (measurableGood k r ε).compl
      have hs : A ⊆ closedBall (0 : E) R := closedBall_subset_closedBall (by linarith)
      have h := block V hR hR' hd hb hn hi measurableSet_closedBall hs hd hm
        (Subset.rfl) (fun z hz => hole V hr (by linarith) hR'.le ht htR he le_rfl hz)
      rw [Nat.div_eq_sub_div hk hn, pow_succ]
      change _ ≤ b * (q^k / d^2)
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < d^2), mul_comm, pow_two]
      exact h.trans (mul_le_of_le_one_right (mul_nonneg hb (pow_nonneg hq k))
        (sub_le_self _ hd.le |>.trans measureReal_le_one))
    · rw [Nat.div_eq_of_lt (by omega : n < k), pow_zero]
      exact measureReal_le_one

end SubsetCover

open SubsetCover

theorem OMA.solution : type_of% @OMA.S_mo_363259_c2.main := by
  intro E _ _ _ _ _ _ V _ n k r ε _ hk _ _ hr _
  letI := uniformProb V
  unfold lowerBound
  let R := max r (1/2)
  let t := min (ε/5) ((1-R)/2)
  change (if 0 < ε then _ else _) ≤ (law V n).real {z | covers k r ε z}
  split_ifs with hε
  · have hR := le_max_right r (1/2 : ℝ)
    have hR' : R < 1 := max_lt hr (by norm_num)
    have hr' : r ≤ R := le_max_left _ _
    have ht : 0 < t := lt_min (by positivity) (by linarith)
    have ht' : t ≤ (1-R)/2 := min_le_right _ _
    have he : 5*t ≤ ε := by linarith [show t ≤ ε/5 from min_le_left _ _]
    have htR : 2*t ≤ R := by change 1/2 ≤ R at hR; linarith
    have hR0 : 0 < R := by linarith
    have hm : MeasurableSet (bad (E := E) n k r ε) := (measurableGood k r ε).compl
    have hd := ballMass V (x := 0) ht.le (closedBall_subset_closedBall (by linarith))
    have hc := ballMass V (x := 0) (show 0 ≤ 1-R by linarith)
      (closedBall_subset_closedBall (by linarith))
    have h₁ := singles V (R := R) (t := t) (by linarith) (by linarith) hm
      measurableSet_closedBall (Subset.rfl : closedBall (0 : E) R ⊆ _)
      (fun _ hz => hole V hr' hR0 hR'.le ht htR he hk hz)
    have h₂ := blocks V (n := n) hr' hR hR' ht htR he hk
    have hq : 0 ≤ 1 - (U V).real (closedBall 0 t) := sub_nonneg.mpr measureReal_le_one
    have hs := h₁.trans (mul_le_of_le_one_right (pow_nonneg hq n) measureReal_le_one)
    rw [hd, mul_comm] at hs
    rw [hd, hc] at h₂
    have h := le_min ((le_div_iff₀ (by positivity : 0 < t ^ Module.finrank ℝ E)).mpr hs) h₂
    rw [bad, probReal_compl_eq_one_sub (measurableGood k r ε)] at h
    exact max_le measureReal_nonneg (sub_le_comm.mp h)
  · exact measureReal_nonneg

