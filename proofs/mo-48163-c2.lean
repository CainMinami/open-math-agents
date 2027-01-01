import OMAStatements.S_mo_48163_c2

open MeasureTheory Set OMA.S_mo_48163_c2
open scoped ENNReal Real
namespace GridBounds

private abbrev U := Ico (0 : ℝ) 1
private noncomputable abbrev μ : Measure ℝ := volume.restrict U

private instance : IsProbabilityMeasure gridLaw := by
  constructor
  change (μ.prod (μ.prod μ)) univ = 1
  have h : μ univ = 1 := by simp [μ, U, Real.volume_Ico]
  simp [Measure.prod_apply, h]

private lemma interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    μ (Ico a b) = ENNReal.ofReal (b-a) := by
  rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr (Ico_subset_Ico ha hb),
    Real.volume_Ico]

private lemma unitMass : μ U = 1 := by
  rw [interval le_rfl le_rfl]
  simp

private def allIn (n : ℕ) (s : Set Grid) : Set (Fin n → Grid) :=
  {g | ∀ i, g i ∈ s}

private lemma independent (n : ℕ) (s : Set Grid) :
    (Measure.pi fun _ : Fin n => gridLaw) (allIn n s) = gridLaw s ^ n := by
  have h : allIn n s = Set.pi univ (fun _ : Fin n => s) := by
    ext g
    simp [allIn, Set.mem_pi]
  rw [h, Measure.pi_pi]
  simp

private lemma measurableArea (n : ℕ) : Measurable (area (n := n)) := by
  let S : Set ((Fin n → Grid) × (ℝ × ℝ)) := {p | ∀ i, inTile (p.1 i) p.2}
  have hs : MeasurableSet S := by
    unfold S
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    simp only [inTile, ofPred_and]
    apply MeasurableSet.inter
    · apply MeasurableSet.preimage measurableSet_Ico
      fun_prop
    · apply MeasurableSet.preimage measurableSet_Ico
      fun_prop
  exact measurable_measure_prodMk_left (ν := volume) hs

private lemma small {r x c : ℝ} (hx : x ∈ Icc (-r/2) (r/2)) (hc : |c| ≤ 1) :
    -r/2 ≤ c*x ∧ c*x ≤ r/2 := by
  have h := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
  rw [← abs_mul, one_mul] at h
  obtain ⟨hl, hu⟩ := abs_le.mp (h.trans (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩ : |x| ≤ r/2))
  exact ⟨by linarith, hu⟩

private lemma lower (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    (ENNReal.ofReal ((1 - 2*r)^2))^n ≤
      (Measure.pi fun _ : Fin n => gridLaw) {g | ENNReal.ofReal (r^2) ≤ area g} := by
  let J := Ico r (1-r)
  let B := U ×ˢ J ×ˢ J
  have hB : gridLaw B = ENNReal.ofReal ((1 - 2*r)^2) := by
    change (μ.prod (μ.prod μ)) (U ×ˢ J ×ˢ J) = _
    rw [Measure.prod_prod, Measure.prod_prod, unitMass, one_mul]
    unfold J
    rw [interval hr (by linarith), ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - 2*r),
      show 1-r-r = 1-2*r by ring, sq]
  rw [← hB, ← independent]
  apply measure_mono
  intro g hg
  let K := Icc (-r/2) (r/2)
  have hK : volume (K ×ˢ K) = ENNReal.ofReal (r^2) := by
    unfold K
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show r/2 - -r/2 = r by ring, ENNReal.ofReal_pow hr, sq]
  change ENNReal.ofReal (r^2) ≤ area g
  rw [← hK]
  apply measure_mono
  intro x hx i
  have hu : (g i).2.1 ∈ J := (hg i).2.1
  have hv : (g i).2.2 ∈ J := (hg i).2.2
  let a := (g i).1 * (π/2)
  have cx := small hx.1 (Real.abs_cos_le_one a)
  have sy := small hx.2 (Real.abs_sin_le_one a)
  have cy := small hx.2 (Real.abs_cos_le_one a)
  have sx := small hx.1 (Real.abs_sin_le_one a)
  simp only [inTile, mem_Ico]
  dsimp [a] at cx sy cy sx
  constructor
  · constructor <;> linarith [hu.1, hu.2]
  · constructor <;> linarith [hv.1, hv.2]

private abbrev T := Ico (1/3 : ℝ) (2/3)
/- 角度在 π/6 到 π/3 之间时，两个投影系数都至少为 1/2。 -/
private lemma middle {t : ℝ} (ht : t ∈ T) :
    1/2 ≤ Real.cos (t * (π/2)) ∧ 1/2 ≤ Real.sin (t * (π/2)) := by
  have hp := Real.pi_pos
  have hl := mul_le_mul_of_nonneg_right ht.1 hp.le
  have hu := mul_le_mul_of_nonneg_right ht.2.le hp.le
  constructor
  · rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith
  · rw [← Real.sin_pi_div_six]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith

private lemma miss (n : ℕ) {r : ℝ} (hr : 0 ≤ r) {J K : Set ℝ}
    (hj : MeasurableSet J) (hk : MeasurableSet K)
    (hm : μ J * μ K = ENNReal.ofReal r) :
    (Measure.pi fun _ : Fin n => gridLaw) (allIn n (T ×ˢ J ×ˢ K)ᶜ) =
      ENNReal.ofReal (1-r/3) ^ n := by
  have h : gridLaw (T ×ˢ J ×ˢ K) = ENNReal.ofReal (r/3) := by
    change (μ.prod (μ.prod μ)) (T ×ˢ J ×ˢ K) = _
    rw [Measure.prod_prod, Measure.prod_prod, hm]
    unfold T
    rw [interval (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3-1/3)]
    congr 1
    ring
  rw [independent, measure_compl (measurableSet_Ico.prod (hj.prod hk)) (measure_ne_top _ _),
    measure_univ, h, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

private lemma upper (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    (Measure.pi fun _ : Fin n => gridLaw) {g | ENNReal.ofReal (16*r^2) < area g} ≤
      4 * (ENNReal.ofReal (1 - r/3))^n := by
  let H := Ico (1-r) 1
  let L := Ico 0 r
  have hH : μ H = ENNReal.ofReal r := by
    unfold H
    rw [interval (by linarith) le_rfl, show 1-(1-r) = r by ring]
  have hL : μ L = ENNReal.ofReal r := by
    unfold L
    rw [interval le_rfl (by linarith), sub_zero]
  /- A、B、C、D 分别表示第一、三、二、四象限缺少对应的截断边。 -/
  let A := allIn n (T ×ˢ H ×ˢ U)ᶜ
  let B := allIn n (T ×ˢ L ×ˢ U)ᶜ
  let C := allIn n (T ×ˢ U ×ˢ H)ᶜ
  let D := allIn n (T ×ˢ U ×ˢ L)ᶜ
  let P := Measure.pi fun _ : Fin n => gridLaw
  refine le_trans (b := P ((A ∪ B) ∪ (C ∪ D))) (measure_mono ?_) ?_
  · intro g hg
    change ENNReal.ofReal (16*r^2) < area g at hg
    by_contra h
    simp only [A, B, C, D, mem_union, allIn, mem_ofPred_eq, mem_compl_iff,
      not_or, not_forall, not_not] at h
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨c, hc⟩, ⟨d, hd⟩⟩⟩ := h
    let K := Icc (-2*r) (2*r)
    have hK : volume (K ×ˢ K) = ENNReal.ofReal (16*r^2) := by
      unfold K
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2*r - -2*r)]
      congr 1
      ring
    apply hg.not_ge
    rw [← hK]
    apply measure_mono
    intro x hx
    change x.1 ∈ K ∧ x.2 ∈ K
    simp only [K, mem_Icc]
    rcases le_total 0 x.1 with hx1 | hx1 <;> rcases le_total 0 x.2 with hx2 | hx2
    · have hw := (hx a).1.2
      have ht := middle (t := (g a).1) ha.1
      have he := ha.2.1.1
      have h₁ := mul_le_mul_of_nonneg_right ht.1 hx1
      have h₂ := mul_le_mul_of_nonneg_right ht.2 hx2
      constructor <;> constructor <;> linarith only [hr, hx1, hx2, hw, he, h₁, h₂]
    · have hw := (hx d).2.1
      have ht := middle (t := (g d).1) hd.1
      have he := hd.2.2.2
      have h₁ := mul_le_mul_of_nonpos_right ht.1 hx2
      have h₂ := mul_le_mul_of_nonneg_right ht.2 hx1
      constructor <;> constructor <;> linarith only [hr, hx1, hx2, hw, he, h₁, h₂]
    · have hw := (hx c).2.2
      have ht := middle (t := (g c).1) hc.1
      have he := hc.2.2.1
      have h₁ := mul_le_mul_of_nonneg_right ht.1 hx2
      have h₂ := mul_le_mul_of_nonpos_right ht.2 hx1
      constructor <;> constructor <;> linarith only [hr, hx1, hx2, hw, he, h₁, h₂]
    · have hw := (hx b).1.1
      have ht := middle (t := (g b).1) hb.1
      have he := hb.2.1.2
      have h₁ := mul_le_mul_of_nonpos_right ht.1 hx1
      have h₂ := mul_le_mul_of_nonpos_right ht.2 hx2
      constructor <;> constructor <;> linarith only [hr, hx1, hx2, hw, he, h₁, h₂]
  · refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _)
      (measure_union_le _ _)).trans ?_)
    have mA : P A = ENNReal.ofReal (1-r/3) ^ n :=
      miss n hr (J := H) (K := U) measurableSet_Ico measurableSet_Ico (by rw [hH, unitMass, mul_one])
    have mB : P B = ENNReal.ofReal (1-r/3) ^ n :=
      miss n hr (J := L) (K := U) measurableSet_Ico measurableSet_Ico (by rw [hL, unitMass, mul_one])
    have mC : P C = ENNReal.ofReal (1-r/3) ^ n :=
      miss n hr (J := U) (K := H) measurableSet_Ico measurableSet_Ico (by rw [hH, unitMass, one_mul])
    have mD : P D = ENNReal.ofReal (1-r/3) ^ n :=
      miss n hr (J := U) (K := L) measurableSet_Ico measurableSet_Ico (by rw [hL, unitMass, one_mul])
    rw [mA, mB, mC, mD]
    exact le_of_eq (by ring)

end GridBounds

open GridBounds in
theorem OMA.solution : type_of% @OMA.S_mo_48163_c2.main := by
  intro n _
  exact ⟨measurableArea n, fun _ hr hr' => ⟨lower n hr hr', upper n hr hr'⟩⟩
