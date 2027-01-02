import OMAReductions.R_oeis_a222070_R1
import Mathlib

open OMA.S_oeis_a222070 MeasureTheory Filter Metric Set
open scoped Topology ENNReal
noncomputable section
namespace ESixBound

abbrev E := EuclideanSpace ℝ (Fin 6)
/- The volume scaling and limsup comparison adapt the fleet proof of A379732.R1.H2. -/
noncomputable def V (r : ℝ) := volume.real (ball (0 : E) r)

lemma pos {r : ℝ} (hr : 0 < r) : 0 < V r :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_ne_top

lemma scale {r : ℝ} (hr : 0 ≤ r) :
    V r = r ^ Module.finrank ℝ E * V 1 := by
  unfold V Measure.real
  rw [Measure.addHaar_ball volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

lemma shift (c : ℝ) : Tendsto (fun r => V (r+c) / V r) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => 1 + c/r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  have hp := h.pow (Module.finrank ℝ E)
  rw [one_pow] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-c)] with r hr hc
  rw [scale (by linarith : 0 ≤ r+c), scale hr.le,
    mul_div_mul_right _ _ (pos zero_lt_one).ne', ← div_pow, add_div, div_self hr.ne']

lemma ballsVolume (s : Finset E) (h : IsSpherePacking 6 (s : Set E)) :
    volume.real (⋃ x ∈ s, ball x 1) = (s.card:ℝ) * V 1 := by
  have hd : (s : Set E).PairwiseDisjoint (fun x => ball x 1) := by
    intro x hx y hy ne
    exact ball_disjoint_ball (by linarith [h x hx y hy ne])
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)]
  have he : ∀ x : E, volume.real (ball x 1) = V 1 := by
    intro x
    unfold V Measure.real
    rw [Measure.addHaar_ball volume x (by norm_num : (0:ℝ) ≤ 1)]
    rw [one_pow, ENNReal.ofReal_one,one_mul]
  simp [he]

lemma boundedFinite (C : Set E) (hc : IsSpherePacking 6 C) (R : ℝ) :
    (C ∩ ball 0 R).Finite := by
  by_contra hinf
  obtain ⟨n,hn⟩ := exists_nat_gt (V (R+1) / V 1)
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have hp : IsSpherePacking 6 (s : Set E) := fun x hx y hy =>
    hc x (hs hx).1 y (hs hy).1
  have inc : (⋃ x ∈ s, ball x 1) ⊆ ball (0:E) (R+1) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt
      (by have h₁ := mem_ball.mp (hs hx).2; have h₂ := mem_ball.mp hxy; linarith))
  have hle := measureReal_mono (μ:=volume) inc measure_ball_ne_top
  rw [ballsVolume s hp,hcard] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀ (pos zero_lt_one)).mp hn)

lemma many (C : Set E) (hc' : IsSpherePacking 6 C)
    (tile : E → Set E) (tileVol : ∀ x, volume (tile x) = ENNReal.ofReal (Real.sqrt 192))
    (cover : ∀ x, ∃ y ∈ C, x ∈ tile y ∧ dist x y < 5) (R : ℝ) :
    ∃ s : Finset E, (s : Set E) ⊆ C ∩ ball 0 (R+5) ∧
      V R ≤ (s.card : ℝ) * Real.sqrt 192 := by
  classical
  let h := boundedFinite C hc' (R+5)
  let s := h.toFinset
  have hs : (s : Set E) = C ∩ ball 0 (R+5) := h.coe_toFinset
  have hc : ball (0:E) R ⊆ ⋃ x ∈ s, tile x := by
    intro x hx
    obtain ⟨y,hy,ht,hd⟩ := cover x
    apply mem_iUnion₂.mpr
    refine ⟨y,h.mem_toFinset.mpr ⟨hy,mem_ball.mpr ?_⟩,ht⟩
    have h' := mem_ball.mp hx
    linarith [dist_triangle y x 0,dist_comm y x]
  refine ⟨s,hs.subset,?_⟩
  have hv : ∀ x, volume.real (tile x) = Real.sqrt 192 := by
    intro x
    rw [Measure.real,tileVol,ENNReal.toReal_ofReal (by positivity)]
  have fin : volume (⋃ x ∈ s, tile x) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_biUnion_finset_le s tile) ?_
    simp only [tileVol]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  have z := (measureReal_mono (μ:=volume) hc fin).trans (measureReal_biUnion_finset_le s tile)
  simpa only [V,hv, Finset.sum_const,nsmul_eq_mul] using z

def M (C : Set E) (r : ℝ) := volume.real ((⋃ x ∈ C, ball x 1) ∩ ball 0 r)

lemma upper (C : Set E) (hc : IsSpherePacking 6 C)
    (count : ∀ (s : Finset E) (R : ℝ), 0 < R → (s : Set E) ⊆ C ∩ ball 0 R →
      (s.card:ℝ) * Real.sqrt 192 ≤ V (R+9)) (r : ℝ) (hr : 0 < r) :
    M C r ≤ V 1 / Real.sqrt 192 * V (r+10) := by
  classical
  let hf := boundedFinite C hc (r+1)
  let s := hf.toFinset
  have hs : (s : Set E) = C ∩ ball 0 (r+1) := hf.coe_toFinset
  have hp : IsSpherePacking 6 (s : Set E) :=
    fun x hx y hy => hc x (hs.subset hx).1 y (hs.subset hy).1
  have sub : (⋃ x ∈ C, ball x 1) ∩ ball 0 r ⊆ ⋃ x ∈ s, ball x 1 := by
    rintro y ⟨h,h0⟩
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp h
    refine mem_iUnion₂.mpr ⟨x,hf.mem_toFinset.mpr ⟨hx,mem_ball.mpr ?_⟩,hy⟩
    have h1 := mem_ball.mp h0
    have h2 := mem_ball.mp hy
    linarith [dist_comm y x,dist_triangle x y 0]
  have fi : volume (⋃ x ∈ s, ball x 1) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _) ?_)
    exact ENNReal.sum_lt_top.mpr fun _ _ => lt_top_iff_ne_top.mpr measure_ball_ne_top
  have h := measureReal_mono (μ:=volume) sub fi
  rw [ballsVolume s hp] at h
  have hd := count s (r+1) (by linarith) hs.subset
  rw [show r+1+9=r+10 by ring] at hd
  apply h.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < Real.sqrt 192)]
  nlinarith only [mul_le_mul_of_nonneg_left hd (pos zero_lt_one).le]

lemma lower (C : Set E) (hc : IsSpherePacking 6 C)
    (W : E → Set E) (vol : ∀ x, volume (W x) = ENNReal.ofReal (Real.sqrt 192))
    (cov : ∀ x, ∃ y ∈ C, x ∈ W y ∧ dist x y < 5) (r : ℝ) :
    V 1 / Real.sqrt 192 * V r ≤ M C (r+6) := by
  obtain ⟨s,hs,lb⟩ := many C hc W vol cov r
  have hp : IsSpherePacking 6 (s : Set E) :=
    fun x hx y hy => hc x (hs hx).1 y (hs hy).1
  have sub : (⋃ x ∈ s, ball x 1) ⊆ (⋃ x ∈ C, ball x 1) ∩ ball 0 (r+6) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    refine ⟨mem_iUnion₂.mpr ⟨x,(hs hx).1,hxy⟩,mem_ball.mpr ?_⟩
    have h1 := mem_ball.mp (hs hx).2
    have h2 := mem_ball.mp hxy
    linarith [dist_triangle y x 0]
  have h := measureReal_mono (μ:=volume) sub
    (measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top)
  rw [ballsVolume s hp] at h
  apply le_trans _ h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < Real.sqrt 192)]
  nlinarith only [mul_le_mul_of_nonneg_left lb (pos zero_lt_one).le]

theorem transfer : OMA.R_oeis_a222070_R1.H2 := by
  intro C hc
  let l := V 1 / Real.sqrt 192
  let F := fun r : ℝ => M C r / V r
  have hV := pos zero_lt_one
  have hF : IsBoundedUnder (· ≤ ·) atTop F := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (div_le_one (pos hr)).mpr (measureReal_mono Set.inter_subset_right measure_ball_ne_top)
  have hFn : IsCoboundedUnder (· ≤ ·) atTop F :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun _ => div_nonneg measureReal_nonneg measureReal_nonneg
  constructor
  · intro count
    have hU : Tendsto (fun r => l * (V (r+10) / V r)) atTop (𝓝 l) := by
      simpa using (tendsto_const_nhds (x := l)).mul (shift 10)
    have hle : F ≤ᶠ[atTop] (fun r => l * (V (r+10) / V r)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (upper C hc count r hr) measureReal_nonneg
    have h : limsup F atTop ≤ l := (limsup_le_limsup hle hFn hU.isBoundedUnder_le).trans hU.limsup_eq.le
    exact h
  · rintro ⟨W,vol,cov⟩
    have hL : Tendsto (fun r => l * (V (r + -6) / V r)) atTop (𝓝 l) := by
      simpa using (tendsto_const_nhds (x := l)).mul (shift (-6))
    have hle : (fun r => l * (V (r + -6) / V r)) ≤ᶠ[atTop] F := by
      filter_upwards with r
      have hh := lower C hc W vol cov (r + -6)
      rw [show r + -6 + 6 = r by ring] at hh
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hh measureReal_nonneg
    have hn : IsCoboundedUnder (· ≤ ·) atTop (fun r => l * (V (r + -6) / V r)) :=
      isCoboundedUnder_le_of_le atTop (x := 0) (fun _ =>
        mul_nonneg (div_nonneg hV.le (by positivity)) (div_nonneg measureReal_nonneg measureReal_nonneg))
    exact hL.limsup_eq.ge.trans (limsup_le_limsup hle hn hF)

end ESixBound
end

theorem OMA.solution : OMA.R_oeis_a222070_R1.H2 := ESixBound.transfer

