import OMAReductions.R_mo_449174_R1

/-!
# A separator criterion for a Cheeger minimizer on a two-sphere

Source: https://mathoverflow.net/questions/449174
-- Credit: @winsid96

Several loops may be cheaper than a single bisecting loop. Require that
every choice of one side from each loop covers at least half the area.
A choice of the smaller sides converts this to a Cheeger bound. The final
estimate retains the ratio of the smaller area to the larger area.
-/

namespace OMA.R_mo_449174_R1_H1_R1

open Set MeasureTheory
open OMA.S_mo_449174

/-- Full support of the area measure in the chart formulation. -/
def H1 : Prop :=
  ∀ (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (μ : Measure Sphere) [IsFiniteMeasure μ],
    SmoothMetric A g → VolumeMeasure A g μ →
    ∀ W : Set Sphere, IsOpen W → W.Nonempty → 0 < μ.real W

/-- An approximate separator, independent of any minimizing loop.
The loops need neither be disjoint nor have equal-area sides. -/
def H2 : Prop :=
  ∀ (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (μ : Measure Sphere) [IsFiniteMeasure μ],
    StandardCharts A → SmoothMetric A g → VolumeMeasure A g μ →
    ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (γ : Fin k → ℝ → Sphere) (U V : Fin k → Set Sphere),
      (∀ i, Separating A (γ i) (U i) (V i)) ∧
      (∀ σ : Fin k → Bool, μ.real univ / 2 ≤ μ.real (⋃ i, if σ i then U i else V i)) ∧
      (∑ i, lengthOf A g (γ i))^2 ≤ Real.pi * μ.real univ + ε

section

theorem sharp_bound {h T : ℝ} (hT : 0 < T) (hh : 0 ≤ h)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, h * (T/2) ≤ L ∧ L^2 ≤ Real.pi * T + ε) :
    h^2 * T ≤ 4 * Real.pi := by
  have b : (h * (T/2))^2 ≤ Real.pi * T := by
    by_contra! hbad
    obtain ⟨L,hl,hl'⟩ := hs (((h * (T/2))^2 - Real.pi * T)/2) (by linarith)
    linarith [pow_le_pow_left₀ (by positivity) hl 2]
  apply (mul_le_mul_iff_left₀ hT).mp
  linarith only [b]

theorem imbalance {u v L T : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : u + v ≤ T)
    (hb : (L / min u v)^2 * T ≤ 4 * Real.pi) :
    L^2 / (4 * Real.pi) * (1/u + 1/v) ≤ min u v / max u v := by
  have b := (mul_le_mul_of_nonneg_left ht (sq_nonneg (L / min u v))).trans hb
  have hp : 0 < Real.pi := Real.pi_pos
  rcases le_total u v with h|h
  · rw [min_eq_left h, max_eq_right h]
    rw [min_eq_left h] at b
    field_simp at b ⊢
    nlinarith only [b]
  · rw [min_eq_right h, max_eq_left h]
    rw [min_eq_right h] at b
    field_simp at b ⊢
    nlinarith only [b]

end

section

/-- Orient each cut by its smaller side. No disjointness assumption is needed. -/
theorem cover_cost {X : Type} [MeasurableSpace X] (μ : Measure X) (k : ℕ)
    (U V : Fin k → Set X)
    (cover : ∀ σ : Fin k → Bool,
      μ.real univ / 2 ≤ μ.real (⋃ i, if σ i then U i else V i)) :
    μ.real univ / 2 ≤ ∑ i, min (μ.real (U i)) (μ.real (V i)) := by
  classical
  let D := fun i => if μ.real (U i) ≤ μ.real (V i) then U i else V i
  have hd : μ.real univ / 2 ≤ μ.real (⋃ i, D i) :=
    by simpa only [D, decide_eq_true_eq] using cover (fun i => decide (μ.real (U i) ≤ μ.real (V i)))
  apply (hd.trans (measureReal_iUnion_fintype_le D)).trans
  apply Finset.sum_le_sum
  intro i _
  dsimp [D]
  split_ifs with h
  · exact (min_eq_left h).symm.le
  · exact (min_eq_right (le_of_not_ge h)).symm.le

theorem family_bound {X : Type} [MeasurableSpace X] (μ : Measure X) (k : ℕ)
    (U V : Fin k → Set X) (length : Fin k → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (cover : ∀ σ : Fin k → Bool,
      μ.real univ / 2 ≤ μ.real (⋃ i, if σ i then U i else V i))
    (hpos : ∀ i, 0 < min (μ.real (U i)) (μ.real (V i)))
    (hmin : ∀ i, h ≤ length i / min (μ.real (U i)) (μ.real (V i))) :
    h * (μ.real univ / 2) ≤ ∑ i, length i := by
  apply (mul_le_mul_of_nonneg_left (cover_cost μ k U V cover) hh).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => (le_div_iff₀ (hpos i)).mp (hmin i))

end


theorem length_nonneg (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (γ : ℝ → Sphere) :
    0 ≤ lengthOf A g γ := by
  unfold lengthOf
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)

theorem minimizer_bound (support : H1) (sep : H2)
    (A : Charts 2 Sphere) (g : Tensor 2 Sphere) (μ : Measure Sphere) [IsFiniteMeasure μ]
    (ha : StandardCharts A) (hg : SmoothMetric A g) (hv : VolumeMeasure A g μ)
    (γ : ℝ → Sphere) (U V : Set Sphere) (hc : Separating A γ U V)
    (minimizes : ∀ (δ : ℝ → Sphere) (S T : Set Sphere), Separating A δ S T →
      lengthOf A g γ / min (μ.real U) (μ.real V) ≤ lengthOf A g δ / min (μ.real S) (μ.real T)) :
    (lengthOf A g γ)^2 / (4 * Real.pi) * (1 / μ.real U + 1 / μ.real V) ≤
      min (μ.real U) (μ.real V) / max (μ.real U) (μ.real V) := by
  have pos := support A g μ hg hv
  obtain ⟨_, _, _, _, hu, hw, cu, cw, hd, _⟩ := hc
  have pu := pos U hu cu.nonempty
  have pw := pos V hw cw.nonempty
  have total : μ.real U + μ.real V ≤ μ.real univ := by
    rw [← measureReal_union hd hw.measurableSet]
    exact measureReal_mono (subset_univ _)
  apply imbalance pu pw total
  have hh := div_nonneg (length_nonneg A g γ) (le_min pu.le pw.le)
  apply sharp_bound (by linarith) hh
  intro ε he
  obtain ⟨k, δ, S, T, ok, cover, cost⟩ := sep A g μ ha hg hv ε he
  refine ⟨_, family_bound μ k S T (fun i => lengthOf A g (δ i)) _ hh cover ?_ ?_, cost⟩
  · intro i
    obtain ⟨_, _, _, _, hs, ht, cs, ct, _, _⟩ := ok i
    exact lt_min (pos _ hs cs.nonempty) (pos _ ht ct.nonempty)
  · exact fun i => minimizes _ _ _ (ok i)

theorem main : H1 → H2 → OMA.R_mo_449174_R1.H1 := by
  intro support sep A g μ _ _ ha hg hv γ U V hc hmin
  have h := minimizer_bound support sep A g μ ha hg hv γ U V hc hmin
  have hu := support A g μ hg hv U hc.2.2.2.2.1 hc.2.2.2.2.2.2.1.nonempty
  exact h.trans ((div_le_one (hu.trans_le (le_max_left _ _))).mpr
    ((min_le_left _ _).trans (le_max_left _ _)))

end OMA.R_mo_449174_R1_H1_R1
