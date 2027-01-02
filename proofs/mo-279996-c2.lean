import OMAStatements.S_mo_279996_c2

open MeasureTheory Set OMA.S_mo_279996_c2

private noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)
private noncomputable def bit (a u : ℝ) : ℝ := (Ioc 0 a).indicator (fun _ => 1) u

private lemma rounded {k : ℕ} {R : Fin k → Fin k → Prop} {x : Fin k → ℝ}
    (h : orderedBox R x) (u : ℝ) : orderedBox R (fun i => bit (x i) u) := by
  constructor
  · intro i
    simp only [bit, indicator, mem_Icc]
    split <;> norm_num
  · intro i j hij
    have sub := Ioc_subset_Ioc_right (b := (0 : ℝ)) (h.2 i j hij)
    by_cases hu : u ∈ Ioc 0 (x i)
    · simp [bit, hu, sub hu]
    · simp only [bit, indicator, if_neg hu]
      split <;> norm_num

private lemma product (a b u : ℝ) : bit a u * bit b u = bit (min a b) u := by
  simp only [bit, indicator, mem_Ioc, le_min_iff]
  split_ifs <;> first | norm_num; done | grind

private def bound (f : ℝ → ℝ) (b : ℝ) : Prop :=
  Integrable f μ ∧ (∫ u, f u ∂μ) ≤ b

private lemma addBound {f g : ℝ → ℝ} {a b : ℝ} (hf : bound f a) (hg : bound g b) :
    bound (fun u => f u + g u) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2

private lemma sumBound {k : ℕ} {f : Fin k → ℝ → ℝ} {b : Fin k → ℝ}
    (h : ∀ i, bound (f i) (b i)) : bound (fun u => ∑ i, f i u) (∑ i, b i) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ => (h i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_le_sum fun i _ => (h i).2

private lemma singleBound {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    bound (fun u => c * bit a u) (c * a) := by
  have hi : Integrable (bit a) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).indicator measurableSet_Ioc
  refine ⟨hi.const_mul c, ?_⟩
  rw [integral_const_mul]
  have he : (∫ u, bit a u ∂μ) = a := by
    unfold bit μ
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right
      (Ioc_subset_Ioc_right ha.2), setIntegral_const, Real.volume_real_Ioc]
    simp [ha.1]
  rw [he]


private lemma witness {f : ℝ → ℝ} {b : ℝ} (h : bound f b) : ∃ u, f u ≤ b := by
  have hv : volume (Ioc (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioc]
  obtain ⟨u, _, hu⟩ := exists_le_setAverage (μ := volume) (s := Ioc (0 : ℝ) 1)
    (f := f) (by simp [hv]) (by simp [hv]) h.1
  refine ⟨u, hu.trans ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioc]
  simpa [μ] using h.2

theorem OMA.solution : type_of% @OMA.S_mo_279996_c2.main := by
  intro m n R S c d E t hE
  constructor
  · rintro ⟨x, y, hx, hy, ht⟩
    refine ⟨x, y, fun i j => x i * y j, hx, hy, ?_, ht⟩
    intro i j
    exact ⟨mul_nonneg (hx.1 i).1 (hy.1 j).1,
      mul_le_of_le_one_right (hx.1 i).1 (hy.1 j).2,
      mul_le_of_le_one_left (hy.1 j).1 (hx.1 i).2⟩
  · rintro ⟨x, y, z, hx, hy, hz, ht⟩
    have cross : ∀ i j, bound (fun u => E i j * (bit (x i) u * bit (y j) u))
        (E i j * z i j) := by
      intro i j
      simp only [product]
      have hm : min (x i) (y j) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min (hx.1 i).1 (hy.1 j).1, (min_le_left _ _).trans (hx.1 i).2⟩
      have h := singleBound hm (E i j)
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonpos_left
        (le_min (hz i j).2.1 (hz i j).2.2) (hE i j))⟩
    have H := addBound (addBound (sumBound fun i => singleBound (hx.1 i) (c i))
      (sumBound fun j => singleBound (hy.1 j) (d j))) (sumBound fun i => sumBound (cross i))
    obtain ⟨u, hu⟩ := witness H
    exact ⟨_, _, rounded hx u, rounded hy u, hu.trans ht⟩
