import OMAStatements.S_mo_311198_c2

open MeasureTheory Metric OMA.S_mo_311198_c2
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_311198_c2.main := by
  intro d k _ M _ _ _
  constructor
  · intro ε _
    refine le_iInf₂ fun n hn => ?_
    obtain ⟨p, hp⟩ := hn
    apply ENNReal.div_le_of_le_mul
    let t := fun i => M ∩ closedBall (p i) ε
    have h : M ⊆ ⋃ i, t i := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hp hx)
      exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
    refine (measure_mono h).trans ((measure_iUnion_fintype_le _ t).trans ?_)
    calc
      _ ≤ ∑ _i : Fin n, (⨆ x : E d, μH[(k : ℝ)] (M ∩ closedBall x ε)) :=
        Finset.sum_le_sum fun i _ => le_iSup (fun x : E d =>
          μH[(k : ℝ)] (M ∩ closedBall x ε)) (p i)
      _ = _ := by simp [nsmul_eq_mul]
  · intro A hA
    rw [Measure.hausdorffMeasure_apply] at hA
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hA
    obtain ⟨hr0, h⟩ := lt_iSup_iff.mp hr
    let b := min r 1
    have hb : 0 < b := lt_min hr0 one_pos
    have hfin : b ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    refine ⟨b.toReal / 2, half_pos (ENNReal.toReal_pos hb.ne' hfin), ?_⟩
    intro ε _ hε
    have he : ENNReal.ofReal (2 * ε) ≤ r :=
      (ENNReal.ofReal_le_ofReal (show 2 * ε ≤ b.toReal by linarith)).trans
        (ENNReal.ofReal_toReal_le.trans (min_le_left _ _))
    refine le_iInf₂ fun n hn => ?_
    obtain ⟨p, hp⟩ := hn
    apply ENNReal.div_le_of_le_mul
    let t : ℕ → Set (E d) := fun i => if hi : i < n then closedBall (p ⟨i, hi⟩) ε else ∅
    have ht : M ⊆ ⋃ i, t i := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hp hx)
      exact Set.mem_iUnion.mpr ⟨i.val, by simpa [t, i.isLt] using hi⟩
    have hd (i : ℕ) : ediam (t i) ≤ ENNReal.ofReal (2 * ε) := by
      dsimp [t]
      split
      · apply ediam_le_of_forall_dist_le
        intro x hx y hy
        exact (dist_triangle_right x y _).trans
          ((add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)).trans (two_mul ε).ge)
      · simp
    refine h.le.trans (iInf_le_of_le t (iInf_le_of_le ht
      (iInf_le_of_le (fun i => (hd i).trans he) ?_)))
    rw [tsum_eq_sum (s := Finset.range n)]
    · calc
        _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (2 * ε) ^ k := by
          refine Finset.sum_le_sum fun i _ => iSup_le fun _ => ?_
          rw [ENNReal.rpow_natCast]
          exact pow_le_pow_left' (hd i) k
        _ = _ := by simp [nsmul_eq_mul]
    · intro i hi
      simp [t, Finset.mem_range.mpr.mt hi]
