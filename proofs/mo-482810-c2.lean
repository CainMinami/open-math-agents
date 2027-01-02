import OMAStatements.S_mo_482810_c2

open MeasureTheory Metric
open scoped ENNReal
namespace OMA.S_mo_482810_c2
variable {d m : ℕ} {T : E d ≃L[ℝ] E d}

private theorem bound (h : packing T m) : m ≤ cap T := by
  obtain ⟨x, hx, hs⟩ := h
  let U := fun i => ball (T (x i)) 1
  let R := ‖T.toContinuousLinearMap‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hd : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint U := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun y hi hj => by
      change dist y (T (x i)) < 1 at hi
      change dist y (T (x j)) < 1 at hj
      linarith [hs i j hij, dist_triangle_left (T (x i)) (T (x j)) y]
  have sub : (⋃ i ∈ (Finset.univ : Finset (Fin m)), U i) ⊆ ball 0 R := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hi
    change dist y (T (x i)) < 1 at hi
    have hb : ‖T (x i)‖ ≤ ‖T.toContinuousLinearMap‖ := by
      exact (T.toContinuousLinearMap.le_opNorm _).trans (by
        simpa using mul_le_mul_of_nonneg_left (hx i) (norm_nonneg T.toContinuousLinearMap))
    rw [mem_ball, dist_zero_right]
    unfold R
    have ht := dist_triangle y (T (x i)) 0
    simp only [dist_zero_right] at ht
    linarith
  have hv := measure_mono (μ := volume) sub
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),
    Measure.addHaar_ball_of_pos volume _ hR] at hv
  have hU (i : Fin m) : volume (U i) = volume (ball (0 : E d) 1) := by
    unfold U
    rw [Measure.addHaar_ball_of_pos volume _ zero_lt_one, one_pow,
      ENNReal.ofReal_one, one_mul]
  simp only [hU,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, E, finrank_euclideanSpace_fin] at hv
  apply Nat.le_floor
  have hp := measure_ball_pos (μ := volume) (0 : E d) zero_lt_one
  have hf := measure_ball_lt_top (μ := volume) (x := (0 : E d)) (r := 1)
  have ha := (ENNReal.mul_le_mul_iff_left hp.ne' hf.ne).mp hv
  simpa [ENNReal.toReal_ofReal (pow_nonneg hR.le d), R] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ha


private theorem positive (h : ¬ packing T m) (x : Fin m → E d) :
    0 < defect T x := by
  by_contra! hx
  unfold defect at hx
  have h₁ : 0 ≤ ∑ i, max (‖x i‖ - 1) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h₂ (i j : Fin m) : 0 ≤ (if i = j then (0 : ℝ) else
      max (2 - dist (T (x i)) (T (x j))) 0) := by
    split
    · exact le_rfl
    · exact le_max_right _ _
  have h₃ := fun i => Finset.sum_nonneg (s := Finset.univ) (fun j _ => h₂ i j)
  apply h
  refine ⟨x, fun i => ?_, fun i j hij => ?_⟩
  · have ha := Finset.single_le_sum (f := fun k => max (‖x k‖ - 1) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    have hb := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h₃ i)
    linarith [le_max_left (‖x i‖ - 1) 0]
  · have ha := Finset.single_le_sum (fun k _ => h₃ k) (Finset.mem_univ i)
    have hb := Finset.single_le_sum (fun k _ => h₂ i k) (Finset.mem_univ j)
    rw [if_neg hij] at hb
    linarith [le_max_left (2 - dist (T (x i)) (T (x j))) 0]

private theorem finite_moment (h : ¬ packing T m) : moment T m ≠ ∞ := by
  have hc : Continuous (fun x : Fin m → E d => defect T x) := by
    unfold defect
    apply Continuous.add
    · fun_prop
    · apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> fun_prop
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : Fin m → E d) 2).exists_isMinOn
    (nonempty_closedBall.mpr (by norm_num)) hc.continuousOn
  let c := (ENNReal.ofReal (defect T x))⁻¹ ^ (m * d + 1)
  have hu : moment T m ≤ ∫⁻ _ : Fin m → E d in closedBall 0 2, c := by
    apply setLIntegral_mono' measurableSet_closedBall
    intro y hy
    exact pow_le_pow_left' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hx hy))) _
  rw [setLIntegral_const] at hu
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (positive h x)).ne'))
    (measure_closedBall_lt_top.ne)) hu

private theorem local_bound {x : Fin m → E d} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ i j, i ≠ j → 2 ≤ dist (T (x i)) (T (x j))) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ y ∈ ball x r, defect T y ≤ C * r := by
  let L := ‖T.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  refine ⟨1 + m + m * (m * (2 * L)), by positivity, ?_⟩
  intro r hr y hy
  have hd (i) : dist (y i) (x i) ≤ r := (dist_le_pi_dist y x i).trans (mem_ball.mp hy).le
  have ht (i) : dist (T (y i)) (T (x i)) ≤ L * r :=
    (T.lipschitz.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd i) hL)
  have h₁ (i) : max (‖y i‖ - 1) 0 ≤ r := by
    have he := dist_triangle (y i) (x i) 0
    simp only [dist_zero_right] at he
    exact max_le (by linarith [hx i, hd i]) hr.le
  have h₂ (i j : Fin m) : (if i = j then (0 : ℝ) else
      max (2 - dist (T (y i)) (T (y j))) 0) ≤ 2 * L * r := by
    split
    · positivity
    next hij =>
      apply max_le _ (by positivity)
      have he := dist_triangle4 (T (x i)) (T (y i)) (T (y j)) (T (x j))
      rw [dist_comm (T (x i)) (T (y i))] at he
      linarith [hs i j hij, ht i, ht j]
  unfold defect
  refine (add_le_add (Finset.sum_le_sum fun i _ => h₁ i)
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h₂ i j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private theorem divergent (h : packing T m) : moment T m = ∞ := by
  obtain ⟨x, hx, hs⟩ := h
  obtain ⟨C, hC, hc⟩ := local_bound hx hs
  by_contra hf
  let V := volume (ball (0 : Fin m → E d) 1)
  have hp : 0 < V.toReal := ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let A := C ^ (m * d + 1) * (moment T m).toReal
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min zero_lt_one
    (div_pos hp (show 0 < A + 1 by positivity)))
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp hr'
  have sub : ball x r ⊆ closedBall 0 2 := by
    intro y hy
    have hnx := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hx
    have he := dist_triangle y x 0
    rw [mem_closedBall]
    rw [dist_zero_right x] at he
    linarith [mem_ball.mp hy]
  have hl : (∫⁻ _ : Fin m → E d in ball x r,
      (ENNReal.ofReal (C * r))⁻¹ ^ (m * d + 1)) ≤ moment T m := by
    unfold moment
    refine le_trans ?_ (lintegral_mono_set sub)
    apply setLIntegral_mono' measurableSet_ball
    intro y hy
    exact pow_le_pow_left' (ENNReal.inv_le_inv.mpr
      (ENNReal.ofReal_le_ofReal (hc r hr y hy))) _
  have dim : Module.finrank ℝ (Fin m → E d) = m * d := by
    simp [Module.finrank_pi_fintype, E]
  rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume x hr, dim] at hl
  have he := ENNReal.toReal_mono hf hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mul_pos hC hr).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), inv_pow, inv_mul_le_iff₀ (by positivity),
    mul_pow, pow_succ r] at he
  have hv : V.toReal ≤ r * A := by
    apply le_of_mul_le_mul_left _ (pow_pos hr (m*d))
    unfold A V
    linarith
  linarith [(lt_div_iff₀ (by positivity : 0 < A + 1)).mp hr₂]

private theorem restrict_packing {n : ℕ} (h : packing T m) (hn : n ≤ m) : packing T n := by
  obtain ⟨x, hx, hs⟩ := h
  let e := Fin.castLEEmb hn
  exact ⟨x ∘ e, fun i => hx _, fun i j hij => hs _ _ (e.injective.ne hij)⟩

end OMA.S_mo_482810_c2

open OMA.S_mo_482810_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_482810_c2.main := by
  classical
  intro d T
  let S := {m : ℕ | packing T m}
  have hn : S.Nonempty := ⟨0, fun _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hb : BddAbove S := ⟨cap T, fun _ h => bound h⟩
  have hm : packing T (sSup S) := Nat.sSup_mem hn hb
  have hfilter : (Finset.range (cap T)).filter (fun i => moment T (i+1) = ∞) =
      Finset.range (sSup S) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨_, hi⟩
      have hp : packing T (i+1) := by
        by_contra h
        exact finite_moment h hi
      exact Nat.lt_of_succ_le (le_csSup hb hp)
    · intro hi
      exact ⟨hi.trans_le (bound hm), divergent (restrict_packing hm hi)⟩
  rw [Finset.sum_boole, hfilter, Finset.card_range]
  rfl
