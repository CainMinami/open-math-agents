import OMAStatements.S_mo_100354_c2
open OMA.S_mo_100354_c2 Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace Edge
noncomputable section
variable {n : ℕ}

def signs (n : ℕ) : M n := fun _ _ => 1
def u (n : ℕ) : E n := WithLp.toLp 2 fun _ => (Real.sqrt n)⁻¹
def proj (n : ℕ) := innerSL ℝ (u n)
def g (w : Noise n) : Fin n → ℝ := fun j => proj n (w j)

lemma unit (hn : 0 < n) : ‖u n‖ = 1 := by
  have h : ‖u n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u, inv_pow, Real.sq_sqrt, hn.ne']
  nlinarith [norm_nonneg (u n)]

lemma dot (x y : E n) : x.ofLp ⬝ᵥ y.ofLp = ⟪y, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

lemma factor (w : Noise n) : model (signs n) w =
    vecMulVec (u n).ofLp (g w) + vecMulVec (g w) (u n).ofLp := by
  ext i j
  simp only [model, signs, one_mul, Matrix.add_apply, vecMulVec_apply, g, proj,
    innerSL_apply_apply, PiLp.inner_apply, Real.inner_apply, u, WithLp.ofLp_toLp]
  simp_rw [← Finset.mul_sum]
  rw [add_div, div_eq_mul_inv, div_eq_mul_inv]
  have h : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← h]
  ring

/-- 取 r = ±‖b‖，对应特征向量为 b + r • a。 -/
lemma root (a b : Fin n → ℝ) (ha : a ⬝ᵥ a = 1) (r : ℝ)
    (hr : b ⬝ᵥ b = r ^ 2) (hz : a ⬝ᵥ b + r ≠ 0) :
    hasRoot (vecMulVec a b + vecMulVec b a) (a ⬝ᵥ b + r) := by
  refine ⟨b + r • a, ?_, ?_⟩
  · intro he
    have h := congrArg (fun x => a ⬝ᵥ x) he
    simp [dotProduct_add, dotProduct_smul, ha] at h
    exact hz h
  rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, ha, hr, dotProduct_comm b a]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

lemma escape (hn : 0 < n) (w : Noise n) (t : ℝ)
    (h : |proj n (WithLp.toLp 2 (g w))| + |t| < ‖WithLp.toLp 2 (g w)‖) :
    straddles (model (signs n) w) t := by
  let b : E n := WithLp.toLp 2 (g w)
  have ha : (u n).ofLp ⬝ᵥ (u n).ofLp = 1 := by
    rw [dot, real_inner_self_eq_norm_sq, unit hn, one_pow]
  have hb : b.ofLp ⬝ᵥ b.ofLp = ‖b‖ ^ 2 := by rw [dot, real_inner_self_eq_norm_sq]
  let c := (u n).ofLp ⬝ᵥ b.ofLp
  have hc : c = proj n b := by
    unfold c
    rw [dotProduct_comm, dot]
    rfl
  change |proj n b| + |t| < ‖b‖ at h
  rw [← hc] at h
  have h₁ := le_abs_self c
  have h₂ := neg_le_abs c
  have h₃ := le_abs_self t
  have h₄ := abs_nonneg t
  rw [factor]
  exact ⟨⟨c + -‖b‖, by linarith, root _ b.ofLp ha (-‖b‖) (by rw [neg_sq, hb])
    (show c + -‖b‖ ≠ 0 by linarith)⟩,
    ⟨c + ‖b‖, by linarith, root _ b.ofLp ha ‖b‖ hb (show c + ‖b‖ ≠ 0 by linarith)⟩⟩

abbrev γ := gaussianReal 0 1

lemma projLaw (hn : 0 < n) : (stdGaussian (E n)).map (proj n) = γ := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  simp [proj, innerSL_apply_norm, unit hn, γ]

lemma gm : Measurable (g (n := n)) := by unfold g; fun_prop

lemma glaw (hn : 0 < n) : (law n).map g = Measure.pi (fun _ : Fin n => γ) := by
  unfold law g
  rw [Measure.pi_map_pi (f := fun _ => ⇑(proj n)) (fun _ => (proj n).continuous.aemeasurable)]
  simp_rw [projLaw hn]

lemma clawm (hn : 0 < n) :
    (law n).map (fun w => proj n (WithLp.toLp 2 (g w))) = γ := by
  change (law n).map (⇑(proj n) ∘ (WithLp.toLp 2 ∘ g)) = γ
  rw [← Measure.map_map (proj n).continuous.measurable ((WithLp.measurable_toLp 2 _).comp gm),
    ← Measure.map_map (WithLp.measurable_toLp 2 _) gm, glaw hn, map_pi_eq_stdGaussian, projLaw hn]

lemma marginal (hn : 0 < n) (i j : Fin n) :
    (law n).map (fun w => model (signs n) w i j) =
      gaussianReal 0 (Real.toNNReal ((if i = j then 4 else 2 : ℝ) / n)) := by
  let a := (Real.sqrt n)⁻¹
  let v : E n := EuclideanSpace.single i a + EuclideanSpace.single j a
  have hv : ‖v‖ ^ 2 = (if i = j then 4 else 2 : ℝ) / n := by
    have ha : a * a = (n : ℝ)⁻¹ := by
      unfold a
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [← real_inner_self_eq_norm_sq]
    unfold v
    rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    by_cases h : i = j
    · subst j
      simp [mul_add, ha, div_eq_mul_inv]
      ring
    · simp [h, Ne.symm h, ha, div_eq_mul_inv]
      ring
  have he : (fun w => model (signs n) w i j) =
      ⇑(innerSL ℝ v) ∘ (WithLp.toLp 2 ∘ g) := by
    funext w
    rw [factor]
    simp only [Function.comp_apply, v, innerSL_apply_apply, inner_add_left,
      EuclideanSpace.inner_single_left, WithLp.ofLp_toLp, Matrix.add_apply, vecMulVec_apply,
      u, a, starRingEnd_apply, star_trivial]
    ring
  rw [he, ← Measure.map_map (innerSL ℝ v).continuous.measurable
    ((WithLp.measurable_toLp 2 _).comp gm), ← Measure.map_map (WithLp.measurable_toLp 2 _) gm,
    glaw hn, map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hv]

def tail (k : ℕ) := {x : ℝ | (k : ℝ) < |x|}

lemma tailMeas (k : ℕ) : MeasurableSet (tail k) :=
  measurableSet_lt measurable_const measurable_id.abs

lemma small : Tendsto (fun k => γ (tail k)) atTop (𝓝 0) := by
  have he : ⋂ k, tail k = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact (not_lt.mpr hk.le) (Set.mem_iInter.mp hx k)
  have hm : Antitone tail := by
    intro i j hij x hx
    exact lt_of_le_of_lt (show (i : ℝ) ≤ j by exact_mod_cast hij) hx
  have ht := tendsto_measure_iInter_atTop (μ := γ)
    (fun k => (tailMeas k).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  exact ht

lemma less (s : ℝ) : γ (Set.Iic s) < 1 := by
  have hp : 0 < γ (Set.Ioi s) := by
    refine pos_of_ne_zero fun hz => ?_
    exact (Measure.measure_Ioi_pos (volume : Measure ℝ) s).ne'
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero hz)
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic] at hp
  exact tsub_pos_iff_lt.mp hp

/-- 若投影绝对值至多为 k 且任一坐标超过 k + |t|，则两个特征值均越过阈值。 -/
lemma bound (hn : 0 < n) (k : ℕ) (t : ℝ) :
    law n {w | ¬ straddles (model (signs n) w) t} ≤
      γ (tail k) + γ (Set.Iic (k + |t|)) ^ n := by
  let c : Noise n → ℝ := fun w => proj n (WithLp.toLp 2 (g w))
  let box := Set.univ.pi (fun _ : Fin n => Set.Iic ((k : ℝ) + |t|))
  have hc : Measurable c :=
    (proj n).continuous.measurable.comp ((WithLp.measurable_toLp 2 _).comp gm)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have eq₁ : law n (c ⁻¹' tail k) = γ (tail k) := by
    rw [← Measure.map_apply hc (tailMeas k)]
    exact congrArg (fun μ : Measure ℝ => μ (tail k)) (clawm hn)
  have eq₂ : law n (g ⁻¹' box) = γ (Set.Iic (k + |t|)) ^ n := by
    rw [← Measure.map_apply gm hbox, glaw hn, Measure.pi_pi]
    simp
  rw [← eq₁, ← eq₂]
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro w hw
  by_cases h : (k : ℝ) < |c w|
  · exact Or.inl h
  right
  have hnorm : ‖WithLp.toLp 2 (g w)‖ ≤ (k : ℝ) + |t| := by
    by_contra! hh
    exact hw (escape hn w t (lt_of_le_of_lt (add_le_add_left (le_of_not_gt h) _) hh))
  intro i _
  exact (le_abs_self (g w i)).trans ((PiLp.norm_apply_le (WithLp.toLp 2 (g w)) i).trans hnorm)

end
end Edge

open Edge in
theorem OMA.solution : type_of% @OMA.S_mo_100354_c2.main := by
  refine ⟨signs, fun _ _ _ => Or.inl rfl, fun _ hn => marginal hn, fun t => ?_⟩
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun ε hε => ?_⟩
  have hp := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := (small.eventually (gt_mem_nhds hp)).exists
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (less (k + |t|))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hp)] with n hn hn'
  exact (bound hn k t).trans_lt ((ENNReal.add_lt_add hk hn').trans_eq (ENNReal.add_halves ε))
