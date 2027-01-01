import OMAStatements.S_mo_420705_c2

open Filter Set
open scoped Topology ContDiff Manifold
open OMA.S_mo_420705_c2

noncomputable section
namespace LocalMeans

variable {m k : ℕ} {x : Coord m} {f b : Coord m → ℝ}

private def firstQ (f : Coord m → ℝ) (x v : Coord m) (r : ℝ) :=
  r⁻¹ * (f (x + r • v) - f x)

private def secondQ (f : Coord m → ℝ) (x v : Coord m) (r : ℝ) :=
  (f (x + r • v) - f x - r * diff v f x) / r^2

private theorem first_limit (hf : DifferentiableAt ℝ f x) (v : Coord m) :
    Tendsto (firstQ f x v) (𝓝[>] 0) (𝓝 (diff v f x)) :=
  (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right

private theorem diff_deriv (hf : ContDiffAt ℝ 2 f x) (v : Coord m) :
    HasFDerivAt (diff v f) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using!
    hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))

/- 沿直线对二阶余项使用一次洛必达法则。 -/
private theorem second_limit (hf : ContDiffAt ℝ 2 f x) (v : Coord m) :
    Tendsto (secondQ f x v) (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ f) x v v / 2)) := by
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have path : Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (h0.smul_const v).const_add x
  unfold secondQ
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun r => diff v f (x + r • v) - diff v f x)
    (g' := fun r => 2 * r) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [path.eventually (hf.eventually (by simp))] with r hr
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v r := by
      simpa using ((hasDerivAt_id' r).smul_const v).const_add x
    have hd := (hr.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r hp
    simpa [Function.comp_def, diff] using!
      ((hd.sub_const (f x)).sub ((hasDerivAt_id' r).mul_const (diff v f x)))
  · exact Eventually.of_forall fun r => by simpa using! (hasDerivAt_id' r).pow 2
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero two_ne_zero (ne_of_gt (show 0 < r from hr))
  · simpa using (((hf.continuousAt.tendsto.comp path).sub_const (f x)).sub
      (h0.mul_const (diff v f x)))
  · simpa using h0.pow 2
  · have h := ((diff_deriv hf v).hasLineDerivAt v).tendsto_slope_zero_right
    refine (h.div_const 2).congr' (Eventually.of_forall fun r => ?_)
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem mixed_limit (hf : ContDiffAt ℝ 2 f x) (v w : Coord m) :
    Tendsto (fun r => (secondQ f x (v + w) r + secondQ f x (-(v + w)) r -
        (secondQ f x (v + -w) r + secondQ f x (-(v + -w)) r)) / 4)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ f) x v w)) := by
  have h := (((second_limit hf (v+w)).add (second_limit hf (-(v+w)))).sub
    ((second_limit hf (v + -w)).add (second_limit hf (-(v + -w))))).div_const 4
  have hs := hf.isSymmSndFDerivAt (by simp) w v
  convert h using 2
  simp only [map_neg, map_add, neg_apply, add_apply, hs]
  ring

private theorem limit_compare (hb : ContDiffAt ℝ 2 b x) (hf : ContDiffAt ℝ 2 f x)
    (v w : Coord m) :
    Tendsto (compareMeans v w b f x) (𝓝[>] 0) (𝓝 (diff v (b * diff w f) x)) := by
  have B := hb.differentiableAt two_ne_zero
  have F := first_limit (hf.differentiableAt two_ne_zero)
  have h := ((mixed_limit hf v w).const_mul (b x)).add
    ((((first_limit B v).mul ((F (v+w)).sub (F (v + -w)))).add
      ((first_limit B (-v)).mul ((F (-(v+w))).sub (F (-(v + -w)))))).div_const 4)
  have he : diff v (b * diff w f) x =
      b x * fderiv ℝ (fderiv ℝ f) x v w + diff w f x * diff v b x := by
    change fderiv ℝ (b * diff w f) x v = _
    rw [(B.hasFDerivAt.mul (diff_deriv hf w)).fderiv]
    rfl
  rw [he]
  convert h using 2
  · simp only [compareMeans, meanPair, secondQ, firstQ, diff, map_neg,
      div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [diff, map_neg, map_add]
    ring

private theorem sum_limit {ι : Type} [Fintype ι] (v : Coord m) (w : ι → Coord m)
    (B F : ι → Coord m → ℝ) (hB : ∀ i, ContDiffAt ℝ 2 (B i) x)
    (hF : ∀ i, ContDiffAt ℝ 2 (F i) x) :
    Tendsto (fun r => ∑ i, compareMeans v (w i) (B i) (F i) x r)
      (𝓝[>] 0) (𝓝 (diff v (fun y => ∑ i, B i y * diff (w i) (F i) y) x)) := by
  let A := fun i => B i * diff (w i) (F i)
  have hA (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (A i) x :=
    ((hB i).differentiableAt two_ne_zero).mul (diff_deriv (hF i) (w i)).differentiableAt
  change Tendsto _ _ (𝓝 (fderiv ℝ (fun y => ∑ i, A i y) x v))
  rw [fderiv_fun_sum hA, sum_apply]
  exact tendsto_finsetSum _ fun i _ => limit_compare (hB i) (hF i) v (w i)

private theorem smooth_det {n : ℕ} (A : Coord m → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, ContDiffAt ℝ 2 (fun y => A y i j) x) :
    ContDiffAt ℝ 2 (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ => h (σ i) i

variable {U : Set (Coord m)} (g : MetricData U) (hx : U ∈ 𝓝 x)
include hx

private theorem smooth_metric (i j : Fin m) :
    ContDiffAt ℝ 2 (fun y => g.g y i j) x :=
  by simpa using contDiffAt_infty.mp ((g.smooth i j).contDiffAt hx) 2

private theorem smooth_dual (i j : Fin m) :
    ContDiffAt ℝ 2 (fun y => (g.g y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((smooth_det g.g (smooth_metric g hx)).inv
    (g.positive x (mem_of_mem_nhds hx)).det_pos.ne').mul ?_
  apply smooth_det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne ha]
    exact smooth_metric g hx a b

private theorem smooth_vol : ContDiffAt ℝ 2 (vol g.g) x := by
  exact (smooth_det g.g (smooth_metric g hx)).sqrt
    (g.positive x (mem_of_mem_nhds hx)).det_pos.ne'

private theorem smooth_inner (s : Down m k) :
    ContDiffAt ℝ 2 (innerWeight g.g s) x := by
  unfold innerWeight gram
  refine (smooth_vol g hx).mul (smooth_det
    (fun y => ((g.g y)⁻¹).submatrix s.2.2.1.val s.2.2.2.val) ?_)
  exact fun i j => smooth_dual g hx (s.2.2.1.val i) (s.2.2.2.val j)

private theorem smooth_outer (I : Index m k) (s : Down m k) :
    ContDiffAt ℝ 2 (outer g.g I s) x := by
  have hvol : vol g.g x ≠ 0 :=
    (Real.sqrt_pos.2 (g.positive x (mem_of_mem_nhds hx)).det_pos).ne'
  unfold outer gramInv
  refine (((smooth_vol g hx).inv hvol).mul (smooth_det
    (fun y => (g.g y).submatrix I.val s.2.1.val) ?_)).neg.mul contDiffAt_const
  exact fun i j => smooth_metric g hx (I.val i) (s.2.1.val j)

private theorem chart_limit (a : Form m (k+1)) (ha : ∀ I, ContDiffAt ℝ 2 (a I) x)
    (J : Index m (k+1)) :
    Tendsto (localComparison g.g a J x) (𝓝[>] 0) (𝓝 (hodge g.g a J x)) := by
  unfold localComparison hodge
  simp only [Pi.add_apply]
  apply Tendsto.add
  · unfold codiff
    refine tendsto_finsetSum _ fun s _ => Tendsto.const_mul _ ?_
    have h := sum_limit (x := x) (axis s.1) (fun t : Up m (k+1) => axis t.1)
      (fun t y => innerWeight g.g s y * wedgeEntry t.1 s.2.2.2 t.2)
      (fun t => a t.2) (fun _ => (smooth_inner g hx s).mul contDiffAt_const)
      (fun t => ha t.2)
    have he : innerWeight g.g s * exterior a s.2.2.2 =
        (fun y => ∑ t : Up m (k+1), (innerWeight g.g s y * wedgeEntry t.1 s.2.2.2 t.2) *
          diff (axis t.1) (a t.2) y) := by
      funext y
      simp only [Pi.mul_apply, exterior, Finset.mul_sum, mul_assoc]
    rw [he]
    exact h
  · unfold exterior
    refine tendsto_finsetSum _ fun t _ => Tendsto.const_mul _ ?_
    exact sum_limit (axis t.1) (fun s : Down m k => axis s.1)
      (outer g.g t.2) (fun s => innerWeight g.g s * a s.2.2.2)
      (smooth_outer g hx t.2) (fun s => (smooth_inner g hx s).mul (ha _))

end LocalMeans

theorem OMA.solution : type_of% @OMA.S_mo_420705_c2.main := by
  intro m k M _ _ _ p g α hα J
  have hx := (chartAt (Coord m) p).open_target.mem_nhds (mem_chart_target (Coord m) p)
  exact LocalMeans.chart_limit g hx (fun I => α I ∘ (chartAt (Coord m) p).symm)
    (fun I => (hα I).contDiffAt hx) J
