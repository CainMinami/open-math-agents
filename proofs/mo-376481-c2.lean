import OMAStatements.S_mo_376481_c2

open MeasureTheory MvPolynomial
namespace OMA.S_mo_376481_c2
noncomputable section
variable {a b c d : ℝ} (μ : Measure (Box a b c d)) [IsFiniteMeasure μ]


private lemma cEval (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun z : Box a b c d => eval (coords z) p) := by
  apply (MvPolynomial.continuous_eval p).comp (f := coords)
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

private lemma cMono (i : Exp₂) : Continuous (fun z : Box a b c d => mono i z) :=
  cEval _

private lemma quad (g : MvPolynomial (Fin 2) ℝ) (s : Finset Exp₂) (x : s → ℝ) :
    star x ⬝ᵥ (momentMatrix μ g s).mulVec x =
      ∫ z, eval (coords z) g * (∑ i : s, x i * mono i.val z)^2 ∂μ := by
  simp only [dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply, Pi.star_apply,
    star_trivial, Finset.mul_sum, ← integral_mul_const, ← integral_const_mul]
  have hi (i j : s) : Integrable (fun z : Box a b c d =>
      x i * (eval (coords z) g * mono i.val z * mono j.val z * x j)) μ :=
    (continuous_const.mul ((((cEval g).mul (cMono i.val)).mul
      (cMono j.val)).mul continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [← integral_finsetSum Finset.univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply integral_congr_ae
  filter_upwards with z
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring


private def restrictPoly : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(Box a b c d, ℝ) where
  toFun p := ⟨_, cEval p⟩
  map_zero' := by ext z; exact map_zero (eval (coords z))
  map_one' := by ext z; exact map_one (eval (coords z))
  map_add' p q := by ext z; exact map_add (eval (coords z)) p q
  map_mul' p q := by ext z; exact map_mul (eval (coords z)) p q
  commutes' r := by ext z; change eval (coords z) (MvPolynomial.C r) = r; simp

private lemma expansion (p : MvPolynomial (Fin 2) ℝ) (z : Box a b c d) :
    (∑ i : p.support, coeff i.val p * mono i.val z) = eval (coords z) p := by
  rw [eval_eq]
  simpa [mono, eval_monomial, Finsupp.prod] using
    (Finset.sum_attach p.support (fun i => coeff i p * ∏ j ∈ i.support, coords z j ^ i j))

private lemma cInt : Continuous (fun f : C(Box a b c d, ℝ) => ∫ z, f z ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply continuousAt_of_dominated (F := fun h : C(Box a b c d, ℝ) => ⇑h)
    (bound := fun _ => ‖f‖ + 1)
  · exact Filter.Eventually.of_forall fun h => h.continuous.aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖f‖ < ‖f‖ + 1 by linarith))] with h hh
    exact Filter.Eventually.of_forall fun z => (h.norm_coe_le_norm z).trans (le_of_lt hh)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun z => (continuous_eval_const z).continuousAt

private lemma dense (f : C(Box a b c d, ℝ)) :
    f ∈ (restrictPoly (a := a) (b := b) (c := c) (d := d)).range.topologicalClosure := by
  apply ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
  intro x y h
  have hn : coords x ≠ coords y := by
    intro e
    apply h
    exact Prod.ext (Subtype.ext (congrFun e 0)) (Subtype.ext (congrFun e 1))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let q : C(Box a b c d, ℝ) := restrictPoly (X i)
  refine ⟨⇑q, ⟨q, ⟨X i, rfl⟩, rfl⟩, ?_⟩
  change eval (coords x) (X i) ≠ eval (coords y) (X i)
  simpa only [eval_X] using hi

private lemma allTests (g : MvPolynomial (Fin 2) ℝ)
    (h : ∀ s : Finset Exp₂, (momentMatrix μ g s).PosSemidef) (f : C(Box a b c d, ℝ)) :
    0 ≤ ∫ z, eval (coords z) g * (f z)^2 ∂μ := by
  let T := fun q : C(Box a b c d, ℝ) => ∫ z, eval (coords z) g * (q z)^2 ∂μ
  have ht : Continuous T :=
    (cInt μ).comp (show Continuous (fun q : C(Box a b c d, ℝ) => restrictPoly g * q^2) by fun_prop)
  have hs : IsClosed {q | 0 ≤ T q} := isClosed_le continuous_const ht
  refine closure_minimal (s := Set.range (restrictPoly (a := a) (b := b) (c := c)
    (d := d))) ?_ hs (dense f)
  rintro _ ⟨p, rfl⟩
  have hp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (h p.support)).2
    (fun i => coeff i.val p)
  rw [quad] at hp
  simp_rw [expansion] at hp
  exact hp

end
end OMA.S_mo_376481_c2

open OMA.S_mo_376481_c2

theorem OMA.solution : type_of% @OMA.S_mo_376481_c2.main := by
  intro a b c d _ _ μ _ _ g
  constructor
  · intro hg s
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      simp only [star_trivial, momentMatrix, Matrix.of_apply]
      apply integral_congr_ae
      filter_upwards with z
      ring
    · intro x
      rw [quad]
      exact integral_nonneg fun z => mul_nonneg (hg z) (sq_nonneg _)
  · intro h z
    let G : Box a b c d → ℝ := fun w => eval (coords w) g
    have hc : Continuous G := cEval g
    let f : C(Box a b c d, ℝ) := ⟨fun w => max (-G w) 0, hc.neg.max continuous_const⟩
    by_contra! hn
    change G z < 0 at hn
    have hf : 0 < f z := lt_max_of_lt_left (neg_pos.mpr hn)
    have hp : 0 < ∫ w, -(G w * (f w)^2) ∂μ := by
      apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (hc.mul (f.continuous.pow 2)).neg (.of_compactSpace _) _ (x := z)
      · exact neg_ne_zero.mpr (mul_ne_zero hn.ne (pow_ne_zero _ hf.ne'))
      · intro w
        change 0 ≤ -(G w * (max (-G w) 0)^2)
        by_cases hw : G w ≤ 0
        · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _))
        · rw [max_eq_right (by linarith : -G w ≤ 0)]
          simp
    rw [integral_neg] at hp
    exact (not_lt_of_ge (allTests μ g h f)) (neg_pos.mp hp)
