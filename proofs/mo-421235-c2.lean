import OMAStatements.S_mo_421235_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_421235_c2
namespace CovarianceEstimate
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d T : ℕ}

private lemma clip_error {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x - max (-R) (min R x)| ≤ x^2 / R := by
  rw [le_div_iff₀ hR]
  rcases le_total R x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : -R ≤ R), abs_of_nonneg (by linarith)]
    nlinarith [sq_nonneg (x - R)]
  rw [min_eq_right h]
  rcases le_total (-R) x with k | k
  · rw [max_eq_right k, sub_self, abs_zero, zero_mul]
    exact sq_nonneg _
  rw [max_eq_left k, abs_of_nonpos (by linarith)]
  nlinarith [sq_nonneg (x + R)]

private lemma centered {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ w, (f w - ∫ x, f x ∂μ) * (g w - ∫ x, g x ∂μ) ∂μ) =
    (∫ w, f w * g w ∂μ) - (∫ w, f w ∂μ) * (∫ w, g w ∂μ) := by
  have fi := hf.integrable (by norm_num)
  have gi := hg.integrable (by norm_num)
  have fg : Integrable (fun w => f w * g w) μ := hf.integrable_mul hg
  simp only [sub_mul]
  simp only [mul_sub]
  rw [integral_sub (f := fun w => f w * g w - f w * (∫ x, g x ∂μ))
      (g := fun w => (∫ x, f x ∂μ) * g w - (∫ x, f x ∂μ) * (∫ x, g x ∂μ))
      (fg.sub (fi.mul_const _)) ((gi.const_mul _).sub (integrable_const _)),
      integral_sub fg (fi.mul_const _), integral_sub (gi.const_mul _) (integrable_const _),
      integral_mul_const, integral_const_mul, integral_const]
  simp

omit [IsProbabilityMeasure μ] in
private lemma square_sum (C : Fin T → Ω → ℝ) (hc : ∀ i, MemLp (C i) 2 μ)
    (B : Fin T → Fin T → ℝ) (hb : ∀ i j, (∫ w, C i w * C j w ∂μ) ≤ B i j) :
    Integrable (fun w => (∑ i, C i w)^2) μ ∧
    (∫ w, (∑ i, C i w)^2 ∂μ) ≤ ∑ i, ∑ j, B i j := by
  have hi (i j) : Integrable (fun w => C i w * C j w) μ :=
    (hc i).integrable_mul (hc j)
  have hs (i) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => hs i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hs i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_le_sum fun j _ => hb i j

private lemma split_bound (A D C : Ω → ℝ) (s : ℝ) (hs : 0 < s)
    (h : ∀ w, A w ≤ D w + |C w|) (hd : ∀ w, 0 ≤ D w)
    (di : Integrable D μ) (ci : Integrable (fun w => C w ^ 2) μ) :
    μ.real {w | s ≤ A w} ≤ (∫ w, D w ∂μ) / (s/2) +
      (∫ w, C w ^ 2 ∂μ) / (s/2)^2 := by
  let S := {w | s/2 ≤ D w}
  let U := {w | (s/2)^2 ≤ C w ^ 2}
  have sub : {w | s ≤ A w} ⊆ S ∪ U := by
    intro w hw
    change s ≤ A w at hw
    by_cases l : s/2 ≤ D w
    · exact Or.inl l
    right
    change (s/2)^2 ≤ C w ^ 2
    rw [← sq_abs (C w)]
    exact pow_le_pow_left₀ (by positivity) (by linarith [h w]) _
  refine (measureReal_mono sub).trans ((measureReal_union_le S U).trans (add_le_add ?_ ?_))
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hd) di _
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun w => sq_nonneg (C w)) ci _

private lemma holder : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private lemma scalar {Z : Ω → Fin d → ℝ} {X : Fin T → Ω → Fin d → ℝ}
    (hT : 0 < T) (hx : ∀ i, Measurable (X i))
    (hlaw : ∀ i, IdentDistrib (X i) Z μ μ)
    {α : ℕ → ℝ} (hmix : AlphaBound μ X α)
    {R ε : ℝ} (hR : 0 < R) (he : 0 < ε)
    (F : (Fin d → ℝ) → ℝ) (hf : Measurable F) (hl : MemLp (F ∘ Z) 2 μ) :
    μ.real {w | ε ≤ |(∑ i, F (X i w)) / T - ∫ x, F (Z x) ∂μ|} ≤
      4 * (∫ w, (F (Z w))^2 ∂μ) / (R * ε) +
        4 * R^2 * (∑ i : Fin T, ∑ j : Fin T, α (Nat.dist i.val j.val)) /
          ((T : ℝ) * ε)^2 := by
  let f := fun x => max (-R) (min R (F x))
  have fm : Measurable f := by unfold f; fun_prop
  have fb (x) : |f x| ≤ R := by
    unfold f
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let Y := fun i w => F (X i w)
  let G := fun i w => f (X i w)
  let C := fun i w => G i w - ∫ x, G i x ∂μ
  have yl (i) : MemLp (Y i) 2 μ := ((hlaw i).comp hf).memLp_iff.mpr hl
  have gl (i) : MemLp (G i) 2 μ :=
    MemLp.of_bound (fm.comp (hx i)).aestronglyMeasurable R
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using fb (X i w))
  have cl (i) : MemLp (C i) 2 μ := (gl i).sub (memLp_const _)
  have cb (i j : Fin T) :
      (∫ w, C i w * C j w ∂μ) ≤ R^2 * α (Nat.dist i.val j.val) := by
    unfold C
    rw [centered (gl i) (gl j)]
    exact (le_abs_self _).trans (hmix i j f f R hR fm fm fb fb)
  obtain ⟨ci, csum⟩ := square_sum C cl _ cb
  let M := ∫ w, (F (Z w))^2 ∂μ
  let m := ∫ w, F (Z w) ∂μ
  let D := fun i w => (Y i w)^2 / R + M / R
  have hM : 0 ≤ M := integral_nonneg fun w => sq_nonneg _
  have yi (i) : Integrable (fun w => (Y i w)^2 / R) μ :=
    (yl i).integrable_sq.div_const _
  have di (i) : Integrable (D i) μ := (yi i).add (integrable_const _)
  have ey (i) : (∫ w, (Y i w)^2 / R ∂μ) = M / R := by
    rw [integral_div]
    exact congrArg (· / R) ((hlaw i).comp (hf.pow_const 2)).integral_eq
  have ed (i) : (∫ w, D i w ∂μ) = M / R + M / R := by
    unfold D
    rw [integral_add (yi i) (integrable_const _), ey]
    simp
  have bias (i) : |m - ∫ x, G i x ∂μ| ≤ M / R := by
    have eq : (∫ x, Y i x ∂μ) = m := ((hlaw i).comp hf).integral_eq
    rw [← eq, ← integral_sub ((yl i).integrable (by norm_num))
      ((gl i).integrable (by norm_num)), ← ey i]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (((yl i).integrable (by norm_num)).sub ((gl i).integrable (by norm_num))).abs
      (yi i) ?_)
    exact fun w => clip_error hR (Y i w)
  have dev (w) : |∑ i, (Y i w - m)| ≤ (∑ i, D i w) + |∑ i, C i w| := by
    have aux (i) : |Y i w - m - C i w| ≤ D i w := by
      rw [show Y i w - m - C i w = (Y i w - G i w) - (m - ∫ x, G i x ∂μ)
        by unfold C; ring]
      exact (abs_sub _ _).trans (add_le_add (clip_error hR (Y i w)) (bias i))
    have h := (Finset.abs_sum_le_sum_abs (fun i => Y i w - m - C i w)
      Finset.univ).trans (Finset.sum_le_sum fun i _ => aux i)
    rw [Finset.sum_sub_distrib] at h
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)
  have t : 0 < (T : ℝ) := by exact_mod_cast hT
  have sub : {w | ε ≤ |(∑ i, F (X i w)) / T - ∫ x, F (Z x) ∂μ|} ⊆
      {w | (T : ℝ) * ε ≤ |∑ i, (Y i w - m)|} := by
    intro w hw
    change ε ≤ |(∑ i, Y i w) / T - m| at hw
    change (T : ℝ) * ε ≤ |∑ i, (Y i w - m)|
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (∑ i, Y i w) - T * m = T * ((∑ i, Y i w) / T - m) by
        field_simp, abs_mul, abs_of_pos t]
    exact mul_le_mul_of_nonneg_left hw t.le
  refine (measureReal_mono sub).trans ((split_bound _ (fun w => ∑ i, D i w)
    (fun w => ∑ i, C i w) _ (by positivity) dev
    (fun w => Finset.sum_nonneg fun i _ => by unfold D; positivity)
    (integrable_finsetSum _ (fun i _ => di i)) ci).trans (add_le_add ?_ ?_))
  · rw [integral_finsetSum _ (fun i _ => di i)]
    simp only [ed, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold M
    apply le_of_eq
    field_simp
    ring
  · refine (div_le_div_of_nonneg_right csum (sq_nonneg _)).trans_eq ?_
    simp only [← Finset.mul_sum]
    ring

end CovarianceEstimate

open CovarianceEstimate

theorem OMA.solution : type_of% @OMA.S_mo_421235_c2.main := by
  intro Ω inst d T μ prob Z X hT hx hlaw m hm hsub α hmix R ε hR he
  have coord (a : Fin d) : MemLp (fun w => Z w a - m a) 4 μ := by
    obtain ⟨K, _, h⟩ := hsub (fun j => if j = a then 1 else 0)
    simpa [ite_mul] using (h 4 (by decide)).1
  let E := fun a b => {w | ε ≤ |empirical X m w a b - population μ Z m a b|}
  have eq : {w | ∃ a b, ε ≤ |empirical X m w a b - population μ Z m a b|} =
      ⋃ a, ⋃ b, E a b := by
    ext w
    simp [E]
  rw [eq]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ => ?_)
  let _ : ENNReal.HolderTriple 4 4 2 := holder
  exact scalar hT hx hlaw hmix hR he (fun x => entry m x a b)
    (by unfold entry; fun_prop) ((coord b).mul (coord a))

