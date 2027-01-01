import OMAStatements.S_mo_396775_c2
open MeasureTheory Set InnerProductSpace OMA.S_mo_396775_c2
open scoped RealInnerProductSpace
noncomputable section
namespace Native
variable {X : Type}

def Pos (A : X → X → ℝ) : Prop :=
  ∀ (s : Finset X) (c : X → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * A x y

lemma integrate {μ : Measure ℝ} (A : ℝ → X → X → ℝ)
    (hi : ∀ x y, Integrable (fun t => A t x y) μ)
    (hp : ∀ᵐ t ∂μ, Pos (A t)) : Pos (fun x y => ∫ t, A t x y ∂μ) := by
  intro s c
  simp_rw [← integral_const_mul]
  have h (x y : X) := (hi x y).const_mul (c x * c y)
  simp_rw [← integral_finsetSum _ (fun y _ => h _ y)]
  rw [← integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => h x y))]
  exact integral_nonneg_of_ae (hp.mono fun t ht => ht s c)

lemma mulMin {A : X → X → ℝ} (h : Pos A) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    Pos (fun x y => A x y * min (u x) (u y)) := by
  let B := fun (t : ℝ) (x y : X) => (Ioc 0 (min (u x) (u y))).indicator (fun _ => A x y) t
  have eq (x y : X) : A x y * min (u x) (u y) = ∫ t, B t x y := by
    simp [B, integral_indicator measurableSet_Ioc, Real.volume_real_Ioc,
      le_min (hu x) (hu y), mul_comm]
  simp_rw [eq]
  apply integrate B
  · intro x y
    exact (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  · apply Filter.Eventually.of_forall
    intro t s c
    convert h s (fun x => if 0 < t ∧ t ≤ u x then c x else 0) using 1
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [B, indicator, mem_Ioc, le_min_iff]
    split_ifs <;> simp only [mul_zero, zero_mul] <;> tauto

variable {n : ℕ}
def D (x y : Point n) := ∑ i, max (x i).val (y i).val

lemma expPos (t : ℝ) (ht : 0 < t) :
    Pos (fun x y : Point n => Real.exp (-D x y * t)) := by
  suffices ∀ s : Finset (Fin n), Pos (fun x y : Point n =>
      Real.exp (-(∑ i ∈ s, max (x i).val (y i).val) * t)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a c
    rw [Finset.sum_comm]
    simpa [sq, Finset.sum_mul, Finset.mul_sum] using sq_nonneg (∑ x ∈ a, c x)
  | @insert i s hi ih =>
    have e (a b : ℝ) : Real.exp (-max a b * t) =
        min (Real.exp (-a * t)) (Real.exp (-b * t)) := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg h) ht.le))]
      · rw [max_eq_left h, min_eq_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg h) ht.le))]
    simp_rw [Finset.sum_insert hi, neg_add_rev, add_mul, Real.exp_add, e]
    exact mulMin ih (fun x => Real.exp (-(x i).val * t)) (fun _ => (Real.exp_pos _).le)

lemma reciprocal (hn : 1 < n) : Pos (fun x y : Point n => 1 / D x y) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hd (x y : Point n) : -D x y < 0 := neg_neg_of_pos
    (Finset.sum_pos (fun i _ => lt_max_of_lt_left (x i).property) Finset.univ_nonempty)
  have e (x y : Point n) : 1 / D x y = ∫ t in Ioi (0 : ℝ), Real.exp (-D x y * t) := by
    rw [integral_exp_mul_Ioi (hd x y)]
    simp
  simp_rw [e]
  exact integrate (fun t x y => Real.exp (-D x y * t))
    (fun x y => integrableOn_exp_mul_Ioi (hd x y) 0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => expPos t ht)

lemma posK (hn : 1 < n) : Pos (@K n) := by
  intro s c
  have eq (x y : Point n) : K x y = ∑ i, 1 / D x y * min (x i).val (y i).val := by
    rw [← Finset.mul_sum, div_mul_eq_mul_div, one_mul]
    rfl
  simp_rw [eq, Finset.mul_sum]
  simp_rw [show ∀ x : Point n, (∑ y ∈ s, ∑ i, c x * c y *
      (1 / D x y * min (x i).val (y i).val)) =
      ∑ i, ∑ y ∈ s, c x * c y * (1 / D x y * min (x i).val (y i).val) from
      fun x => Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun i _ => mulMin (reciprocal hn)
    (fun x => (x i).val) (fun x => (x i).property.le) s c

def M (n : ℕ) : Matrix (Point n) (Point n) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y => K x y • ContinuousLinearMap.id ℝ ℝ

lemma psd (hn : 1 < n) : (M n).PosSemidef := by
  apply (RKHS.posSemidef_tfae.out 0 2).mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro x y
    have e : K y x = K x y := by simp [K, min_comm, max_comm]
    simp [M, e, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
  · intro c
    rw [Finsupp.sum_comm]
    simpa [Finsupp.sum, M, Real.inner_apply, mul_assoc, mul_left_comm, mul_comm] using
      posK hn c.support c

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma represent {E : Type} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ) (R : ℝ) (hr : 0 ≤ R)
    (h : ∀ c, ‖L c‖ ≤ R * ‖T c‖) :
    ∃ g : H, ‖g‖ ≤ R ∧ ∀ c, ⟪g, T c⟫ = L c := by
  obtain ⟨u, hu⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have e (z : LinearMap.range T) : T (u z) = z.val := by
    exact congrArg Subtype.val (DFunLike.congr_fun hu z)
  have b (z : LinearMap.range T) : ‖(L.comp u) z‖ ≤ R * ‖z‖ := by
    simpa only [LinearMap.comp_apply, e, Submodule.coe_norm] using h (u z)
  let F := (L.comp u).mkContinuous R b
  obtain ⟨G, hG, hn⟩ := exists_extension_norm_eq (LinearMap.range T) F
  refine ⟨(toDual ℝ H).symm G, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact F.opNorm_le_bound hr b
  · intro c
    rw [toDual_symm_apply, show G (T c) = L (u (T.rangeRestrict c)) from hG (T.rangeRestrict c)]
    have hc := h (u (T.rangeRestrict c) - c)
    rw [map_sub, map_sub, e, show (T.rangeRestrict c).val = T c from rfl, sub_self, norm_zero, mul_zero] at hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hc)

lemma balls (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Point n) ℝ] (hk : ∀ x y : Point n, RKHS.kernel H x y 1 = K x y)
    (f : Point n → ℝ) (R : ℝ) (hr : 0 ≤ R) :
    (∃ g : H, ‖g‖ ≤ R ∧ RKHS.coeCLM ℝ g = f) ↔
        ∀ c : Point n →₀ ℝ,
          (c.sum fun x a => a * f x) ^ 2 ≤
            R ^ 2 * c.sum (fun x a => c.sum fun y b => a * b * K x y) := by
  let T := Finsupp.linearCombination ℝ (fun x : Point n => RKHS.kerFun H x 1)
  let L := Finsupp.linearCombination ℝ f
  have energy (c : Point n →₀ ℝ) : ‖T c‖ ^ 2 =
      c.sum (fun x a => c.sum fun y b => a * b * K x y) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [T, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    simp only [RKHS.inner_kerFun, RKHS.kerFun_apply,
      hk, Real.inner_apply, mul_one, mul_assoc]
  have eval (g : H) (c : Point n →₀ ℝ) :
      ⟪g, T c⟫ = c.sum (fun x a => a * (RKHS.coeCLM ℝ g) x) := by
    simp [T, Finsupp.linearCombination_apply, Finsupp.inner_sum, real_inner_smul_right, RKHS.inner_kerFun]
  simp_rw [← energy, ← mul_pow]
  constructor
  · rintro ⟨g, hg, rfl⟩ c
    rw [← eval]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (mul_nonneg hr (norm_nonneg _))]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  · intro h
    have bound (c : Point n →₀ ℝ) : ‖L c‖ ≤ R * ‖T c‖ := by
      have hc := sq_le_sq.mp (h c)
      rw [abs_of_nonneg (mul_nonneg hr (norm_nonneg _))] at hc
      simpa [L, Finsupp.linearCombination_apply, Real.norm_eq_abs] using hc
    obtain ⟨g, hg, he⟩ := represent T L R hr bound
    refine ⟨g, hg, ?_⟩
    funext x
    have hx := he (Finsupp.single x 1)
    rw [eval] at hx
    simpa [L, Finsupp.linearCombination_apply] using hx
end Native

theorem OMA.solution : type_of% @OMA.S_mo_396775_c2.main := by
  intro n hn
  have : Fact (Native.M n).PosSemidef := ⟨Native.psd hn⟩
  let H := RKHS.OfKernel (Native.M n)
  have hk (x y : Point n) : RKHS.kernel H x y 1 = K x y := by
    unfold H
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [Native.M]
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hk, Native.balls H hk⟩
