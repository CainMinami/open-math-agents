import OMAStatements.S_mo_453999_c2

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace OMA.S_mo_453999_c2
noncomputable section

/- 截取有限个频率，在算子范数下逼近 H¹ 到 L² 的嵌入。 -/
private theorem weight_bound (n : Mode) : ‖weight n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, weight, abs_of_nonneg (by positivity)]
  apply inv_le_one_of_one_le₀
  rw [Real.one_le_sqrt, le_add_iff_nonneg_right]
  positivity

private def diagonal : Energy →L[ℝ] Energy :=
  LinearMap.mkContinuous
    ({ toFun := coeff
       map_add' := by
         intro u v
         apply lp.ext
         funext n
         exact smul_add (weight n) (u n) (v n)
       map_smul' := by
         intro a u
         apply lp.ext
         funext n
         exact smul_comm (weight n) a (u n) } : Energy →ₗ[ℝ] Energy)
    1 (by
      intro u
      rw [one_mul]
      apply lp.norm_mono (by norm_num)
      intro n
      change ‖weight n • u n‖ ≤ ‖u n‖
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound n))

private theorem tail_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset Mode, ∀ n ∉ s, ‖weight n‖ ≤ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  refine ⟨Finset.Icc (fun _ => -(k : ℤ)) (fun _ => (k : ℤ)), fun n hn => ?_⟩
  let a := (n 0 : ℝ)^2 + (n 1 : ℝ)^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : 1 ≤ (2 * Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hbig : a ≤ 1 + (2 * Real.pi)^2 * a := by
    linarith [mul_le_mul_of_nonneg_right hp ha]
  rw [Real.norm_eq_abs, weight, abs_of_nonneg (by positivity)]
  change (Real.sqrt (1 + (2 * Real.pi)^2 * a))⁻¹ ≤ δ
  apply (inv_le_comm₀ (by positivity) hδ).mpr
  by_contra! h
  have small (i : Fin 2) : |(n i : ℝ)| ≤ (k : ℝ) := by
    apply le_trans _ (h.le.trans hk.le)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    refine le_trans ?_ hbig
    unfold a
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  apply hn
  rw [Finset.mem_Icc]
  constructor
  · intro i
    change -(k : ℤ) ≤ n i
    exact_mod_cast (abs_le.mp (small i)).1
  · intro i
    change n i ≤ (k : ℤ)
    exact_mod_cast (abs_le.mp (small i)).2

private def pick (i : Mode) : Energy →L[ℝ] Energy :=
  (lp.singleContinuousLinearMap ℝ (fun _ : Mode => ℂ) 2 i).comp
    (lp.evalCLM ℝ (fun _ : Mode => ℂ) 2 i)

private theorem trunc_apply (s : Finset Mode) (u : Energy) (n : Mode) :
    ((∑ i ∈ s, pick i) u) n = if n ∈ s then u n else 0 := by
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  by_cases h : n ∈ s
  · rw [if_pos h, Finset.sum_eq_single_of_mem n h]
    · exact lp.single_apply_self (E := fun _ : Mode => ℂ) 2 n (u n)
    · intro i _ hi
      exact lp.single_apply_ne (E := fun _ : Mode => ℂ) 2 i (u i) (Ne.symm hi)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    exact lp.single_apply_ne (E := fun _ : Mode => ℂ) 2 i (u i) (by rintro rfl; contradiction)

private theorem diagonal_compact : IsCompactOperator diagonal := by
  have hcl : IsClosed {A : Energy →L[ℝ] Energy | IsCompactOperator A} :=
    isClosed_setOfPred_isCompactOperator
  apply hcl.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ := half_pos hε
  obtain ⟨s, hs⟩ := tail_bound (ε / 2) hδ
  have hfin : IsCompactOperator (∑ i ∈ s, pick i : Energy →L[ℝ] Energy) := by
    clear hs
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hpi : IsCompactOperator (pick i) :=
        (isCompactOperator_of_locallyCompactSpace_dom
          (lp.evalCLM ℝ (fun _ : Mode => ℂ) 2 i)).clm_comp
            (lp.singleContinuousLinearMap ℝ (fun _ : Mode => ℂ) 2 i)
      exact hpi.add ih
  refine ⟨(∑ i ∈ s, pick i).comp diagonal, hfin.comp_clm diagonal, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hδ.le ?_) (half_lt_self hε)
  intro u
  rw [← Real.norm_of_nonneg hδ.le, ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro n
  rw [sub_apply, ContinuousLinearMap.comp_apply, lp.coeFn_sub,
    Pi.sub_apply, trunc_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul]
  split_ifs with h
  · rw [sub_self, norm_zero]; positivity
  · rw [sub_zero]
    change ‖weight n • u n‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_right (hs n h) (norm_nonneg _)


local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def reconstruct : Energy →L[ℝ] Lp ℂ 2 μ :=
  ((UnitAddTorus.mFourierBasis (d := Fin 2)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp diagonal

private def readReal : Energy →L[ℝ] Lp ℝ 2 μ :=
  (Complex.reCLM.compLpL 2 μ).comp reconstruct

private theorem readReal_compact : IsCompactOperator readReal :=
  (diagonal_compact.clm_comp
    ((UnitAddTorus.mFourierBasis (d := Fin 2)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)).clm_comp
      (Complex.reCLM.compLpL 2 μ)

private theorem readReal_ae (u : Energy) :
    ∀ᵐ t ∂μ, readReal u t = (field u t).re :=
  Complex.reCLM.coeFn_compLp  (field u)

/- 势能项是两个紧嵌入之间的有界乘法算子。 -/
private theorem potential_mem (R : ℝ) (c : Plane → ℝ) (hc : Continuous c) :
    MemLp (fun t => 1 + R^2 * c (point R t)) ∞ μ := by
  let Q : Set Plane := Icc (fun _ => -(1/2)) (fun _ => 1/2)
  let b := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 => -(1/2 : ℝ))
  have hb : Measurable (fun t => (b t).val) := measurable_subtype_coe.comp b.measurable
  have hm : Measurable (point R) := hb.const_smul R
  have hQ : IsCompact Q := isCompact_Icc
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn
    (f := fun x => 1 + R^2 * c (R • x)) (by fun_prop)
  refine memLp_top_of_bound (by fun_prop) C (.of_forall fun t => hC (b t).val ?_)
  constructor
  · intro i
    exact ((b t).property i).1.le
  · intro i
    exact ((b t).property i).2.trans (by norm_num)

private theorem form_symm (R : ℝ) (c : Plane → ℝ) (u v : Energy) :
    form R c u v = form R c v u := by
  unfold form
  rw [real_inner_comm u v]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun _ => mul_right_comm _ _ _

private theorem shifted_form (R : ℝ) (c : Plane → ℝ) (hc : Continuous c) :
    ∃ B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ (a : ℝ) (u v : Energy),
      form R (shifted c a) u v =
        inner ℝ u v - (inner ℝ (B (readReal u)) (readReal v) +
          R^2 * a * inner ℝ (readReal u) (readReal v)) := by
  let h := potential_mem R c hc
  let p := h.toLp _
  let mul := ContinuousLinearMap.mul ℝ ℝ
  let B := mul.holderL μ ∞ 2 2 p
  refine ⟨B, fun a u v => ?_⟩
  unfold form shifted
  rw [← real_inner_smul_left, ← inner_add_left, L2.inner_def]
  congr 1
  apply integral_congr_ae
  have heq : ∀ᵐ t ∂μ, B (readReal u) t = p t * readReal u t :=
    mul.coeFn_holder (r := 2) p (readReal u)
  filter_upwards [heq, h.coeFn_toLp, readReal_ae u, readReal_ae v,
    Lp.coeFn_add (B (readReal u)) ((R^2 * a) • readReal u),
    Lp.coeFn_smul (R^2 * a) (readReal u)] with t ht hp hu hv hadd hmul
  rw [Real.inner_apply, hadd, Pi.add_apply, hmul, Pi.smul_apply, smul_eq_mul, ht, hp, hu, hv]
  ring

private theorem represent_form (R : ℝ) (c : Plane → ℝ) (hc : Continuous c) :
    ∃ K : Energy →L[ℝ] Energy, IsCompactOperator K ∧
      ∀ u v, form R c u v = inner ℝ (u - K u) v := by
  obtain ⟨B, hB⟩ := shifted_form R c hc
  let K := readReal.adjoint.comp (B.comp readReal)
  refine ⟨K, (readReal_compact.clm_comp B).clm_comp readReal.adjoint, fun u v => ?_⟩
  rw [inner_sub_left]
  change _ = _ - inner ℝ (readReal.adjoint (B (readReal u))) v
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h0 : shifted c 0 = c := funext fun x => add_zero (c x)
  simpa only [h0, add_zero, mul_zero, zero_mul] using hB 0 u v

section Fredholm
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem fixed_finite (T : X →L[ℝ] X) (hT : IsCompactOperator T) :
    FiniteDimensional ℝ (1 - T : X →L[ℝ] X).ker := by
  let N := (1 - T : X →L[ℝ] X).ker
  have hfix (x : X) (hx : x ∈ N) : T x = x :=
    (sub_eq_zero.mp (show x - T x = 0 from hx)).symm
  have hres : ∀ x ∈ N, T x ∈ N := fun x hx => (hfix x hx).symm ▸ hx
  have hc : IsCompactOperator (T.restrict hres) :=
    IsCompactOperator.restrict (f := T.toLinearMap) hT hres (1 - T : X →L[ℝ] X).isClosed_ker
  have hid : ⇑(T.restrict hres) = (id : N → N) :=
    funext fun x => Subtype.ext (hfix x x.property)
  rw [hid] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

/- 在零空间的正交补上，1 不再是 T 的特征值。 -/
private theorem solve_perp (T : X →L[ℝ] X) (hT : IsCompactOperator T)
    (hs : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (b : X) (hb : ∀ w : X, w - T w = 0 → inner ℝ b w = 0) :
    ∃ x, x - T x = b := by
  let N := (1 - T : X →L[ℝ] X).ker
  have ht : ∀ x ∈ Nᗮ, T x ∈ Nᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : w - T w = 0 := hw
    rw [← hs, ← sub_eq_zero.mp hw']
    exact (N.mem_orthogonal x).mp hx w hw
  let S : Nᗮ →L[ℝ] Nᗮ := T.restrict ht
  have hS : IsCompactOperator S :=
    IsCompactOperator.restrict (f := T.toLinearMap) hT ht N.isClosed_orthogonal
  rcases hS.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with he | hr
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, one_smul] at hx
    have htx : T x = (x : X) := congrArg Subtype.val hx.1
    have hxN : (x : X) ∈ N := show (x : X) - T x = 0 from sub_eq_zero.mpr htx.symm
    have hz := (N.mem_orthogonal x).mp x.property x hxN
    exact (hx.2 (Subtype.ext (inner_self_eq_zero.mp hz))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one,
        ContinuousLinearMap.isUnit_iff_bijective] at hr
    have hb' : b ∈ Nᗮ := (N.mem_orthogonal' b).mpr fun w hw => hb w hw
    obtain ⟨y, hy⟩ := hr.2 ⟨b, hb'⟩
    exact ⟨y, congrArg Subtype.val hy⟩

end Fredholm

/- 先在 H¹₀ 上压缩算子，再用同一个投影处理非零边值延拓。 -/
private theorem alternative (Ω : Set Plane) (R : ℝ) (c : Plane → ℝ) (hc : Continuous c) :
    ∃ N : Submodule ℝ Energy, FiniteDimensional ℝ N ∧
      (∀ w, w ∈ N ↔ Solves Ω R c 0 w) ∧
      ∀ G : Energy,
        ((∃ u, Solves Ω R c G u) ↔ ∀ w ∈ N, form R c G w = 0) ∧
        ((∃! u, Solves Ω R c G u) ↔ N = ⊥) ∧
        ∀ u, Solves Ω R c G u → ∀ v, Solves Ω R c G v ↔ v - u ∈ N := by
  obtain ⟨K, hK, hform⟩ := represent_form R c hc
  let V := zeroTrace Ω R
  have hclosed : IsClosed (V : Set Energy) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace V := hclosed.completeSpace_coe
  let P := V.orthogonalProjectionOnto
  let L : Energy →L[ℝ] V := P.comp (1 - K)
  let T : V →L[ℝ] V := P.comp (K.comp V.subtypeL)
  have hT : IsCompactOperator T := (hK.comp_clm V.subtypeL).clm_comp P
  have hred (x : V) : L x = x - T x := by
    change P ((x : Energy) - K x) = x - P (K x)
    rw [map_sub, show P (x : Energy) = x from
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x]
  have hL (u : Energy) (y : V) : inner ℝ (L u) y = form R c u y := by
    rw [hform]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y (u - K u)
  have hsym (x y : V) : inner ℝ (L x) y = inner ℝ (L y) x := by
    rw [hL, hL, form_symm]
  have hTs (x y : V) : inner ℝ (T x) y = inner ℝ x (T y) := by
    have h := hsym x y
    rw [hred, hred, inner_sub_left, inner_sub_left, real_inner_comm x y,
      real_inner_comm x (T y)] at h
    exact sub_right_inj.mp h
  have hsol (G u : Energy) : Solves Ω R c G u ↔ u - G ∈ V ∧ L u = 0 := by
    constructor
    · rintro ⟨hu, he⟩
      refine ⟨hu, ext_inner_right ℝ fun y => ?_⟩
      rw [hL, he y y.property, inner_zero_left]
    · rintro ⟨hu, he⟩
      refine ⟨hu, fun y hy => ?_⟩
      exact (hL u ⟨y, hy⟩).symm.trans (by rw [he, inner_zero_left])
  let N := V ⊓ L.ker
  have hN (w : Energy) : w ∈ N ↔ w ∈ V ∧ L w = 0 := Iff.rfl
  have hfin : FiniteDimensional ℝ N := by
    have heq : N = (1 - T : V →L[ℝ] V).ker.map V.subtype := by
      ext w
      rw [hN, Submodule.mem_map]
      constructor
      · rintro ⟨hw, hz⟩
        refine ⟨⟨w, hw⟩, ?_, rfl⟩
        exact (hred ⟨w, hw⟩).symm.trans hz
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, (hred x).trans hx⟩
    rw [heq]
    let := fixed_finite T hT
    exact Module.Finite.map _ _
  refine ⟨N, hfin, fun w => by rw [hsol, sub_zero, hN], fun G => ?_⟩
  have hex : (∃ u, Solves Ω R c G u) ↔ ∀ w ∈ N, form R c G w = 0 := by
    constructor
    · rintro ⟨u, hu⟩ w hw
      obtain ⟨hd, hz⟩ := (hsol G u).mp hu
      obtain ⟨hwV, hwL⟩ := (hN w).mp hw
      have h := hsym ⟨u - G, hd⟩ ⟨w, hwV⟩
      change inner ℝ (L (u - G)) (⟨w, hwV⟩ : V) =
        inner ℝ (L w) (⟨u - G, hd⟩ : V) at h
      rw [map_sub, hz, hwL, zero_sub, inner_neg_left, inner_zero_left, neg_eq_zero] at h
      exact (hL G ⟨w, hwV⟩).symm.trans h
    · intro hcompat
      have hb (w : V) (hw : w - T w = 0) : inner ℝ (-L G) w = 0 := by
        rw [inner_neg_left, hL, neg_eq_zero]
        exact hcompat w ((hN w).mpr ⟨w.property, (hred w).trans hw⟩)
      obtain ⟨x, hx⟩ := solve_perp T hT hTs (-L G) hb
      refine ⟨(x : Energy) + G, (hsol _ _).mpr ⟨?_, ?_⟩⟩
      · rw [add_sub_cancel_right]; exact x.property
      · rw [map_add, hred, hx, neg_add_cancel]
  have htranslate (u : Energy) (hu : Solves Ω R c G u) (v : Energy) :
      Solves Ω R c G v ↔ v - u ∈ N := by
    obtain ⟨hd, hz⟩ := (hsol G u).mp hu
    rw [hsol, hN, map_sub, hz, sub_zero]
    refine and_congr_left fun _ => ⟨fun hv => ?_, fun hv => ?_⟩
    · simpa using V.sub_mem hv hd
    · simpa using V.add_mem hv hd
  refine ⟨hex, ⟨?_, ?_⟩, htranslate⟩
  · rintro ⟨u, hu, unique⟩
    apply eq_bot_iff.mpr
    intro w hw
    have he := unique (w + u) ((htranslate u hu _).mpr (by simpa using hw))
    rw [Submodule.mem_bot]
    exact add_right_cancel (he.trans (zero_add u).symm)
  · intro hn
    obtain ⟨u, hu⟩ := hex.mpr (by
      intro w hw
      rw [hn, Submodule.mem_bot] at hw
      subst w
      rw [hform, inner_zero_right])
    refine ⟨u, hu, fun v hv => ?_⟩
    have hvu := (htranslate u hu v).mp hv
    rw [hn, Submodule.mem_bot, sub_eq_zero] at hvu
    exact hvu


/- 有界的 H¹ 序列不可能在 L² 中构成标准正交系。 -/
private theorem no_orthogonal_sequence (u : ℕ → Energy) (C : ℝ)
    (hb : ∀ n, ‖u n‖ ≤ C) (hn : ∀ n, ‖readReal (u n)‖ = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (readReal (u i)) (readReal (u j)) = 0) :
    False := by
  obtain ⟨K, hK, hi⟩ := readReal_compact.image_closedBall_subset_compact C
  let f := fun n => readReal (u n)
  have hf (n : ℕ) : f n ∈ K := hi ⟨u n, by simpa using hb n, rfl⟩
  obtain ⟨y, _, φ, hφ, hy⟩ := hK.tendsto_subseq hf
  have hnorm : ‖y‖ = 1 := by
    have hlim := hy.norm
    simp only [Function.comp_def, f, hn] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hlim := hy.inner (𝕜 := ℝ) (hy.comp (tendsto_add_atTop_nat 1))
  have hz (n : ℕ) : inner ℝ (f (φ n)) (f (φ (n + 1))) = 0 :=
    ho _ _ (hφ (Nat.lt_succ_self n)).ne
  change Tendsto (fun n => inner ℝ (f (φ n)) (f (φ (n + 1)))) atTop (𝓝 (inner ℝ y y)) at hlim
  simp only [hz, real_inner_self_eq_norm_sq, hnorm, one_pow] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

/- 不同共振值的齐次解在 L² 中正交。将其 L² 范数归一后，
方程在有界参数区间内给出一致的 H¹ 上界。 -/
private theorem discrete_resonance (Ω : Set Plane) (R : ℝ) (hR : 0 < R)
    (c : Plane → ℝ) (hc : Continuous c) (N : ℝ → Submodule ℝ Energy)
    (hN : ∀ a w, w ∈ N a ↔ Solves Ω R (shifted c a) 0 w) (M : ℝ) :
    {a : ℝ | |a| ≤ M ∧ N a ≠ ⊥}.Finite := by
  obtain ⟨B, hB⟩ := shifted_form R c hc
  have hv {a : ℝ} {u : Energy} (hu : u ∈ N a) : u ∈ zeroTrace Ω R := by
    simpa using ((hN a u).mp hu).1
  have heq {a : ℝ} {u : Energy} (hu : u ∈ N a) :
      ‖u‖^2 = inner ℝ (B (readReal u)) (readReal u) + R^2 * a * ‖readReal u‖^2 := by
    have he := ((hN a u).mp hu).2 u (hv hu)
    rw [hB, sub_eq_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    exact he
  have orth {a b : ℝ} {u v : Energy} (hu : u ∈ N a) (hw : v ∈ N b) (hab : a ≠ b) :
      inner ℝ (readReal u) (readReal v) = 0 := by
    have h₁ := ((hN a u).mp hu).2 v (hv hw)
    have h₂ := ((hN b v).mp hw).2 u (hv hu)
    rw [form_symm] at h₂
    rw [hB, sub_eq_zero] at h₁ h₂
    have he := add_left_cancel (h₁.symm.trans h₂)
    exact (mul_eq_zero.mp (show (R^2 * a - R^2 * b) *
      inner ℝ (readReal u) (readReal v) = 0 by rw [sub_mul, he, sub_self])).resolve_left
      (sub_ne_zero.mpr (fun h => hab (mul_left_cancel₀ (by positivity : R^2 ≠ 0) h)))
  let E := {a : ℝ | |a| ≤ M ∧ N a ≠ ⊥}
  have normal (a : E) : ∃ u ∈ N (a : ℝ), ‖readReal u‖ = 1 := by
    obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot a.property.2
    have hj : readReal w ≠ 0 := by
      intro h
      have he := heq hw
      rw [h, inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero] at he
      exact hn (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
    refine ⟨‖readReal w‖⁻¹ • w, (N _).smul_mem _ hw, ?_⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by simpa)]
  by_contra hinf
  let e : ℕ ↪ E := Set.Infinite.natEmbedding E hinf
  choose u hu hn using fun n => normal (e n)
  apply no_orthogonal_sequence u (‖B‖ + R^2 * M + 1) _ hn
  · intro i j hij
    exact orth (hu i) (hu j) (fun h => hij (e.injective (Subtype.ext h)))
  · intro n
    have he := heq (hu n)
    have hi := real_inner_le_norm (B (readReal (u n))) (readReal (u n))
    have hB' := B.le_opNorm (readReal (u n))
    rw [hn n, one_pow, mul_one] at he
    rw [hn n, mul_one] at hi hB'
    have ha : (e n : ℝ) ≤ M := (le_abs_self _).trans (e n).property.1
    have hr := mul_le_mul_of_nonneg_left ha (sq_nonneg R)
    nlinarith [sq_nonneg (‖u n‖ - 1/2)]

/- 核对实值、延零和区域内的几乎处处相等，排除坐标表示引入额外解。 -/
private theorem field_inj {u v : Energy} (h : field u = field v) : u = v := by
  have hcoeff : coeff u = coeff v :=
    (UnitAddTorus.mFourierBasis (d := Fin 2)).repr.symm.injective h
  apply lp.ext
  funext n
  have hn : weight n • u n = weight n • v n :=
    congrArg (fun x : Energy => x n) hcoeff
  have hpos : 0 < weight n := by unfold weight; positivity
  exact smul_right_injective ℂ hpos.ne' hn

private theorem zeroTrace_ae {Ω : Set Plane} {R : ℝ} {u : Energy} (hu : u ∈ zeroTrace Ω R) :
    ∀ᵐ t ∂μ, (field u t).im = 0 ∧ (point R t ∉ Ω → field u t = 0) := by
  let Q := fun v : Energy => ∀ᵐ t ∂μ,
    (reconstruct v t).im = 0 ∧ (point R t ∉ Ω → reconstruct v t = 0)
  have hclosed : IsClosed {v | Q v} := by
    apply IsSeqClosed.isClosed
    intro f v hf ht
    have ht' : Tendsto (fun n => reconstruct (f n)) atTop (𝓝 (reconstruct v)) :=
      (reconstruct.continuous.tendsto v).comp ht
    obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
    change ∀ n, Q (f n) at hf
    unfold Q at hf
    change Q v
    unfold Q
    filter_upwards [ae_all_iff.mpr hf, hφ] with t h₁ h₂
    constructor
    · have him := (Complex.continuous_im.tendsto _).comp h₂
      exact tendsto_nhds_unique him (tendsto_const_nhds.congr
        (fun n => (h₁ (φ n)).1.symm))
    · intro h
      exact tendsto_nhds_unique h₂ (tendsto_const_nhds.congr
        (fun n => ((h₁ (φ n)).2 h).symm))
  change Q u
  refine closure_minimal ?_ hclosed hu
  intro w hw
  change Q w
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ψ, _, hs, he⟩ := hw
    change ∀ᵐ t ∂μ, (field w t).im = 0 ∧ (point R t ∉ Ω → field w t = 0)
    filter_upwards [he] with t ht
    rw [ht]
    refine ⟨Complex.ofReal_im _, fun h => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport (fun hx => h (hs hx)), Complex.ofReal_zero]
  | zero =>
    unfold Q
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht
    exact ⟨congrArg Complex.im ht, fun _ => ht⟩
  | add x y _ _ hx hy =>
    unfold Q at hx hy ⊢
    rw [map_add]
    filter_upwards [hx, hy, Lp.coeFn_add (reconstruct x) (reconstruct y)] with t h₁ h₂ h₃
    rw [h₃, Pi.add_apply]
    exact ⟨by simp [h₁.1, h₂.1], fun h => by rw [h₁.2 h, h₂.2 h, zero_add]⟩
  | smul a x _ hx =>
    unfold Q at hx ⊢
    rw [map_smul]
    filter_upwards [hx, Lp.coeFn_smul a (reconstruct x)] with t h₁ h₂
    rw [h₂, Pi.smul_apply]
    exact ⟨by simp [h₁.1], fun h => by rw [h₁.2 h, smul_zero]⟩

private theorem solution_ae {Ω : Set Plane} {R : ℝ} {c : Plane → ℝ} {G u : Energy}
    (hG : ∀ᵐ t ∂μ, (field G t).im = 0) (hu : Solves Ω R c G u) :
    ∀ᵐ t ∂μ, (field u t).im = 0 ∧ (point R t ∉ Ω → field u t = field G t) := by
  have he : field (u - G) = field u - field G := map_sub reconstruct u G
  have h := zeroTrace_ae hu.1
  rw [he] at h
  filter_upwards [h, hG, Lp.coeFn_sub (field u) (field G)] with t ht hg hsub
  rw [hsub, Pi.sub_apply, Complex.sub_im, hg, sub_zero] at ht
  exact ⟨ht.1, fun h => sub_eq_zero.mp (ht.2 h)⟩

end
end OMA.S_mo_453999_c2

open OMA.S_mo_453999_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_453999_c2.main := by
  intro Ω _ _ _ R hR _ c _ hc
  have cont : Continuous c :=
    continuous_iff_continuousAt.mpr fun x => (hc x (Set.mem_univ x)).continuousAt
  have contShift (a : ℝ) : Continuous (shifted c a) := cont.add continuous_const
  choose N hfin hN hall using fun a => alternative Ω R (shifted c a) (contShift a)
  refine ⟨N, discrete_resonance Ω R hR c cont N hN, fun a =>
    ⟨hfin a, hN a, fun G hG => ?_⟩⟩
  obtain ⟨hex, hone, hset⟩ := hall a G
  refine ⟨hex, hone, fun u hu => ⟨solution_ae hG hu, hset u hu, fun v hv => ?_⟩⟩
  constructor
  · rintro rfl
    exact .of_forall fun _ _ => rfl
  · intro heq
    apply field_inj
    apply Lp.ext
    filter_upwards [solution_ae hG hu, solution_ae hG hv, heq] with t h₁ h₂ ht
    by_cases h : point R t ∈ Ω
    · exact Complex.ext (ht h) (h₁.1.trans h₂.1.symm)
    · exact (h₁.2 h).trans (h₂.2 h).symm
