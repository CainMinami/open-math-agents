import OMAStatements.S_mo_468110_c2
open OMA.S_mo_468110_c2 Complex Set Filter Topology
open scoped NNReal

noncomputable section
namespace Edition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : ℝ → E → E} {K : ℝ≥0}

omit [CompleteSpace E] in
private theorem overlap (hL : ∀ t, LipschitzWith K (F t))
    {a b c d s : ℝ} {f g : ℝ → E}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (F t (f t)) t)
    (hg : ∀ t ∈ Ioo c d, HasDerivAt g (F t (g t)) t)
    (hs : s ∈ Ioo a b ∩ Ioo c d) (he : f s = g s) :
    EqOn f g (Ioo a b ∩ Ioo c d) := by
  rw [Ioo_inter_Ioo] at hs ⊢
  apply ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
    (fun t _ => (hL t).lipschitzOnWith) hs _ _ he
  · exact fun t ht => ⟨hf t ⟨(max_lt_iff.mp ht.1).1, (lt_min_iff.mp ht.2).1⟩, trivial⟩
  · exact fun t ht => ⟨hg t ⟨(max_lt_iff.mp ht.1).2, (lt_min_iff.mp ht.2).2⟩, trivial⟩

/- 在以 y 为中心、半径 ‖y‖ + 1 的球上，向量场的界与半径成正比。
   因此局部存在时间 δ 与 y 无关。每次延长 δ/2，在交叠区间利用唯一性拼接。 -/
private theorem forward (hL : ∀ t, LipschitzWith K (F t))
    (hc : ∀ y, Continuous (fun t => F t y)) (hz : ∀ t, F t 0 = 0) (y₀ : E) :
    ∃ f : ℝ → E, f 0 = y₀ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt f (F t (f t)) t := by
  let δ : ℝ := 1 / (2 * (K : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have loc (s : ℝ) (y : E) : ∃ f : ℝ → E, f s = y ∧
      ∀ t ∈ Ioo (s - δ) (s + δ), HasDerivAt f (F t (f t)) t := by
    let a : ℝ≥0 := ‖y‖₊ + 1
    let t₀ : Icc (s - δ) (s + δ) := ⟨s, by constructor <;> linarith⟩
    have hp : IsPicardLindelof F t₀ y a 0 (K * (a + a)) K := by
      refine ⟨fun t _ => (hL t).lipschitzOnWith, fun z _ => (hc z).continuousOn, ?_, ?_⟩
      · intro t _ z h
        have h1 := (hL t).dist_le_mul z 0
        rw [hz, dist_zero_right, dist_zero_right] at h1
        refine h1.trans ?_
        push_cast
        apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
        have h2 := dist_triangle z y 0
        rw [dist_zero_right, dist_zero_right] at h2
        have h3 : ‖y‖ ≤ (a : ℝ) := by simp [a]
        linarith [Metric.mem_closedBall.mp h]
      · change _ * max (s + δ - s) (s - (s - δ)) ≤ _
        rw [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_zero, sub_zero]
        push_cast
        unfold δ
        rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
        nlinarith [a.coe_nonneg]
    obtain ⟨f, he, hf⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨f, he, fun t ht => (hf t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  let b (n : ℕ) := δ + n * (δ / 2)
  have hb (n : ℕ) : δ ≤ b n := le_add_of_nonneg_right (by positivity)
  have step (n : ℕ) : ∃ f : ℝ → E, f 0 = y₀ ∧
      ∀ t ∈ Ioo (-δ) (b n), HasDerivAt f (F t (f t)) t := by
    induction n with
    | zero => simpa [b] using loc 0 y₀
    | succ n ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let s := b n - δ / 2
      obtain ⟨g, hg0, hg⟩ := loc s (f s)
      have hn := hb n
      have hs : s ∈ Ioo (-δ) (b n) ∩ Ioo (s - δ) (s + δ) := by
        simp only [mem_inter_iff, mem_Ioo, s]; constructor <;> constructor <;> linarith
      have he := overlap hL hf hg hs hg0.symm
      let p (t : ℝ) := if t < b n then f t else g t
      have hbn : b (n+1) = s + δ := by unfold s b; push_cast; ring
      refine ⟨p, by simp [p, show 0 < b n by linarith, hf0], ?_⟩
      intro t ht
      rw [hbn] at ht
      obtain ⟨ht1, ht2⟩ := ht
      by_cases h : t < b n
      · have eq : p =ᶠ[𝓝 t] f := by
          filter_upwards [gt_mem_nhds h] with z hz using if_pos hz
        rw [eq.eq_of_nhds]
        exact (hf t ⟨ht1,h⟩).congr_of_eventuallyEq eq
      · have hl : s - δ < t := by unfold s; linarith
        have eq : p =ᶠ[𝓝 t] g := by
          filter_upwards [Ioo_mem_nhds hl ht2, lt_mem_nhds ht1] with z hz hz'
          unfold p
          split_ifs with hz''
          · exact he ⟨⟨hz', hz''⟩, hz⟩
          · rfl
        rw [eq.eq_of_nhds]
        exact (hg t ⟨hl,ht2⟩).congr_of_eventuallyEq eq
  choose f h0 hf using step
  have cover (t : ℝ) : ∃ n : ℕ, t < b n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / (δ / 2))
    exact ⟨n, by unfold b; linarith [(div_lt_iff₀ (half_pos hd)).mp hn]⟩
  choose N hN using cover
  let g (t : ℝ) := f (N t) t
  refine ⟨g, h0 _, fun t ht => ?_⟩
  have ht' : -δ < t := by linarith
  have eq : g =ᶠ[𝓝 t] f (N t) := by
    filter_upwards [Ioo_mem_nhds ht' (hN t)] with z hz
    have hmem (n : ℕ) : (0 : ℝ) ∈ Ioo (-δ) (b n) := ⟨by linarith, hd.trans_le (hb n)⟩
    exact overlap hL (hf (N z)) (hf (N t)) ⟨hmem _, hmem _⟩
      ((h0 _).trans (h0 _).symm) ⟨⟨hz.1, hN z⟩, hz⟩
  exact (hf _ t ⟨ht', hN t⟩).congr_of_eventuallyEq eq

private abbrev State := ℂ × ℂ × ℂ

private def field3 (a p : ℂ) (y : State) : State :=
  (y.2.1, y.2.2, a * y.1 - p)

private theorem field_lip (a p : ℂ) (M : ℝ≥0) (hM : 1 ≤ M) (ha : ‖a‖ ≤ (M : ℝ)) :
    LipschitzWith M (field3 a p) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hd : dist y z ≤ (M : ℝ) * dist y z :=
    le_mul_of_one_le_left dist_nonneg (by exact_mod_cast hM)
  have h1 : dist y.1 z.1 ≤ dist y z := by rw [Prod.dist_eq]; exact le_max_left ..
  have h2 : dist y.2 z.2 ≤ dist y z := by rw [Prod.dist_eq]; exact le_max_right ..
  have h3 : dist (a * y.1 - p) (a * z.1 - p) ≤ (M : ℝ) * dist y z := by
    rw [dist_sub_right, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    exact mul_le_mul ha h1 dist_nonneg M.coe_nonneg
  rw [Prod.dist_eq, max_le_iff] at h2
  unfold field3
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨h2.1.trans hd, ?_⟩
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨h2.2.trans hd, h3⟩

private theorem extend_continuous {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) :
    Continuous (fun t : ℝ => u (max t 0)) :=
  hu.comp_continuous (by fun_prop : Continuous (fun t : ℝ => max t 0))
    (fun t => mem_Ici.mpr (le_max_right t 0))

private theorem exists_ivp {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (hd : Tendsto u atTop (𝓝 0))
    (k : ℂ) (j : Fin 3) : ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Ici 0) ∧ IVP u k j ψ ∧
      ∀ φ : ℝ → ℂ, IVP u k j φ → EqOn φ ψ (Ici 0) := by
  let a (t : ℝ) := (I * k)^3 - (u (max t 0) : ℂ)
  have ha : Continuous a := continuous_const.sub (ofRealCLM.continuous.comp (extend_continuous hu))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hd.norm.eventually (gt_mem_nhds
    (show ‖(0 : ℝ)‖ < 1 by simp)))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T) (hu.mono Icc_subset_Ici_self)
  let M := (1 : ℝ≥0) + ‖(I * k)^3‖₊ + ‖B‖₊
  have hm : (1 : ℝ≥0) ≤ M := by
    unfold M
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hb (t : ℝ) : ‖a t‖ ≤ (M : ℝ) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real]
    simp only [M, NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
    rcases le_total T (max t 0) with h|h
    · have hh : ‖u (max t 0)‖ < 1 := hT _ h
      linarith [norm_nonneg B]
    · linarith [hB (max t 0) ⟨le_max_right .., h⟩, Real.le_norm_self B]
  obtain ⟨f, h0, hf⟩ := forward (F := fun t => field3 (a t) 0)
    (fun t => field_lip _ _ M hm (hb t)) (by intro y; unfold field3; fun_prop)
    (by intro t; simp [field3]) (1, rate k j, rate k j ^ 2)
  have h (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f ((f t).2.1, (f t).2.2, ((I * k)^3 - (u t : ℂ)) * (f t).1) t := by
    simpa [field3, a, max_eq_left ht] using hf t ht
  let A := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let D := ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)
  refine ⟨fun t => (f t).1, fun t ht => ((hf t ht).continuousAt.fst).continuousWithinAt,
    ⟨fun t => (f t).2.1, fun t => (f t).2.2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · intro t ht
    have hs := D.hasFDerivAt.comp_hasDerivAt t (h t ht)
    exact ⟨(A.hasFDerivAt.comp_hasDerivAt t (h t ht)).hasDerivWithinAt,
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hs).hasDerivWithinAt,
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hs).hasDerivWithinAt⟩
  · rintro φ ⟨y, z, hφ, hy, hz, hφ'⟩ x hx
    let Y (t : ℝ) := (φ t, y t, z t)
    have hY (t : ℝ) (ht : 0 ≤ t) :
        HasDerivWithinAt Y (field3 (a t) 0 (Y t)) (Ici 0) t := by
      obtain ⟨h1, h2, h3⟩ := hφ' t ht
      simp only [field3, a, max_eq_left ht, sub_zero]
      exact h1.prodMk (h2.prodMk h3)
    have same : EqOn Y f (Icc 0 x) := by
      apply ODE_solution_unique (v := fun t => field3 (a t) 0)
        (fun t => field_lip _ _ M hm (hb t))
      · exact fun t ht => (hY t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
      · exact fun t ht => (hY t ht.1).mono (Ici_subset_Ici.mpr ht.1)
      · exact fun t ht => (hf t ht.1).continuousAt.continuousWithinAt
      · exact fun t ht => (hf t ht.1).hasDerivWithinAt
      · simp [Y, hφ, hy, hz, h0]
    exact congrArg Prod.fst (same (right_mem_Icc.mpr hx))

private theorem root3 : IsPrimitiveRoot alpha 3 := by
  simpa [alpha] using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem unity : 1 + alpha + alpha ^ 2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (root3.ne_one (by decide)))
  linear_combination root3.pow_eq_one

private abbrev G := Multiplicative ℂ

private def χ (c : ℂ) : G →* ℂ where
  toFun z := cexp (c * z.toAdd)
  map_one' := by simp
  map_mul' z w := by simp [mul_add, Complex.exp_add]

private theorem chi_inj : Function.Injective χ := by
  intro c d h
  have e : (fun z : ℂ => cexp (c * z)) = (fun z : ℂ => cexp (d * z)) :=
    funext fun z => DFunLike.congr_fun h (Multiplicative.ofAdd z)
  have hc := ((hasDerivAt_id' (0 : ℂ)).const_mul c).cexp
  have hd := ((hasDerivAt_id' (0 : ℂ)).const_mul d).cexp
  rw [e] at hc
  simpa using hc.unique hd

/- 将指数特征标的坐标映射线性延拓到任意函数。有限个因子在该映射下
   只能涉及有限个坐标，即使这些因子本身没有正则性。 -/
private theorem separation {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (x : ℝ) (hx : 0 < x) :
    Separable u x ↔ ∀ ξ ∈ Icc 0 x, u ξ = 0 := by
  classical
  constructor
  · rintro ⟨n, a, b, hab⟩
    have li := linearIndependent_monoidHom G ℂ
    obtain ⟨L, hL⟩ := li.repr.exists_extend
    have hχ (c : ℂ) : L (χ c) = Finsupp.single (χ c) 1 := by
      let v : Submodule.span ℂ (range ((⇑) : (G →* ℂ) → G → ℂ)) :=
        ⟨χ c, Submodule.subset_span ⟨χ c, rfl⟩⟩
      exact (LinearMap.congr_fun hL v).trans (li.repr_eq_single _ v rfl)
    let B (i : Fin n) (z : G) := 3 * z.toAdd ^ 2 * b i z.toAdd
    let S := Finset.univ.biUnion (fun i : Fin n => (L (B i)).support)
    let r (t : ℝ) := I * ((x - t : ℝ) : ℂ)
    have rinj : Function.Injective r := by
      intro t s h
      exact sub_right_injective (Complex.ofReal_injective (mul_left_cancel₀ I_ne_zero h))
    have mem (t : ℝ) (ht : t ∈ Ioo 0 x) (hu' : u t ≠ 0) : χ (r t) ∈ S := by
      have eq : (u t : ℂ) • ((χ (r t) : G → ℂ) +
          alpha • (χ (alpha * r t) : G → ℂ) +
          alpha ^ 2 • (χ (alpha ^ 2 * r t) : G → ℂ)) =
          ∑ i, a i t • B i := by
        funext z
        let k := z.toAdd
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply, B, χ,
          MonoidHom.coe_mk, OneHom.coe_mk]
        change _ = ∑ i, a i t * (3 * k ^ 2 * b i k)
        have e : (∑ i, a i t * (3 * k ^ 2 * b i k)) = 3 * k^2 * ∑ i, a i t * b i k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [e]
        by_cases hk : k = 0
        · simp only [show z.toAdd = 0 from hk, hk, mul_zero, Complex.exp_zero, mul_one,
            unity, zero_pow (by decide : 2 ≠ 0), zero_mul]
        rw [← hab t (Ioo_subset_Icc_self ht) k hk, green, if_neg hk]
        unfold r
        change (u t : ℂ) * (cexp (I * ↑(x - t) * k) + alpha * cexp (alpha * (I * ↑(x - t)) * k) +
          alpha ^ 2 * cexp (alpha ^ 2 * (I * ↑(x - t)) * k)) = _
        rw [show I * ↑(x - t) * k = I * k * ↑(x - t) by ring,
            show alpha * (I * ↑(x - t)) * k = I * alpha * k * ↑(x - t) by ring,
            show alpha^2 * (I * ↑(x - t)) * k = I * alpha^2 * k * ↑(x - t) by ring]
        field_simp
      have rn : r t ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.2.ne'))
      have ne (c : ℂ) (hc : c ≠ 1) : χ (c * r t) ≠ χ (r t) :=
        fun h => hc (mul_right_cancel₀ rn ((chi_inj h).trans (one_mul _).symm))
      have he := congrArg (fun v => L v (χ (r t))) eq
      simp only [map_smul, map_add, map_sum, hχ, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, if_neg (ne alpha (root3.ne_one (by decide))),
        if_neg (ne (alpha^2) (root3.pow_ne_one_of_pos_of_lt (by decide) (by decide))),
        smul_eq_mul, mul_zero, add_zero, Finsupp.finsetSum_apply] at he
      by_contra h
      have hz (i : Fin n) : L (B i) (χ (r t)) = 0 := by
        by_contra hn
        exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hn⟩)
      simp [hz, hu'] at he
    have zero : EqOn u (fun _ => 0) (Ioo 0 x) := by
      intro t ht
      change u t = 0
      by_contra hn
      obtain ⟨l, d, htt, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (inter_mem (Ioo_mem_nhds ht.1 ht.2) ((hu.continuousAt (Ici_mem_nhds ht.1)).eventually_ne hn))
      apply (Ioo_infinite (htt.1.trans htt.2)).image (chi_inj.comp rinj).injOn
      apply S.finite_toSet.subset
      rintro _ ⟨z, hz, rfl⟩
      exact mem z (hsub hz).1 (hsub hz).2
    have he : EqOn (fun t => u (max t 0)) (fun _ => 0) (Ioo 0 x) := by
      intro t ht
      change u (max t 0) = 0
      rw [max_eq_left ht.1.le]
      exact zero ht
    have hc := he.closure (extend_continuous hu) continuous_const
    rw [closure_Ioo hx.ne] at hc
    intro t ht
    simpa only [max_eq_left ht.1] using hc ht
  · intro h
    exact ⟨0, 0, 0, fun t ht k _ => by simp [h t ht]⟩

private theorem real_d (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  simpa using! (ofRealCLM.hasDerivAt (x := x))

private theorem exp_d (r : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (r * t)) (r * cexp (r * x)) x := by
  simpa [mul_comm] using ((real_d x).const_mul r).cexp

private theorem primitive {p : ℝ → ℂ} (hp : Continuous p) (x : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, p s) (p x) x :=
  intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt

private def mode (p : ℝ → ℂ) (r : ℂ) (x : ℝ) :=
  ∫ t in (0 : ℝ)..x, cexp (r * ↑(x - t)) * p t

/- 乘以积分因子 exp(-rx) 后，单个指数模态的导数由微积分基本定理给出。 -/
private theorem mode_d {p : ℝ → ℂ} (hp : Continuous p) (r : ℂ) (x : ℝ) :
    HasDerivAt (mode p r) (r * mode p r x + p x) x := by
  let f (t : ℝ) := cexp (-r * t) * p t
  have eq : mode p r = fun y : ℝ => cexp (r * y) * ∫ t in (0 : ℝ)..y, f t := by
    funext y
    rw [mode, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f]
    rw [← mul_assoc, ← Complex.exp_add, ofReal_sub]
    ring_nf
  rw [eq]
  have h := (exp_d r x).mul (primitive (p := f) (by unfold f; fun_prop) x)
  convert! h using 1
  simp only [f]
  rw [← mul_assoc (cexp _) (cexp _), ← Complex.exp_add, neg_mul, add_neg_cancel,
    Complex.exp_zero]
  ring

private def response (k : ℂ) (p : ℝ → ℂ) (x : ℝ) :=
  ∫ t in (0 : ℝ)..x, green k (x - t) * p t

private def ResponseLaw (k : ℂ) (p : ℝ → ℂ) : Prop :=
  ∃ v w : ℝ → ℂ, v 0 = 0 ∧ w 0 = 0 ∧ ∀ x,
    HasDerivAt (response k p) (v x) x ∧ HasDerivAt v (w x) x ∧
    HasDerivAt w ((I * k)^3 * response k p x - p x) x

private theorem plus {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => f t + g t) := hf.add hg

private theorem zero_response {p : ℝ → ℂ} (hp : Continuous p) : ResponseLaw 0 p := by
  let q (t : ℝ) := (t : ℂ) * p t
  let r (t : ℝ) := (t : ℂ)^2 * p t
  have hq : Continuous q := by unfold q; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, p t
  let Q (x : ℝ) := ∫ t in (0 : ℝ)..x, q t
  let R (x : ℝ) := ∫ t in (0 : ℝ)..x, r t
  have eq : response 0 p = fun x : ℝ =>
      (-(x : ℂ)^2 / 2) * P x + (x : ℂ) * Q x + (-1/2) * R x := by
    funext x
    unfold response P Q R
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add ((hp.const_mul _).intervalIntegrable _ _)
        ((hq.const_mul _).intervalIntegrable _ _),
      ← intervalIntegral.integral_add
        ((plus (hp.const_mul _) (hq.const_mul _)).intervalIntegrable _ _)
        ((hr.const_mul _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [green, if_true, ofReal_sub, q, r]
    ring
  refine ⟨fun x => -(x : ℂ) * P x + Q x, fun x => -P x,
    by simp [P, Q], by simp [P], fun x => ?_⟩
  rw [eq]
  have hP : HasDerivAt P (p x) x := primitive hp x
  have hQ : HasDerivAt Q (q x) x := primitive hq x
  have hR : HasDerivAt R (r x) x := primitive hr x
  refine ⟨?_, ?_, ?_⟩
  · convert! (((((real_d x).pow 2).neg.div_const 2).mul hP).add
      ((real_d x).mul hQ)).add (hR.const_mul (-1/2)) using 1
    simp only [q, r, Pi.neg_apply, Pi.pow_apply]
    ring
  · convert! (((real_d x).neg.mul hP).add hQ) using 1
    simp only [q, Pi.neg_apply]
    ring
  · simpa using! hP.neg

private theorem response_eq {p : ℝ → ℂ} (hp : Continuous p) {k : ℂ} (hk : k ≠ 0) :
    response k p = fun x => 1 / (3 * k^2) *
      (mode p (I * k) x + alpha * mode p (I * alpha * k) x +
        alpha^2 * mode p (I * alpha^2 * k) x) := by
  funext x
  have h (r : ℂ) : Continuous (fun t : ℝ => cexp (r * ↑(x - t)) * p t) := by fun_prop
  unfold mode response
  rw [← intervalIntegral.integral_const_mul alpha, ← intervalIntegral.integral_const_mul (alpha^2),
    ← intervalIntegral.integral_add ((h _).intervalIntegrable _ _)
      (((h _).const_mul _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add
      ((plus (h _) ((h _).const_mul _)).intervalIntegrable _ _)
      (((h _).const_mul _).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [green, if_neg hk]
  ring

/- 三个模态相加。单位根恒等式使前两次求导的边界项相消，
   第三次求导恰好留下 -p(x)。 -/
private theorem nonzero_response {p : ℝ → ℂ} (hp : Continuous p) {k : ℂ} (hk : k ≠ 0) :
    ResponseLaw k p := by
  let a := I * k
  let b := I * alpha * k
  let c := I * alpha^2 * k
  let q := 1 / (3 * k^2)
  have hb : b^3 = a^3 := by simp [b, a, mul_pow, root3.pow_eq_one]
  have hc : c^3 = a^3 := by
    have e : (alpha^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, root3.pow_eq_one, one_pow]
    simp only [c, a, mul_pow, e, mul_one]
  have h1 : a + alpha * b + alpha^2 * c = 0 := by
    unfold a b c
    linear_combination I * k * unity + I * k * alpha * root3.pow_eq_one
  have h2 : q * (a^2 + alpha * b^2 + alpha^2 * c^2) = -1 := by
    have e : a^2 + alpha * b^2 + alpha^2 * c^2 = -3 * k^2 := by
      simp only [a, b, c, mul_pow, I_sq]
      linear_combination -(alpha^3 + 2) * k^2 * root3.pow_eq_one
    rw [e]
    unfold q
    field_simp
  let A := mode p a
  let B := mode p b
  let C := mode p c
  let v (x : ℝ) := q * (a * A x + alpha * b * B x + alpha^2 * c * C x)
  let w (x : ℝ) := q * (a^2 * A x + alpha * b^2 * B x + alpha^2 * c^2 * C x)
  refine ⟨v, w, by simp [v, A, B, C, mode], by simp [w, A, B, C, mode], fun x => ?_⟩
  have H : response k p = fun t => q * (A t + alpha * B t + alpha^2 * C t) :=
    response_eq hp hk
  have hA : HasDerivAt A (a * A x + p x) x := mode_d hp a x
  have hB : HasDerivAt B (b * B x + p x) x := mode_d hp b x
  have hC : HasDerivAt C (c * C x + p x) x := mode_d hp c x
  rw [H]
  refine ⟨?_, ?_, ?_⟩
  · convert! ((hA.add (hB.const_mul alpha)).add (hC.const_mul (alpha^2))).const_mul q using 1
    unfold v
    linear_combination -q * p x * unity
  · convert! (((hA.const_mul a).add (hB.const_mul (alpha * b))).add
      (hC.const_mul (alpha^2 * c))).const_mul q using 1
    unfold w
    linear_combination -q * p x * h1
  · convert! (((hA.const_mul (a^2)).add (hB.const_mul (alpha * b^2))).add
      (hC.const_mul (alpha^2 * c^2))).const_mul q using 1
    change a^3 * _ - _ = _
    linear_combination -p x * h2 - q * alpha * B x * hb - q * alpha^2 * C x * hc

private theorem forced {p : ℝ → ℂ} (hp : Continuous p) (k : ℂ) (j : Fin 3) :
    ∃ f v w : ℝ → ℂ, (∀ x : ℝ, f x = cexp (rate k j * x) + response k p x) ∧
      f 0 = 1 ∧ v 0 = rate k j ∧ w 0 = rate k j ^ 2 ∧ ∀ x : ℝ,
      HasDerivAt f (v x) x ∧ HasDerivAt v (w x) x ∧
      HasDerivAt w ((I * k)^3 * f x - p x) x := by
  have hl : ResponseLaw k p := by
    by_cases hk : k = 0
    · subst k; exact zero_response hp
    · exact nonzero_response hp hk
  obtain ⟨v, w, hv, hw, hd⟩ := hl
  let r := rate k j
  have hr : r^3 = (I * k)^3 := by
    have e : (alpha ^ (j : ℕ))^3 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, root3.pow_eq_one, one_pow]
    simp only [r, rate, mul_pow, e, mul_one]
  refine ⟨fun x => cexp (r * x) + response k p x,
    fun x => r * cexp (r * x) + v x, fun x => r^2 * cexp (r * x) + w x,
    fun _ => rfl, by simp [response], by simp [hv, r], by simp [hw, r], fun x => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hd x
  refine ⟨(exp_d r x).add h0, ?_, ?_⟩
  · convert! (((exp_d r x).const_mul r).add h1) using 1
    ring
  · convert! (((exp_d r x).const_mul (r^2)).add h2) using 1
    linear_combination -cexp (r * x) * hr

/- 固定源项 p = uψ。先对常系数受迫系统应用唯一性，就从给定初值的
   微分方程推出积分公式。反向则把积分公式代回已计算的导数。 -/
private theorem reformulate {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (k : ℂ) (j : Fin 3)
    (ψ : ℝ → ℂ) (hψ : ContinuousOn ψ (Ici 0)) : IVP u k j ψ ↔ Volterra u k j ψ := by
  let p (t : ℝ) := (u (max t 0) : ℂ) * ψ (max t 0)
  have hp : Continuous p := by
    have h : Continuous (fun t : ℝ => ψ (max t 0)) :=
      hψ.comp_continuous (by fun_prop : Continuous (fun t : ℝ => max t 0))
        (fun t => mem_Ici.mpr (le_max_right t 0))
    exact (ofRealCLM.continuous.comp (extend_continuous hu)).mul h
  have pe (t : ℝ) (ht : 0 ≤ t) : p t = (u t : ℂ) * ψ t := by simp [p, max_eq_left ht]
  obtain ⟨f, v, w, he, hf0, hv0, hw0, hf⟩ := forced hp k j
  have eq : Volterra u k j ψ ↔ EqOn ψ f (Ici 0) := by
    have e (x : ℝ) (hx : 0 ≤ x) : f x = cexp (rate k j * x) +
        ∫ t in (0 : ℝ)..x, green k (x - t) * ((u t : ℂ) * ψ t) := by
      rw [he, response]
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx]
      intro t ht
      simp only [pe t ht.1]
    exact ⟨fun h x hx => (h x hx).trans (e x hx).symm, fun h x hx => (h hx).trans (e x hx)⟩
  rw [eq]
  constructor
  · rintro ⟨y, z, h0, hy, hz, hd⟩
    let a := (I * k)^3
    let F (t : ℝ) := field3 a (p t)
    let Y (t : ℝ) := (ψ t, y t, z t)
    let Z (t : ℝ) := (f t, v t, w t)
    have hY (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt Y (F t (Y t)) (Ici 0) t := by
      obtain ⟨h1, h2, h3⟩ := hd t ht
      rw [sub_mul, ← pe t ht] at h3
      exact h1.prodMk (h2.prodMk h3)
    have hZ (t : ℝ) : HasDerivAt Z (F t (Z t)) t := by
      obtain ⟨h1,h2,h3⟩ := hf t
      exact h1.prodMk (h2.prodMk h3)
    have hL (t : ℝ) : LipschitzWith (max 1 ‖a‖₊) (F t) :=
      field_lip _ _ _ (le_max_left ..) (by exact_mod_cast le_max_right (1 : ℝ≥0) ‖a‖₊)
    intro x hx
    have h : EqOn Y Z (Icc 0 x) := by
      apply ODE_solution_unique hL
      · exact fun t ht => ((hY t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
      · exact fun t ht => (hY t ht.1).mono (Ici_subset_Ici.mpr ht.1)
      · exact fun t _ => (hZ t).continuousAt.continuousWithinAt
      · exact fun t _ => (hZ t).hasDerivWithinAt
      · simp [Y, Z, h0, hy, hz, hf0, hv0, hw0]
    exact congrArg Prod.fst (h (right_mem_Icc.mpr hx))
  · intro h
    refine ⟨v, w, (h (mem_Ici.mpr le_rfl)).trans hf0, hv0, hw0, fun x hx => ?_⟩
    obtain ⟨h1,h2,h3⟩ := hf x
    refine ⟨h1.hasDerivWithinAt.congr (fun _ ht => h ht) (h hx), h2.hasDerivWithinAt, ?_⟩
    rw [pe x hx, ← h hx, ← sub_mul] at h3
    exact h3.hasDerivWithinAt

end Edition
end

theorem OMA.solution : type_of% @OMA.S_mo_468110_c2.main := by
  intro u hu hd
  refine ⟨fun k j => ?_, Edition.separation hu.continuousOn⟩
  have he := Edition.reformulate hu.continuousOn k j
  obtain ⟨ψ, hψ, hivp, huniq⟩ := Edition.exists_ivp hu.continuousOn hd k j
  exact ⟨⟨ψ, hψ, hivp, (he ψ hψ).mp hivp,
    fun φ hφ hv => huniq φ ((he φ hφ).mpr hv)⟩, he⟩
