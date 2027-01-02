import OMAStatements.S_arxiv_1811_05300_c2
import Mathlib

namespace C1811
open OMA.S_arxiv_1811_05300_c2
open MeasureTheory

/-- continuity of the parametric integral -/
lemma cont_int {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun q : ℝ × ℝ => ∫ x in (0 : ℝ)..q.2, f q.1 x := by
  have : Continuous (Function.uncurry fun (q : ℝ × ℝ) x => f q.1 x) :=
    hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous this continuous_snd

lemma d_time {f f' : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f'))
    (h : ∀ s x, HasDerivAt (fun s => f s x) (f' s x) s) (t b : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..b, f s x) (∫ x in (0 : ℝ)..b, f' t x) t := by
  have hs : ∀ (g : ℝ → ℝ → ℝ), Continuous (Function.uncurry g) → ∀ s, Continuous (g s) := fun g hg s =>
    hg.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_uIcc (a := (0:ℝ)) (b := b))).exists_bound_of_continuousOn
    hf'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (s := Set.Icc (t - 1) (t + 1)) (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s => (hs f hf s).aestronglyMeasurable)
    ((hs f hf t).intervalIntegrable _ _) (hs f' hf' t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s hs' => hC (s, x) ⟨hs', Set.uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun x _ s _ => h s x)).2

lemma leib {f f' : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f'))
    (h : ∀ s x, HasDerivAt (fun s => f s x) (f' s x) s) (a c t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..(a + c * s), f s x)
      ((∫ x in (0 : ℝ)..(a + c * t), f' t x) + c * f t (a + c * t)) t := by
  have hs : ∀ s, Continuous (f s) := fun s => hf.comp (continuous_const.prodMk continuous_id)
  have h2 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t, a + c * t))
    (f := fun s b => ∫ x in (0 : ℝ)..b, f s x)
    (f₁ := fun s b => ContinuousLinearMap.toSpanSingleton ℝ (∫ x in (0 : ℝ)..b, f' s x))
    (f₂ := fun s b => ContinuousLinearMap.toSpanSingleton ℝ (f s b))
    (Filter.Eventually.of_forall fun v => (d_time hf hf' h v.1 v.2).hasFDerivAt)
    (Filter.Eventually.of_forall fun v => (intervalIntegral.integral_hasDerivAt_right ((hs v.1).intervalIntegrable _ _)
      ((hs v.1).stronglyMeasurableAtFilter _ _) (hs v.1).continuousAt).hasFDerivAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp (cont_int hf')).continuousAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hf).continuousAt)
  have h3 : HasDerivAt (fun s : ℝ => (s, a + c * s)) (1, c) t := by
    refine (hasDerivAt_id t).prodMk ?_
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  have := h2.hasFDerivAt.comp_hasDerivAt t h3
  refine HasDerivAt.congr_deriv this ?_
  change (1 : ℝ) • (∫ x in (0 : ℝ)..(a + c * t), f' t x) + c • f t (a + c * t) = _
  simp

/-! Step profiles with four moving jumps. -/

noncomputable def st (σ : Fin 4 → ℝ) (v : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  if x ≤ σ 0 then v 0 else if x ≤ σ 1 then v 1 else if x ≤ σ 2 then v 2 else if x ≤ σ 3 then v 3 else v 4

lemma st_comp (σ v) (G : ℝ → ℝ) (x : ℝ) : G (st σ v x) = st σ (fun i => G (v i)) x := by
  unfold st; split_ifs <;> rfl

lemma st_comp2 (σ v w) (G : ℝ → ℝ → ℝ) (x : ℝ) : G (st σ v x) (st σ w x) = st σ (fun i => G (v i) (w i)) x := by
  unfold st; split_ifs <;> rfl

def Ord (σ : Fin 4 → ℝ) : Prop := 0 ≤ σ 0 ∧ σ 0 ≤ σ 1 ∧ σ 1 ≤ σ 2 ∧ σ 2 ≤ σ 3 ∧ σ 3 ≤ 1

lemma Ord.mem {σ} (h : Ord σ) (i : Fin 4) : σ i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  fin_cases i <;> constructor <;> simp <;> linarith

lemma st_tel {σ} (h : Ord σ) (v : Fin 5 → ℝ) (x : ℝ) :
    st σ v x = ∑ i : Fin 4, (v i.castSucc - v i.succ) * (if x ≤ σ i then 1 else 0) + v 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    show (Fin.castSucc (2 : Fin 4)) = 2 from rfl, show (Fin.castSucc (3 : Fin 4)) = 3 from rfl,
    show (Fin.succ (2 : Fin 4)) = 3 from rfl, show (Fin.succ (3 : Fin 4)) = 4 from rfl]
  unfold st
  split_ifs <;> first | (exfalso; linarith) | ring

lemma int_J {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x => g x * (if x ≤ s then 1 else 0)) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, g x * (if x ≤ s then 1 else 0) = ∫ x in (0 : ℝ)..s, g x := by
  have e : (fun x => g x * (if x ≤ s then 1 else 0)) = Set.indicator {x | x ≤ s} g := by
    funext x; simp [Set.indicator_apply]
  rw [e]
  refine ⟨?_, intervalIntegral.integral_indicator hs⟩
  have := hg.intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegrable_iff] at this ⊢
  exact this.indicator measurableSet_Iic

lemma int_st {g : ℝ → ℝ} (hg : Continuous g) {σ} (h : Ord σ) (v : Fin 5 → ℝ) :
    IntervalIntegrable (fun x => g x * st σ v x) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, g x * st σ v x =
      ∑ i : Fin 4, (v i.castSucc - v i.succ) * (∫ x in (0 : ℝ)..σ i, g x) + v 4 * ∫ x in (0 : ℝ)..1, g x := by
  have e : (fun x => g x * st σ v x) = fun x => ∑ i : Fin 4, (v i.castSucc - v i.succ) * (g x * (if x ≤ σ i then 1 else 0))
      + v 4 * g x := by
    funext x; rw [st_tel h, mul_add, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have i1 : ∀ i ∈ Finset.univ, IntervalIntegrable (fun x => (v (Fin.castSucc i) - v (Fin.succ i)) * (g x * (if x ≤ σ i then 1 else 0))) volume 0 1 :=
    fun i _ => (int_J hg (h.mem i)).1.const_mul _
  have i2 : IntervalIntegrable (fun x => v 4 * g x) volume 0 1 := (hg.const_mul (v 4)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => ∑ i : Fin 4, (v i.castSucc - v i.succ) * (g x * (if x ≤ σ i then 1 else 0))) volume 0 1 := by
    have := IntervalIntegrable.sum Finset.univ i1
    have e0 : (fun x => ∑ i : Fin 4, (v i.castSucc - v i.succ) * (g x * (if x ≤ σ i then 1 else 0))) =
        ∑ i : Fin 4, fun x => (v i.castSucc - v i.succ) * (g x * (if x ≤ σ i then 1 else 0)) := by
      funext x; simp
    rw [e0]; exact this
  rw [e]
  refine ⟨i3.add i2, ?_⟩
  rw [intervalIntegral.integral_add i3 i2, intervalIntegral.integral_finsetSum i1, intervalIntegral.integral_const_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul, (int_J hg (h.mem i)).2]

def mv (a c : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ := fun i => a i + c i * t

lemma weak {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {a c : Fin 4 → ℝ} {v w : Fin 5 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ho : ∀ s ∈ Set.Icc 0 t, Ord (mv a c s))
    (hRH : ∀ i : Fin 4, (v i.castSucc - v i.succ) * c i = -(w i.castSucc - w i.succ)) :
    (∫ x in (0 : ℝ)..1, φ t x * st (mv a c t) v x) - ∫ x in (0 : ℝ)..1, φ 0 x * st (mv a c 0) v x =
      (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1,
        (deriv (fun s' => φ s' x) s * st (mv a c s) v x - deriv (φ s) x * st (mv a c s) w x))
      + ∫ s in (0 : ℝ)..t, (w 4 * φ s 1 - w 0 * φ s 0) := by
  have hd := hφ.differentiable one_ne_zero
  have ht1 : ∀ s x, HasDerivAt (fun s => φ s x) (fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)) s := fun s x =>
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry φ) (f := fun s => (s, x)) s (hd (s, x)).hasFDerivAt ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hx1 : ∀ s x, HasDerivAt (φ s) (fderiv ℝ (Function.uncurry φ) (s, x) (0, 1)) x := fun s x =>
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry φ) (f := fun x => (s, x)) x (hd (s, x)).hasFDerivAt ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))
  simp_rw [fun s x => (ht1 s x).deriv, fun s x => (hx1 s x).deriv]
  have hfd := hφ.continuous_fderiv one_ne_zero
  have c1 : Continuous (Function.uncurry fun s x => fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)) := hfd.clm_apply continuous_const
  have c2 : Continuous (Function.uncurry fun s x => fderiv ℝ (Function.uncurry φ) (s, x) (0, 1)) := hfd.clm_apply continuous_const
  generalize hA : (fun s x => fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)) = φt at c1
  generalize hB : (fun s x => fderiv ℝ (Function.uncurry φ) (s, x) (0, 1)) = φx at c2
  have hA' : ∀ s x, fderiv ℝ (Function.uncurry φ) (s, x) (1, 0) = φt s x := fun s x => by rw [← hA]
  have hB' : ∀ s x, fderiv ℝ (Function.uncurry φ) (s, x) (0, 1) = φx s x := fun s x => by rw [← hB]
  simp only [hA', hB'] at ht1 hx1 ⊢
  have c0 := hφ.continuous
  have hs : ∀ (g : ℝ → ℝ → ℝ), Continuous (Function.uncurry g) → ∀ s, Continuous (g s) := fun g hg s =>
    hg.comp (continuous_const.prodMk continuous_id)
  have hsσ : ∀ (g : ℝ → ℝ → ℝ), Continuous (Function.uncurry g) → ∀ (α β : ℝ), Continuous fun s => g s (α + β * s) :=
    fun g hg α β => hg.comp (continuous_id.prodMk (by fun_prop))
  let K : ℝ → ℝ := fun s => ∑ i : Fin 4, (v i.castSucc - v i.succ) * ((∫ x in (0 : ℝ)..(a i + c i * s), φt s x)
    + c i * φ s (a i + c i * s)) + v 4 * ∫ x in (0 : ℝ)..1, φt s x
  have hK : Continuous K := by
    refine Continuous.add (continuous_finsetSum _ fun i _ => continuous_const.mul (Continuous.add ?_ (continuous_const.mul (hsσ _ c0 _ _))))
      (continuous_const.mul ?_)
    · exact (cont_int c1).comp (continuous_id.prodMk (by fun_prop : Continuous fun s : ℝ => a i + c i * s))
    · exact (cont_int c1).comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  have hH : ∀ s, HasDerivAt (fun s => ∑ i : Fin 4, (v i.castSucc - v i.succ) * (∫ x in (0 : ℝ)..(a i + c i * s), φ s x)
      + v 4 * ∫ x in (0 : ℝ)..1, φ s x) (K s) s := by
    intro s
    refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ => (leib c0 c1 ht1 _ _ s).const_mul _) ((d_time c0 c1 ht1 s 1).const_mul _)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hH s) (hK.intervalIntegrable _ _)
  rw [(int_st (hs φ c0 t) (ho t ⟨ht, le_rfl⟩) v).2, (int_st (hs φ c0 0) (ho 0 ⟨le_rfl, ht⟩) v).2]
  have hb : Continuous fun s => w 4 * φ s 1 - w 0 * φ s 0 :=
    (continuous_const.mul (c0.comp (continuous_id.prodMk continuous_const))).sub
      (continuous_const.mul (c0.comp (continuous_id.prodMk continuous_const)))
  have hin : ∀ s ∈ Set.uIcc 0 t, (∫ x in (0 : ℝ)..1, (φt s x * st (mv a c s) v x - φx s x * st (mv a c s) w x))
      = K s - (w 4 * φ s 1 - w 0 * φ s 0) := by
    intro s hs'
    rw [Set.uIcc_of_le ht] at hs'
    have o := ho s hs'
    have e1 := int_st (hs φt c1 s) o v
    have e2 := int_st (hs φx c2 s) o w
    have e3 : ∀ b, ∫ x in (0 : ℝ)..b, φx s x = φ s b - φ s 0 := fun b =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx1 s x) ((hs φx c2 s).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub e1.1 e2.1, e1.2, e2.2]
    simp only [e3, K, mv]
    have r0 := hRH 0
    have r1 := hRH 1
    have r2 := hRH 2
    have r3 := hRH 3
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (Fin.castSucc (2 : Fin 4)) = 2 from rfl, show (Fin.castSucc (3 : Fin 4)) = 3 from rfl,
      show (Fin.succ (2 : Fin 4)) = 3 from rfl, show (Fin.succ (3 : Fin 4)) = 4 from rfl] at r0 r1 r2 r3 ⊢
    linear_combination (-φ s (a 0 + c 0 * s)) * r0 - φ s (a 1 + c 1 * s) * r1 - φ s (a 2 + c 2 * s) * r2 - φ s (a 3 + c 3 * s) * r3
  rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_sub (hK.intervalIntegrable _ _) (hb.intervalIntegrable _ _), hF]
  simp only [mv]
  ring

lemma st_meas (a c : Fin 4 → ℝ) (v : Fin 5 → ℝ) : Measurable (Function.uncurry fun t x => st (mv a c t) v x) := by
  have h : ∀ i, MeasurableSet {q : ℝ × ℝ | q.2 ≤ mv a c q.1 i} := fun i =>
    measurableSet_le measurable_snd (by unfold mv; fun_prop)
  exact Measurable.ite (h 0) measurable_const (Measurable.ite (h 1) measurable_const
    (Measurable.ite (h 2) measurable_const (Measurable.ite (h 3) measurable_const measurable_const)))

lemma st_bd (σ v x) : |st σ v x| ≤ |v 0| + |v 1| + |v 2| + |v 3| + |v 4| := by
  have h0 := abs_nonneg (v 0)
  have h1 := abs_nonneg (v 1)
  have h2 := abs_nonneg (v 2)
  have h3 := abs_nonneg (v 3)
  have h4 := abs_nonneg (v 4)
  unfold st; split_ifs <;> linarith

lemma st_memLp (a c : Fin 4 → ℝ) (v : Fin 5 → ℝ) (t : ℝ) : MemLp (st (mv a c t) v) 2 (volume.restrict (Set.Icc 0 1)) :=
  MemLp.of_bound ((st_meas a c v).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun x => st_bd _ v x)

lemma st_lip {φ : ℝ → ℝ} (hφ : Continuous φ) (a c : Fin 4 → ℝ) (v : Fin 5 → ℝ) {T : ℝ}
    (ho : ∀ s ∈ Set.Icc 0 T, Ord (mv a c s)) :
    ∃ K, LipschitzOnWith K (fun t => ∫ x in (0 : ℝ)..1, φ x * st (mv a c t) v x) (Set.Icc 0 T) := by
  let h' : ℝ → ℝ := fun t => ∑ i : Fin 4, (v i.castSucc - v i.succ) * (φ (a i + c i * t) * c i)
  have hc : Continuous h' := continuous_finsetSum _ fun i _ => by fun_prop
  have hd : ∀ t, HasDerivAt (fun t => ∑ i : Fin 4, (v i.castSucc - v i.succ) * (∫ x in (0 : ℝ)..(a i + c i * t), φ x)
      + v 4 * ∫ x in (0 : ℝ)..1, φ x) (h' t) t := by
    intro t
    refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_)
    have h1 : HasDerivAt (fun t => a i + c i * t) (c i) t := by
      simpa using ((hasDerivAt_id t).const_mul (c i)).const_add (a i)
    exact (intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 (a i + c i * t))
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt).comp t h1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C.toNNReal, ?_⟩
  have := (convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := C.toNNReal)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (hC t ht).trans (Real.le_coe_toNNReal C))
  intro s hs t ht
  have h2 := this hs ht
  dsimp only at h2 ⊢
  rw [(int_st hφ (ho s hs) v).2, (int_st hφ (ho t ht) v).2]
  exact h2

lemma sol {T : ℝ} {τ F r₀ p₀ : ℝ → ℝ} {b : ℝ} {a c : Fin 4 → ℝ} {r p : Fin 5 → ℝ}
    (hr0 : st a r =ᵐ[volume.restrict (Set.Icc 0 1)] r₀) (hp0 : st a p =ᵐ[volume.restrict (Set.Icc 0 1)] p₀)
    (ho : ∀ s ∈ Set.Icc 0 T, Ord (mv a c s))
    (h1 : ∀ i : Fin 4, (r i.castSucc - r i.succ) * c i = -(p i.castSucc - p i.succ))
    (h2 : ∀ i : Fin 4, (p i.castSucc - p i.succ) * c i = -(τ (r i.castSucc) - τ (r i.succ)))
    (hp : p 0 = 0) (hb : τ (r 4) = b)
    (hE : ∑ i : Fin 4, ((p i.castSucc ^ 2 / 2 + F (r i.castSucc)) - (p i.succ ^ 2 / 2 + F (r i.succ))
      - b * (r i.castSucc - r i.succ)) * c i ≤ 0) :
    IsThermodynamicSolution T τ F (fun _ => b) r₀ p₀ (fun t => st (mv a c t) r) (fun t => st (mv a c t) p) := by
  have hm0 : mv a c 0 = a := by funext i; simp [mv]
  have hae : ∀ {f g : ℝ → ℝ}, f =ᵐ[volume.restrict (Set.Icc 0 1)] g → ∀ G : ℝ → ℝ → ℝ,
      ∫ x in (0 : ℝ)..1, G x (g x) = ∫ x in (0 : ℝ)..1, G x (f x) := by
    intro f g h G
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  refine ⟨st_meas a c r, st_meas a c p, ⟨(|r 0 ^ 2 + p 0 ^ 2| + |r 1 ^ 2 + p 1 ^ 2| + |r 2 ^ 2 + p 2 ^ 2|
      + |r 3 ^ 2 + p 3 ^ 2| + |r 4 ^ 2 + p 4 ^ 2|), fun t _ => ⟨st_memLp a c r t, st_memLp a c p t, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [fun x => st_comp2 (mv a c t) r p (fun y z => y ^ 2 + z ^ 2) x]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := st (mv a c t) fun i => r i ^ 2 + p i ^ 2) (fun x _ => st_bd _ _ x)
    rw [sub_zero, abs_one, mul_one] at this
    simpa using (le_abs_self _).trans this
  · simpa [hm0] using hr0
  · simpa [hm0] using hp0
  · intro φ hφ h0 t ht
    have := weak hφ (v := r) (w := p) ht.1 (fun s hs => ho s ⟨hs.1, hs.2.trans ht.2⟩) h1
    rw [hm0, ← hae hr0 (fun x y => φ 0 x * y)] at this
    rw [this]
    simp [h0, hp]
  · intro φ hφ h0 t ht
    have := weak hφ (v := p) (w := fun i => τ (r i)) ht.1 (fun s hs => ho s ⟨hs.1, hs.2.trans ht.2⟩) h2
    rw [hm0, ← hae hp0 (fun x y => φ 0 x * y)] at this
    rw [this]
    simp only [st_comp, h0, hb, mul_zero, sub_zero, mul_comm b]
  · intro φ hφ
    obtain ⟨K1, hK1⟩ := st_lip hφ.continuous a c r ho
    obtain ⟨K2, hK2⟩ := st_lip hφ.continuous a c p ho
    exact ⟨max K1 K2, hK1.weaken (le_max_left _ _), hK2.weaken (le_max_right _ _)⟩
  · intro t ht
    have h00 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have key : ∀ (v : Fin 5 → ℝ), (∫ x in (0 : ℝ)..1, st (mv a c t) v x) - ∫ x in (0 : ℝ)..1, st a v x
        = t * ∑ i : Fin 4, (v i.castSucc - v i.succ) * c i := by
      intro v
      have e1 := (int_st (g := fun _ => 1) continuous_const (ho t ht) v).2
      have e2 := (int_st (g := fun _ => 1) continuous_const (ho 0 h00) v).2
      simp only [one_mul, hm0, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at e1 e2
      rw [e1, e2, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mv]; ring
    have k1 := key (fun i => p i ^ 2 / 2 + F (r i))
    have k2 := key r
    have f0 : freeEnergy F r₀ p₀ = ∫ x in (0 : ℝ)..1, st a (fun i => p i ^ 2 / 2 + F (r i)) x := by
      unfold freeEnergy
      rw [hae hr0 (fun x y => p₀ x ^ 2 / 2 + F y), hae hp0 (fun x y => y ^ 2 / 2 + F (st a r x))]
      simp_rw [fun x => st_comp2 a p r (fun y z => y ^ 2 / 2 + F z) x]
    have f1 : freeEnergy F (st (mv a c t) r) (st (mv a c t) p) = ∫ x in (0 : ℝ)..1, st (mv a c t) (fun i => p i ^ 2 / 2 + F (r i)) x := by
      unfold freeEnergy
      simp_rw [fun x => st_comp2 (mv a c t) p r (fun y z => y ^ 2 / 2 + F z) x]
    have w1 : work (fun _ => b) r₀ (fun t => st (mv a c t) r) t = b * ((∫ x in (0 : ℝ)..1, st (mv a c t) r x) - ∫ x in (0 : ℝ)..1, st a r x) := by
      unfold work
      rw [hae hr0 (fun _ y => y)]
      simp; ring
    change freeEnergy F (st (mv a c t) r) (st (mv a c t) p) - _ ≤ _
    rw [f0, f1, w1, k1, k2]
    have := mul_le_mul_of_nonneg_left hE ht.1
    have e : ∑ i : Fin 4, ((p i.castSucc ^ 2 / 2 + F (r i.castSucc)) - (p i.succ ^ 2 / 2 + F (r i.succ))
      - b * (r i.castSucc - r i.succ)) * c i = (∑ i : Fin 4, ((p i.castSucc ^ 2 / 2 + F (r i.castSucc)) - (p i.succ ^ 2 / 2 + F (r i.succ))) * c i)
        - b * ∑ i : Fin 4, (r i.castSucc - r i.succ) * c i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at this
    linarith

/-! The explicit tension. -/

noncomputable def S (r : ℝ) : ℝ := √(1 + r ^ 2)

lemma S_sq (r : ℝ) : S r ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
lemma S_pos (r : ℝ) : 0 < S r := Real.sqrt_pos.2 (by positivity)
lemma S_one (r : ℝ) : 1 ≤ S r := by nlinarith [S_sq r, S_pos r, sq_nonneg r]
lemma S_eq {r s : ℝ} (hs : 0 ≤ s) (h : s ^ 2 = 1 + r ^ 2) : S r = s := by
  unfold S; rw [← h, Real.sqrt_sq hs]
lemma S_gt (r : ℝ) : |r| < S r := abs_lt_of_sq_lt_sq (by rw [S_sq]; linarith) (S_pos r).le

lemma S_deriv (r : ℝ) : HasDerivAt S (r / S r) r := by
  have h : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have := h.sqrt (by positivity)
  refine this.congr_deriv ?_
  unfold S; field_simp

noncomputable def τ0 (r : ℝ) : ℝ := 2 * r + S r - 1
noncomputable def F0 (r : ℝ) : ℝ := r ^ 2 + (r * S r + Real.arsinh r) / 2 - r

lemma τ0_deriv (r : ℝ) : HasDerivAt τ0 (2 + r / S r) r := by
  have := (((hasDerivAt_id r).const_mul 2).add (S_deriv r)).sub_const 1
  exact this.congr_deriv (by ring)

lemma F0_deriv (r : ℝ) : HasDerivAt F0 (τ0 r) r := by
  have h1 := Real.hasDerivAt_arsinh r
  have h2 := (((hasDerivAt_pow 2 r).add ((((hasDerivAt_id r).mul (S_deriv r)).add h1).div_const 2))).sub (hasDerivAt_id r)
  refine h2.congr_deriv ?_
  have h3 : (√(1 + r ^ 2))⁻¹ = 1 / S r := by unfold S; rw [one_div]
  rw [h3]
  have := (S_pos r).ne'
  unfold τ0
  simp only [id]
  field_simp
  rw [S_sq]
  push_cast
  ring_nf
  nlinarith [S_sq r]

lemma d2 (r : ℝ) : HasDerivAt (fun r => 2 + r / S r) (1 / S r ^ 3) r := by
  have h0 := (S_pos r).ne'
  refine (((hasDerivAt_id r).div (S_deriv r) h0).const_add 2).congr_deriv ?_
  simp only [id]
  field_simp
  linear_combination S_sq r

lemma d3 (r : ℝ) : HasDerivAt (fun r => 1 / S r ^ 3) (-3 * r / S r ^ 5) r := by
  have h0 := (S_pos r).ne'
  refine ((hasDerivAt_const r (1 : ℝ)).div ((S_deriv r).pow 3) (pow_ne_zero _ h0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

lemma min0 {f f' : ℝ → ℝ} (h : ∀ r, HasDerivAt f (f' r) r) (h1 : ∀ r, 0 ≤ r → 0 ≤ f' r) (h2 : ∀ r, r ≤ 0 → f' r ≤ 0) (r : ℝ) :
    f 0 ≤ f r := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun r => (h r).continuousAt
  have hd : Differentiable ℝ f := fun r => (h r).differentiableAt
  rcases le_total 0 r with hr | hr
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn hd.differentiableOn (fun x hx => ?_) (Set.self_mem_Ici) hr hr
    rw [(h x).deriv]; rw [interior_Ici] at hx; exact h1 x (le_of_lt hx)
  · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hc.continuousOn hd.differentiableOn (fun x hx => ?_) hr (Set.self_mem_Iic) hr
    rw [(h x).deriv]; rw [interior_Iic] at hx; exact h2 x (le_of_lt hx)

lemma F0_zero : F0 0 = 0 := by simp [F0]

lemma F0_lo (r : ℝ) : 1 / 2 * r ^ 2 ≤ F0 r := by
  have := min0 (f := fun r => F0 r - 1 / 2 * r ^ 2) (f' := fun r => τ0 r - r)
    (fun r => ((F0_deriv r).sub ((hasDerivAt_pow 2 r).const_mul (1/2))).congr_deriv (by push_cast; ring))
    (fun r hr => by have := S_one r; unfold τ0; linarith)
    (fun r hr => by
      have : S r ≤ 1 - r := abs_le_of_sq_le_sq' (by rw [S_sq]; nlinarith) (by linarith) |>.2
      unfold τ0; linarith) r
  simp only [F0_zero] at this
  linarith

lemma F0_hi (r : ℝ) : F0 r ≤ 3 / 2 * r ^ 2 := by
  have := min0 (f := fun r => 3 / 2 * r ^ 2 - F0 r) (f' := fun r => 3 * r - τ0 r)
    (fun r => (((hasDerivAt_pow 2 r).const_mul (3/2)).sub (F0_deriv r)).congr_deriv (by push_cast; ring))
    (fun r hr => by
      have : S r ≤ 1 + r := abs_le_of_sq_le_sq' (by rw [S_sq]; nlinarith) (by linarith) |>.2
      unfold τ0; linarith)
    (fun r hr => by have := S_one r; unfold τ0; linarith) r
  simp only [F0_zero] at this
  linarith

lemma S_cont : Continuous S := continuous_iff_continuousAt.2 fun r => (S_deriv r).continuousAt

lemma adm {e : ℝ} (he : 0 < e) : AdmissibleTension (fun r => e ^ 2 * τ0 r) (fun r => e ^ 2 * F0 r) (e ^ 2) (3 * e ^ 2) := by
  have h1 : deriv (fun r => e ^ 2 * τ0 r) = fun r => e ^ 2 * (2 + r / S r) := by
    funext r; exact ((τ0_deriv r).const_mul _).deriv
  have h2 : iteratedDeriv 2 (fun r => e ^ 2 * τ0 r) = fun r => e ^ 2 * (1 / S r ^ 3) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    funext r; exact ((d2 r).const_mul _).deriv
  have h3 : iteratedDeriv 3 (fun r => e ^ 2 * τ0 r) = fun r => e ^ 2 * (-3 * r / S r ^ 5) := by
    rw [iteratedDeriv_succ, h2]
    funext r; exact ((d3 r).const_mul _).deriv
  have he2 : 0 < e ^ 2 := by positivity
  have hS : ContDiff ℝ 3 S := by
    unfold S; exact ContDiff.sqrt (by fun_prop) (fun r => by positivity)
  have c2 : Continuous fun r => e ^ 2 * (1 / S r ^ 3) :=
    continuous_const.mul (continuous_const.div (S_cont.pow 3) fun r => pow_ne_zero _ (S_pos r).ne')
  have c3 : Continuous fun r => e ^ 2 * (-3 * r / S r ^ 5) :=
    continuous_const.mul ((by fun_prop : Continuous fun r : ℝ => -3 * r).div (S_cont.pow 5) fun r => pow_ne_zero _ (S_pos r).ne')
  have b2 : ∀ r, |1 / S r ^ 3| ≤ 1 / S r := fun r => by
    have := S_one r
    have h0 := S_pos r
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) h0]
    nlinarith [pow_le_pow_right₀ this (show 1 ≤ 3 by norm_num)]
  have b3 : ∀ r, |-3 * r / S r ^ 5| ≤ 3 * (1 / S r) := fun r => by
    have h1 := S_one r
    have h0 := S_pos r
    rw [abs_div, abs_mul, abs_of_pos (pow_pos h0 5), abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 3), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) h0]
    have h2 := (S_gt r).le
    have h4 : S r ^ 2 ≤ S r ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have L2 : ∀ (g : ℝ → ℝ) (C : ℝ), Continuous g → (∀ r, |g r| ≤ C * (1 / S r)) → MemLp g 2 volume ∧ MemLp g ⊤ volume := by
    intro g C hg hb
    have hC : 0 ≤ C := by
      have := (abs_nonneg _).trans (hb 0)
      have h0 : 0 < 1 / S 0 := one_div_pos.2 (S_pos 0)
      exact nonneg_of_mul_nonneg_left this h0
    constructor
    · rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
      refine (integrable_inv_one_add_sq.const_mul (C ^ 2)).mono' (hg.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_pow, ← S_sq, ← one_div, ← one_div_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb r) 2
    · refine memLp_top_of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun r => (hb r).trans ?_)
      have : 1 / S r ≤ 1 := by rw [div_le_one (S_pos r)]; exact S_one r
      nlinarith
  have m2 := L2 _ (e ^ 2) c2 (fun r => by
    rw [abs_mul, abs_of_pos he2]; exact mul_le_mul_of_nonneg_left (b2 r) he2.le)
  have m3 := L2 _ (e ^ 2 * 3) c3 (fun r => by
    rw [abs_mul, abs_of_pos he2, mul_assoc]; exact mul_le_mul_of_nonneg_left (b3 r) he2.le)
  refine ⟨he2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r => (F0_deriv r).const_mul _, fun r => ?_⟩
  · unfold τ0; fun_prop
  · intro r
    rw [h1]
    have h := abs_lt.1 (S_gt r)
    have h0 := S_pos r
    have h5 : -1 ≤ r / S r := by rw [le_div_iff₀ h0]; linarith
    have h6 : r / S r ≤ 1 := by rw [div_le_one h0]; linarith
    constructor <;> nlinarith
  · intro r; rw [h2]
    have h0 := S_pos r
    positivity
  · rw [h2]; exact m2.1
  · rw [h2]; exact m2.2
  · rw [h3]; exact m3.1
  · rw [h3]; exact m3.2
  · have h5 := F0_lo r
    have h6 := F0_hi r
    constructor <;> nlinarith

/-! The numbers. -/

lemma S34 : S (3 / 4) = 5 / 4 := S_eq (by norm_num) (by norm_num)
lemma S34' : S (-(3 / 4)) = 5 / 4 := S_eq (by norm_num) (by norm_num)
lemma SR : S (-(255 / 32)) = 257 / 32 := S_eq (by norm_num) (by norm_num)
lemma S00 : S 0 = 1 := S_eq (by norm_num) (by norm_num)
lemma τ34 : τ0 (3 / 4) = 7 / 4 := by rw [τ0, S34]; norm_num
lemma τ34' : τ0 (-(3 / 4)) = -(5 / 4) := by rw [τ0, S34']; norm_num
lemma τR : τ0 (-(255 / 32)) = -(285 / 32) := by rw [τ0, SR]; norm_num
lemma τ00 : τ0 0 = 0 := by rw [τ0, S00]; norm_num

lemma ars {r s : ℝ} (h : S r = s) : Real.arsinh r = Real.log (r + s) := by
  unfold Real.arsinh; rw [← h]; rfl

lemma F34 : F0 (3 / 4) = Real.log 2 / 2 + 9 / 32 := by
  rw [F0, ars S34, S34]; norm_num; ring
lemma F34' : F0 (-(3 / 4)) = 27 / 32 - Real.log 2 / 2 := by
  rw [F0, Real.arsinh_neg, ars S34, S34']; norm_num; ring
lemma FR : F0 (-(255 / 32)) = (255 / 32) ^ 2 - 255 * 257 / 2048 - 2 * Real.log 2 + 255 / 32 := by
  have : Real.log (255 / 32 + 257 / 32) = 4 * Real.log 2 := by
    rw [show (255 / 32 + 257 / 32 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [F0, Real.arsinh_neg, ars (S_eq (r := 255 / 32) (s := 257 / 32) (by norm_num) (by norm_num)), this, SR]; ring

lemma numbers : ∃ ρ c0 c1 c2 c3 : ℝ, 0 < ρ ∧ ρ ≤ 1 / 10 ∧ 0 ≤ c0 ∧ c0 < c1 ∧ c1 < c2 ∧ c2 ≤ 2 ∧ 1 ≤ c3 ∧ c3 ≤ 2 ∧
    (ρ + 3 / 4) * c0 - 3 / 2 * c1 + 3 / 4 * c2 = 0 ∧
    c0 ^ 2 * (ρ + 3 / 4) = τ0 ρ + 5 / 4 ∧ c1 ^ 2 = 2 ∧ c2 ^ 2 = 7 / 3 ∧ c3 ^ 2 = 19 / 17 ∧ c2 ≤ 8 / 5 := by
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = 2 := ⟨√2, by positivity, by norm_num⟩
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 < u ∧ u ^ 2 = 7 / 3 := ⟨√(7 / 3), by positivity, Real.sq_sqrt (by norm_num)⟩
  obtain ⟨v, hv0, hv⟩ : ∃ v : ℝ, 0 < v ∧ v ^ 2 = 19 / 17 := ⟨√(19 / 17), by positivity, Real.sq_sqrt (by norm_num)⟩
  have w1 : w < 1.4143 := by nlinarith
  have w2 : 1.4142 < w := by nlinarith
  have u1 : u < 1.5276 := by nlinarith
  have u2 : 1.5275 < u := by nlinarith
  have hcont : ContinuousOn (fun ρ => (τ0 ρ + 5 / 4) * (ρ + 3 / 4)) (Set.Icc 0 (1 / 10)) := by
    refine Continuous.continuousOn ?_
    unfold τ0
    have := S_cont
    fun_prop
  set g := 3 / 2 * w - 3 / 4 * u with hg
  have g1 : 0.9755 < g := by rw [hg]; linarith
  have g2 : g < 0.9759 := by rw [hg]; linarith
  have hT : 1 / 5 ≤ τ0 (1 / 10) := by unfold τ0; linarith [S_one (1 / 10)]
  obtain ⟨ρ, hρ, hρ2⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 10) hcont
    (show g ^ 2 ∈ Set.Icc _ _ by
      constructor
      · rw [τ00]; nlinarith
      · nlinarith)
  dsimp only at hρ2
  have hρ0 : 0 < ρ := by
    rcases hρ.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, τ00] at hρ2; nlinarith
  have hp : 0 < ρ + 3 / 4 := by linarith
  refine ⟨ρ, g / (ρ + 3 / 4), w, u, v, hρ0, hρ.2, by positivity, ?_, by linarith, by linarith, by nlinarith, by nlinarith, ?_, ?_, hw, hu, hv, by linarith⟩
  · rw [div_lt_iff₀ hp]; nlinarith
  · rw [mul_div_cancel₀ _ hp.ne', hg]; ring
  · rw [div_pow, ← hρ2]; field_simp

lemma vec_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma sol4 {T : ℝ} {τ F r₀ p₀ : ℝ → ℝ} {b : ℝ} {a : Fin 4 → ℝ} {c0 c1 c2 c3 r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 : ℝ}
    (hr0 : st a ![r0, r1, r2, r3, r4] =ᵐ[volume.restrict (Set.Icc 0 1)] r₀)
    (hp0 : st a ![p0, p1, p2, p3, p4] =ᵐ[volume.restrict (Set.Icc 0 1)] p₀)
    (ho : ∀ s ∈ Set.Icc 0 T, Ord (mv a ![c0, c1, c2, c3] s))
    (h10 : (r0 - r1) * c0 = -(p0 - p1)) (h11 : (r1 - r2) * c1 = -(p1 - p2))
    (h12 : (r2 - r3) * c2 = -(p2 - p3)) (h13 : (r3 - r4) * c3 = -(p3 - p4))
    (h20 : (p0 - p1) * c0 = -(τ r0 - τ r1)) (h21 : (p1 - p2) * c1 = -(τ r1 - τ r2))
    (h22 : (p2 - p3) * c2 = -(τ r2 - τ r3)) (h23 : (p3 - p4) * c3 = -(τ r3 - τ r4))
    (hp : p0 = 0) (hb : τ r4 = b)
    (hE : ((p0 ^ 2 / 2 + F r0) - (p1 ^ 2 / 2 + F r1) - b * (r0 - r1)) * c0
      + ((p1 ^ 2 / 2 + F r1) - (p2 ^ 2 / 2 + F r2) - b * (r1 - r2)) * c1
      + ((p2 ^ 2 / 2 + F r2) - (p3 ^ 2 / 2 + F r3) - b * (r2 - r3)) * c2
      + ((p3 ^ 2 / 2 + F r3) - (p4 ^ 2 / 2 + F r4) - b * (r3 - r4)) * c3 ≤ 0) :
    IsThermodynamicSolution T τ F (fun _ => b) r₀ p₀ (fun t => st (mv a ![c0, c1, c2, c3] t) ![r0, r1, r2, r3, r4])
      (fun t => st (mv a ![c0, c1, c2, c3] t) ![p0, p1, p2, p3, p4]) := by
  refine sol hr0 hp0 ho (vec_forall h10 h11 h12 h13) (vec_forall h20 h21 h22 h23) hp hb ?_
  rw [Fin.sum_univ_four]
  exact hE

lemma enA {e c0 c1 c2 c3 f : ℝ} (he0 : 0 < e)
    (hE3 : ((0 : ℝ) - ((255 / 32 * c3) ^ 2 / 2 + f) + 285 / 32 * (255 / 32)) * c3 ≤ -(5 / 2)) :
    (((0:ℝ) ^ 2 / 2 + e ^ 2 * 0) - (0 ^ 2 / 2 + e ^ 2 * 0) - e ^ 2 * -(285 / 32) * (0 - 0)) * (e * c0)
      + ((0 ^ 2 / 2 + e ^ 2 * 0) - (0 ^ 2 / 2 + e ^ 2 * 0) - e ^ 2 * -(285 / 32) * (0 - 0)) * (e * c1)
      + ((0 ^ 2 / 2 + e ^ 2 * 0) - (0 ^ 2 / 2 + e ^ 2 * 0) - e ^ 2 * -(285 / 32) * (0 - 0)) * (e * c2)
      + ((0 ^ 2 / 2 + e ^ 2 * 0) - ((e * (255 / 32 * c3)) ^ 2 / 2 + e ^ 2 * f) - e ^ 2 * -(285 / 32) * (0 - -(255 / 32))) * (e * c3) ≤ 0 := by
  have h5 := pow_pos he0 3
  have := mul_le_mul_of_nonneg_left hE3 h5.le
  linarith

lemma enB {e ρ c0 c1 c2 c3 f : ℝ} (he0 : 0 < e)
    (hE3 : ((0 : ℝ) - ((255 / 32 * c3) ^ 2 / 2 + f) + 285 / 32 * (255 / 32)) * c3 ≤ -(5 / 2))
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 10) (h0 : 0 ≤ c0) (h01 : c0 < c1) (h12 : c1 < c2) (h2 : c2 ≤ 2)
    (hclose : (ρ + 3 / 4) * c0 - 3 / 2 * c1 + 3 / 4 * c2 = 0) (e1 : c1 ^ 2 = 2) (e2 : c2 ^ 2 = 7 / 3) (h2' : c2 ≤ 8 / 5) :
    (((0:ℝ) ^ 2 / 2 + e ^ 2 * F0 ρ) - ((e * ((ρ + 3 / 4) * c0)) ^ 2 / 2 + e ^ 2 * F0 (-(3 / 4))) - e ^ 2 * -(285 / 32) * (ρ - -(3 / 4))) * (e * c0)
      + (((e * ((ρ + 3 / 4) * c0)) ^ 2 / 2 + e ^ 2 * F0 (-(3 / 4))) - ((-(e * (3 / 4 * c2))) ^ 2 / 2 + e ^ 2 * F0 (3 / 4)) - e ^ 2 * -(285 / 32) * (-(3 / 4) - 3 / 4)) * (e * c1)
      + (((-(e * (3 / 4 * c2))) ^ 2 / 2 + e ^ 2 * F0 (3 / 4)) - (0 ^ 2 / 2 + e ^ 2 * 0) - e ^ 2 * -(285 / 32) * (3 / 4 - 0)) * (e * c2)
      + ((0 ^ 2 / 2 + e ^ 2 * 0) - ((e * (255 / 32 * c3)) ^ 2 / 2 + e ^ 2 * f) - e ^ 2 * -(285 / 32) * (0 - -(255 / 32))) * (e * c3) ≤ 0 := by
  rw [F34, F34']
  have l1 := Real.log_two_lt_d9
  have l2 := Real.log_two_gt_d9
  have hF' : F0 ρ ≤ 1 / 50 := by nlinarith [F0_hi ρ]
  generalize F0 ρ = φ at *
  generalize Real.log 2 = L at *
  have hg0 : 0 ≤ (ρ + 3 / 4) * c0 := by positivity
  generalize hg : (ρ + 3 / 4) * c0 = g at *
  have g1 : g ^ 2 ≤ 5 / 4 := by
    have : g = 3 / 2 * c1 - 3 / 4 * c2 := by linarith
    have h6 : c1 ≤ 3 / 2 := by nlinarith
    have h7 : 3 / 2 ≤ c2 := by nlinarith
    nlinarith
  have t0 : (φ - (g ^ 2 / 2 + (27 / 32 - L / 2))) * c0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg g]) h0
  have t1 : ((g ^ 2 / 2 + (27 / 32 - L / 2)) - ((3 / 4 * c2) ^ 2 / 2 + (L / 2 + 9 / 32))) * c1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by rw [mul_pow, e2]; linarith) (by linarith)
  have t2 : ((3 / 4 * c2) ^ 2 / 2 + (L / 2 + 9 / 32)) * c2 ≤ 5 / 2 := by
    rw [mul_pow, e2]; nlinarith
  have key := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t0 t1) t2) hE3) (pow_pos he0 3).le
  have hz : e ^ 3 * (285 / 32) * (g - 3 / 2 * c1 + 3 / 4 * c2) = 0 := by rw [hclose, mul_zero]
  have hz2 : e ^ 3 * (285 / 32) * ((ρ + 3 / 4) * c0) = e ^ 3 * (285 / 32) * g := by rw [hg]
  linarith

theorem final : ∀ T : ℝ, 0 < T →
    ∃ (τ F : ℝ → ℝ) (c₁ c₂ : ℝ) (τb r₀ p₀ : ℝ → ℝ) (r p r' p' : ℝ → ℝ → ℝ),
      AdmissibleTension τ F c₁ c₂ ∧ (∃ b : ℝ, ∀ t, τb t = b) ∧ AdmissibleData τ τb r₀ p₀ ∧
      IsThermodynamicSolution T τ F τb r₀ p₀ r p ∧
      IsThermodynamicSolution T τ F τb r₀ p₀ r' p' ∧
      ∀ t ∈ Set.Ioc 0 T, ¬ r t =ᵐ[volume.restrict (Set.Icc 0 1)] r' t := by
  intro T hT
  obtain ⟨ρ, c0, c1, c2, c3, hρ0, hρ1, h0, h01, h12, h2, h3, h3', hclose, e0, e1, e2, e3, h2'⟩ := numbers
  set e : ℝ := 1 / (4 * (T + 1)) with he
  have he0 : 0 < e := by positivity
  have heT : e * T ≤ 1 / 4 := by
    rw [he, one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  let a : Fin 4 → ℝ := ![0, 0, 0, 1 / 2]
  let c : Fin 4 → ℝ := ![e * c0, e * c1, e * c2, e * c3]
  let rA : Fin 5 → ℝ := ![0, 0, 0, 0, -(255 / 32)]
  let pA : Fin 5 → ℝ := ![0, 0, 0, 0, e * (255 / 32 * c3)]
  let rB : Fin 5 → ℝ := ![ρ, -(3 / 4), 3 / 4, 0, -(255 / 32)]
  let pB : Fin 5 → ℝ := ![0, e * ((ρ + 3 / 4) * c0), -(e * (3 / 4 * c2)), 0, e * (255 / 32 * c3)]
  have hm0 : mv a c 0 = a := by funext i; simp [mv]
  have hO : ∀ s ∈ Set.Icc 0 T, Ord (mv a c s) := by
    intro s hs
    have hes : 0 ≤ e * s := mul_nonneg he0.le hs.1
    have hes' : e * s ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hs.2 he0.le).trans heT
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [mv, a, c] <;> nlinarith
  have hE3 : ((0 : ℝ) - ((255 / 32 * c3) ^ 2 / 2 + F0 (-(255 / 32))) + 285 / 32 * (255 / 32)) * c3 ≤ -(5 / 2) := by
    rw [FR, mul_pow, e3]
    have := Real.log_two_lt_d9
    nlinarith
  have hpos : ∀ v w : Fin 5 → ℝ, v 3 = w 3 → v 4 = w 4 → st a v =ᵐ[volume.restrict (Set.Icc 0 1)] st a w := by
    intro v w h1 h2
    have : ∀ᵐ x ∂(volume.restrict (Set.Icc (0:ℝ) 1)), x ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [this, ae_restrict_mem measurableSet_Icc] with x hx hx'
    have : ¬ x ≤ 0 := not_le.2 (lt_of_le_of_ne hx'.1 (Ne.symm hx))
    simp [st, a, this, h1, h2]
  refine ⟨fun r => e ^ 2 * τ0 r, fun r => e ^ 2 * F0 r, e ^ 2, 3 * e ^ 2, fun _ => e ^ 2 * -(285 / 32), st a rA, st a pA,
    fun t => st (mv a c t) rA, fun t => st (mv a c t) pA, fun t => st (mv a c t) rB, fun t => st (mv a c t) pB,
    adm he0, ⟨_, fun _ => rfl⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := st_memLp a c rA 0; rwa [hm0] at this
  · have := st_memLp a c pA 0; rwa [hm0] at this
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    have h1 : ¬ x ≤ 0 := not_le.2 hx.1
    have h2 : x ≤ 1 / 2 := hx.2.le
    rw [one_div] at h2
    simp [st, a, pA, h1, h2]
  · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    have h1 : ¬ x ≤ 0 := not_le.2 (by linarith [hx.1])
    have h2 : ¬ x ≤ 1 / 2 := not_le.2 hx.1
    rw [one_div] at h2
    simp [st, a, rA, h1, h2, τR]
  · refine sol4 (hpos _ _ rfl rfl) (hpos _ _ rfl rfl) hO ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · rw [τR, τ00]; linear_combination (-(255 / 32) * e ^ 2) * e3
    · rw [τR]
    · rw [F0_zero]; exact enA he0 hE3
  · refine sol4 (hpos _ _ rfl rfl) (hpos _ _ rfl rfl) hO ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_
    · ring
    · linear_combination e * hclose
    · ring
    · ring
    · rw [τ34']; linear_combination (-e ^ 2) * e0
    · rw [τ34', τ34]; linear_combination (e ^ 2 * c1) * hclose + 3 / 2 * e ^ 2 * e1
    · rw [τ34, τ00]; linear_combination (-(3 / 4) * e ^ 2) * e2
    · rw [τR, τ00]; linear_combination (-(255 / 32) * e ^ 2) * e3
    · rw [τR]
    · rw [F0_zero]; exact enB he0 hE3 hρ0 hρ1 h0 h01 h12 h2 hclose e1 e2 h2'
  · intro t ht hcon
    have hlt : mv a c t 1 < mv a c t 2 := by
      simp only [mv, a, c, Matrix.cons_val]
      have := mul_pos he0 ht.1
      nlinarith
    have hO' := hO t ⟨ht.1.le, ht.2⟩
    have hsub : Set.Ioo (mv a c t 1) (mv a c t 2) ⊆ Set.Icc 0 1 := fun x hx =>
      ⟨(hO'.mem 1).1.trans hx.1.le, hx.2.le.trans (hO'.mem 2).2⟩
    have h := ae_restrict_of_ae_restrict_of_subset hsub hcon
    have hF : ∀ᵐ x ∂(volume.restrict (Set.Ioo (mv a c t 1) (mv a c t 2))), False := by
      filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with x hx hx'
      have a1 : ¬ x ≤ mv a c t 1 := not_le.2 hx'.1
      have a0 : ¬ x ≤ mv a c t 0 := not_le.2 (hO'.2.1.trans_lt hx'.1)
      have a2 : x ≤ mv a c t 2 := hx'.2.le
      simp [st, a0, a1, a2, rA, rB] at hx
      norm_num at hx
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hF
    linarith

end C1811

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300_c2.main := C1811.final
