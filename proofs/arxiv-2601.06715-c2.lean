import OMAStatements.S_arxiv_2601_06715_c2
import Mathlib

namespace P2601
open OMA.S_arxiv_2601_06715_c2 MeasureTheory

section cls
variable {d b : ℕ} {g C L : ℝ}

lemma integ {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : p ∈ Cls d b g C L) : Integrable p := by
  refine ⟨h.1.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h.2.1), h.2.2.1]; exact ENNReal.one_lt_top

lemma conv {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ Cls d b g C L) (hq : q ∈ Cls d b g C L) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : (fun x => s * p x + t * q x) ∈ Cls d b g C L := by
  have ip := integ hp
  have iq := integ hq
  obtain ⟨mp, np, op, tp, sp⟩ := hp
  obtain ⟨mq, nq, oq, tq, sq⟩ := hq
  refine ⟨(mp.const_mul s).add (mq.const_mul t), fun x => add_nonneg (mul_nonneg hs (np x)) (mul_nonneg ht (nq x)),
    ?_, fun x => ?_, fun a ha => ?_⟩
  · simp only [fun x => ENNReal.ofReal_add (mul_nonneg hs (np x)) (mul_nonneg ht (nq x)), ENNReal.ofReal_mul hs,
      ENNReal.ofReal_mul ht]
    rw [lintegral_add_left (mp.ennreal_ofReal.const_mul _), lintegral_const_mul _ mp.ennreal_ofReal,
      lintegral_const_mul _ mq.ennreal_ofReal, op, oq, mul_one, mul_one, ← ENNReal.ofReal_add hs ht, hst,
      ENNReal.ofReal_one]
  · calc s * p x + t * q x ≤ s * (C / (1 + ‖x‖ ^ 2) ^ ((1 + g + d) / 2)) + t * (C / (1 + ‖x‖ ^ 2) ^ ((1 + g + d) / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left (tp x) hs) (mul_le_mul_of_nonneg_left (tq x) ht)
      _ = _ := by rw [← add_mul, hst, one_mul]
  · have cp : Continuous (FourierTransform.fourier (fun x => (p x : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner ip.ofReal
    have cq : Continuous (FourierTransform.fourier (fun x => (q x : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner iq.ofReal
    have e : ∀ w, FourierTransform.fourier (fun x => ((s * p x + t * q x : ℝ) : ℂ)) w =
        (s : ℂ) * FourierTransform.fourier (fun x => (p x : ℂ)) w + t * FourierTransform.fourier (fun x => (q x : ℂ)) w := by
      intro w
      simp only [Real.fourier_eq]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
      · congr 1; funext x
        simp only [Circle.smul_def, smul_eq_mul]; push_cast; ring
      · exact ((Real.fourierIntegral_convergent_iff w).2 ip.ofReal).const_mul _
      · exact ((Real.fourierIntegral_convergent_iff w).2 iq.ofReal).const_mul _
    set U := FourierTransform.fourier (fun x => (p x : ℂ))
    set V := FourierTransform.fourier (fun x => (q x : ℂ))
    let W : EuclideanSpace ℝ (Fin d) → ℝ := fun w => (∏ i, (2 * Real.pi * w i) ^ a i) ^ 2
    have cW : Continuous W := by fun_prop
    have W0 : ∀ w, 0 ≤ W w := fun w => sq_nonneg _
    have mU : Measurable fun w => ENNReal.ofReal (W w * ‖U w‖ ^ 2) := (by fun_prop : Continuous _).measurable.ennreal_ofReal
    have mV : Measurable fun w => ENNReal.ofReal (W w * ‖V w‖ ^ 2) := (by fun_prop : Continuous _).measurable.ennreal_ofReal
    calc ∫⁻ w, ENNReal.ofReal (W w * ‖FourierTransform.fourier (fun x => ((s * p x + t * q x : ℝ) : ℂ)) w‖ ^ 2)
        ≤ ∫⁻ w, (ENNReal.ofReal s * ENNReal.ofReal (W w * ‖U w‖ ^ 2) + ENNReal.ofReal t * ENNReal.ofReal (W w * ‖V w‖ ^ 2)) := by
          refine lintegral_mono fun w => ?_
          rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add
            (mul_nonneg hs (mul_nonneg (W0 w) (sq_nonneg _))) (mul_nonneg ht (mul_nonneg (W0 w) (sq_nonneg _)))]
          apply ENNReal.ofReal_le_ofReal
          rw [e w]
          have h1 : ‖(s : ℂ) * U w + t * V w‖ ≤ s * ‖U w‖ + t * ‖V w‖ := by
            refine (norm_add_le _ _).trans ?_
            simp [abs_of_nonneg hs, abs_of_nonneg ht]
          have h2 : ‖(s : ℂ) * U w + t * V w‖ ^ 2 ≤ s * ‖U w‖ ^ 2 + t * ‖V w‖ ^ 2 := by
            refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
            obtain rfl : s = 1 - t := by linarith
            nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (‖U w‖ - ‖V w‖))]
          calc W w * ‖(s : ℂ) * U w + t * V w‖ ^ 2 ≤ W w * (s * ‖U w‖ ^ 2 + t * ‖V w‖ ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (W0 w)
            _ = _ := by ring
      _ = ENNReal.ofReal s * (∫⁻ w, ENNReal.ofReal (W w * ‖U w‖ ^ 2)) +
          ENNReal.ofReal t * (∫⁻ w, ENNReal.ofReal (W w * ‖V w‖ ^ 2)) := by
          rw [lintegral_add_left (mU.const_mul _), lintegral_const_mul _ mU, lintegral_const_mul _ mV]
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal (L ^ 2) + ENNReal.ofReal t * ENNReal.ofReal (L ^ 2) := by
          exact add_le_add (mul_le_mul_right (sp a ha) _) (mul_le_mul_right (sq a ha) _)
      _ = ENNReal.ofReal (L ^ 2) := by rw [← add_mul, ← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one, one_mul]

lemma law_prob {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : p ∈ Cls d b g C L) : IsProbabilityMeasure (law p) :=
  ⟨by rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact h.2.2.1⟩

lemma law_real {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : p ∈ Cls d b g C L) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) : (law p).real A = ∫ x in A, p x := by
  rw [Measure.real, law, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal (integ h).integrableOn
    (ae_of_all _ h.2.1), ENNReal.toReal_ofReal (integral_nonneg h.2.1)]
end cls

lemma pi_dens {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] {l : X → ℝ} (ml : Measurable l)
    (l0 : ∀ x, 0 ≤ l x) (l2 : ∀ x, l x ≤ 2) (n : ℕ) [IsProbabilityMeasure (P.withDensity fun x => ENNReal.ofReal (l x))] :
    (Measure.pi fun _ : Fin n => P.withDensity fun x => ENNReal.ofReal (l x)) =
      (Measure.pi fun _ : Fin n => P).withDensity fun x => ENNReal.ofReal (∏ i, l (x i)) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have e : ∀ x : Fin n → X, (Set.univ.pi S).indicator (fun x => ENNReal.ofReal (∏ i, l (x i))) x =
      ENNReal.ofReal (∏ i, (S i).indicator l (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ S i := by simpa [Set.mem_pi] using hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have i1 : ∀ i, Integrable ((S i).indicator l) P := fun i =>
    (Integrable.of_bound ml.aestronglyMeasurable 2 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (l0 x)]; exact l2 x)).indicator (hS i)
  have n1 : ∀ i x, 0 ≤ (S i).indicator l x := fun i x => Set.indicator_nonneg (fun x _ => l0 x) x
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (fun i => i1 i))
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => n1 i _), integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (n1 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hS i), ← lintegral_indicator (hS i), ofReal_integral_eq_lintegral_ofReal (i1 i) (ae_of_all _ (n1 i))]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ S i <;> simp [hx]

/-- change of measure -/
lemma change {W : Type} [MeasurableSpace W] (M : Measure W) [IsProbabilityMeasure M] {D h : W → ℝ} {B c : ℝ}
    (mD : Measurable D) (D0 : ∀ x, 0 ≤ D x) (DB : ∀ x, D x ≤ B) (D1 : ∫ x, D x ∂M = 1) (D2 : ∫ x, D x ^ 2 ∂M ≤ 5 / 4)
    (mh : Measurable h) (h0 : ∀ x, 0 ≤ h x) (hc : ∀ x, h x ≤ c) :
    ∫ x, h x ∂M - c / 2 ≤ ∫ x, h x * D x ∂M := by
  have iD : Integrable D M := Integrable.of_bound mD.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (D0 x)]; exact DB x)
  have iD2 : Integrable (fun x => D x ^ 2) M := Integrable.of_bound (mD.pow_const 2).aestronglyMeasurable (B ^ 2)
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (D0 x) (DB x) 2)
  have ih : Integrable h M := Integrable.of_bound mh.aestronglyMeasurable c (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hc x)
  have ihD : Integrable (fun x => h x * D x) M := iD.bdd_mul mh.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hc x)
  have key : ∫ x, (h x - h x * D x) ∂M ≤ ∫ x, c * (D x ^ 2 - 2 * D x + 5 / 4) ∂M := by
    apply integral_mono (ih.sub ihD)
    · exact (((iD2.sub (iD.const_mul 2)).add (integrable_const _)).const_mul c)
    · intro x
      have h1 := h0 x; have h2 := hc x
      show h x - h x * D x ≤ c * (D x ^ 2 - 2 * D x + 5 / 4)
      have h3 : 1 - D x ≤ D x ^ 2 - 2 * D x + 5 / 4 := by nlinarith [sq_nonneg (D x - 1 / 2)]
      have h4 : 0 ≤ D x ^ 2 - 2 * D x + 5 / 4 := by nlinarith [sq_nonneg (D x - 1)]
      calc h x - h x * D x = h x * (1 - D x) := by ring
        _ ≤ h x * (D x ^ 2 - 2 * D x + 5 / 4) := mul_le_mul_of_nonneg_left h3 h1
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h4
  have e2 : ∫ x, (D x ^ 2 - 2 * D x + 5 / 4) ∂M = ∫ x, D x ^ 2 ∂M - 2 * 1 + 5 / 4 := by
    have h1 := integral_add (iD2.sub (iD.const_mul 2)) (integrable_const (μ := M) (5 / 4 : ℝ))
    have h2 := integral_sub iD2 (iD.const_mul 2)
    rw [integral_const_mul, D1] at h2
    simp only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    rw [h1, h2]
  rw [integral_sub ih ihD, integral_const_mul, e2] at key
  obtain ⟨x⟩ : Nonempty W := by
    by_contra hW
    rw [not_nonempty_iff] at hW
    have := measure_univ (μ := M)
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at this
    exact zero_ne_one this
  have c0 : 0 ≤ c := (h0 x).trans (hc x)
  nlinarith

lemma tv_le {X : Type} [MeasurableSpace X] (m n : Measure X) {A : Set X} (hA : MeasurableSet A) :
    ENNReal.ofReal |m.real A - n.real A| ≤ tv m n := le_iSup₂ (f := fun (A : Set X) (_ : MeasurableSet A) =>
      ENNReal.ofReal |m.real A - n.real A|) A hA

lemma lower {d b : ℕ} {g C L : ℝ} {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ Cls d b g C L) (hq : q ∈ Cls d b g C L)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {n : ℕ} (hn : 1 ≤ n)
    (Q : ProbabilityTheory.Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [ProbabilityTheory.IsMarkovKernel Q] :
    ∃ r ∈ Cls d b g C L, ENNReal.ofReal (|(law q).real A - (law p).real A| / 32 / √n) ≤
      ∫⁻ x, tv (Q x) (law r) ∂(Measure.pi fun _ => law r) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; exact hn'
  set s : ℝ := 1 / (4 * √n) with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  have s2 : n * s ^ 2 = 1 / 16 := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num
  -- the two hypotheses
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 / 2 * p x + 1 / 2 * q x
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (1 - s) / 2 * p x + (1 + s) / 2 * q x
  have hu : u ∈ Cls d b g C L := conv hp hq (by norm_num) (by norm_num) (by norm_num)
  have hv : v ∈ Cls d b g C L := conv hp hq (by linarith) (by linarith) (by ring)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (q x - p x) / (p x + q x)
  have mG : Measurable G := (hq.1.sub hp.1).div (hp.1.add hq.1)
  have hG : ∀ x, |G x| ≤ 1 := by
    intro x
    have h1 := hp.2.1 x; have h2 := hq.2.1 x
    simp only [G]
    rw [abs_div, abs_of_nonneg (add_nonneg h1 h2)]
    apply div_le_one_of_le₀ _ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have hGu : ∀ x, u x * G x = (q x - p x) / 2 := by
    intro x
    have h1 := hp.2.1 x; have h2 := hq.2.1 x
    simp only [u, G]
    by_cases h3 : p x + q x = 0
    · have h4 : p x = 0 := by linarith
      have h5 : q x = 0 := by linarith
      simp [h4, h5]
    · field_simp
  let l : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 + s * G x
  have ml : Measurable l := (mG.const_mul s).const_add 1
  have hsG : ∀ x, |s * G x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_pos s0]; exact mul_le_one₀ s1 (abs_nonneg _) (hG x)
  have l0 : ∀ x, 0 ≤ l x := fun x => by have := (abs_le.1 (hsG x)).1; simp only [l]; linarith
  have l2 : ∀ x, l x ≤ 2 := fun x => by have := (abs_le.1 (hsG x)).2; simp only [l]; linarith
  have hvl : ∀ x, v x = u x * l x := by
    intro x
    have := hGu x
    simp only [l, v]
    rw [mul_add, mul_one, mul_left_comm, this]; simp only [u]; ring
  haveI pu := law_prob hu
  haveI pv := law_prob hv
  have hlaw : law v = (law u).withDensity fun x => ENNReal.ofReal (l x) := by
    unfold law
    rw [← withDensity_mul _ hu.1.ennreal_ofReal ml.ennreal_ofReal]
    congr 1; funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hu.2.1 x), hvl]
  have hGint : ∫ x, G x ∂(law u) = 0 := by
    unfold law
    rw [integral_withDensity_eq_integral_toReal_smul hu.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have : ∀ x, (ENNReal.ofReal (u x)).toReal • G x = (q x - p x) / 2 := fun x => by
      rw [ENNReal.toReal_ofReal (hu.2.1 x), smul_eq_mul, hGu]
    simp only [this]
    rw [integral_div, integral_sub (integ hq) (integ hp)]
    have h1 := law_real hp MeasurableSet.univ
    have h2 := law_real hq MeasurableSet.univ
    haveI := law_prob hp; haveI := law_prob hq
    rw [probReal_univ, setIntegral_univ] at h1 h2
    rw [← h1, ← h2]; norm_num
  have iG : Integrable G (law u) := Integrable.of_bound mG.aestronglyMeasurable 1 (ae_of_all _ hG)
  have iG2 : Integrable (fun x => G x ^ 2) (law u) := Integrable.of_bound (mG.pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hG x))
  have hG2 : ∫ x, G x ^ 2 ∂(law u) ≤ 1 := by
    calc ∫ x, G x ^ 2 ∂(law u) ≤ ∫ _, (1 : ℝ) ∂(law u) := integral_mono iG2 (integrable_const _) fun x => by
          show G x ^ 2 ≤ 1
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hG x)
      _ = 1 := by simp
  have hl1 : ∫ x, l x ∂(law u) = 1 := by
    simp only [l]
    rw [integral_add (integrable_const _) (iG.const_mul s), integral_const_mul, hGint]; simp
  have hl2 : ∫ x, l x ^ 2 ∂(law u) ≤ 1 + s ^ 2 := by
    have : ∀ x, l x ^ 2 = 1 + (2 * s * G x + s ^ 2 * G x ^ 2) := fun x => by simp only [l]; ring
    simp only [this]
    have i1 : Integrable (fun x => 2 * s * G x) (law u) := iG.const_mul _
    have i2 : Integrable (fun x => s ^ 2 * G x ^ 2) (law u) := iG2.const_mul _
    have i3 : Integrable (fun x => 2 * s * G x + s ^ 2 * G x ^ 2) (law u) := i1.add i2
    rw [integral_add (integrable_const _) i3, integral_add i1 i2, integral_const_mul, integral_const_mul, hGint]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, mul_zero, zero_add]
    nlinarith [sq_nonneg s]
  let M := Measure.pi fun _ : Fin n => law u
  let D : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x => ∏ i, l (x i)
  have mD : Measurable D := Finset.measurable_prod _ fun i _ => ml.comp (measurable_pi_apply i)
  have D0 : ∀ x, 0 ≤ D x := fun x => Finset.prod_nonneg fun i _ => l0 _
  have DB : ∀ x, D x ≤ 2 ^ n := fun x => by
    calc D x ≤ ∏ _i : Fin n, (2 : ℝ) := Finset.prod_le_prod (fun i _ => l0 _) fun i _ => l2 _
      _ = 2 ^ n := by simp
  have D1 : ∫ x, D x ∂M = 1 := by
    show ∫ x, ∏ i, l (x i) ∂M = 1
    rw [integral_fintype_prod_eq_pow (ι := Fin n) l, hl1, one_pow]
  have D2 : ∫ x, D x ^ 2 ∂M ≤ 5 / 4 := by
    have h1 : ∫ x, D x ^ 2 ∂M = (∫ x, l x ^ 2 ∂(law u)) ^ n := by
      have h2 := integral_fintype_prod_eq_pow (ι := Fin n) (μ := law u) (fun x => l x ^ 2)
      rw [Fintype.card_fin] at h2
      rw [← h2]
      congr 1; funext x; exact (Finset.prod_pow _ _ _).symm
    rw [h1]
    calc (∫ x, l x ^ 2 ∂(law u)) ^ n ≤ (1 + s ^ 2) ^ n :=
          pow_le_pow_left₀ (integral_nonneg fun x => sq_nonneg _) hl2 n
      _ ≤ Real.exp (s ^ 2) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (s ^ 2)]) n
      _ = Real.exp (1 / 16) := by rw [← Real.exp_nat_mul, s2]
      _ ≤ 5 / 4 := by
          have h3 := Real.add_one_le_exp (-(1 / 16) : ℝ)
          rw [Real.exp_neg] at h3
          have h4 := Real.exp_pos (1 / 16)
          have h5 : (15 / 16) * Real.exp (1 / 16) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right h3 h4.le
            rw [inv_mul_cancel₀ h4.ne'] at this; linarith
          linarith
  have hM : (Measure.pi fun _ : Fin n => law v) = M.withDensity fun x => ENNReal.ofReal (D x) := by
    haveI : IsProbabilityMeasure ((law u).withDensity fun x => ENNReal.ofReal (l x)) := by rw [← hlaw]; exact pv
    rw [hlaw]; exact pi_dens (law u) ml l0 l2 n
  -- the test function
  let f : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x => (Q x).real A
  have mf : Measurable f := (Q.measurable_coe hA).ennreal_toReal
  have f01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => ⟨measureReal_nonneg, measureReal_le_one⟩
  set a0 := (law u).real A
  set a1 := (law v).real A
  have hgap : |a1 - a0| = s * |(law q).real A - (law p).real A| / 2 := by
    have h1 : a1 - a0 = s * ((law q).real A - (law p).real A) / 2 := by
      show (law v).real A - (law u).real A = _
      have ip := (integ hp).integrableOn (s := A); have iq := (integ hq).integrableOn (s := A)
      rw [law_real hu hA, law_real hv hA, law_real hp hA, law_real hq hA]
      simp only [u, v]
      rw [integral_add (ip.const_mul _) (iq.const_mul _), integral_add (ip.const_mul _) (iq.const_mul _)]
      simp only [integral_const_mul]; ring
    rw [h1, abs_div, abs_mul, abs_of_pos s0, abs_two]
  set gap := |a1 - a0| with hgapd
  let h : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x => min |f x - a1| gap
  have mfa : ∀ a : ℝ, Measurable fun x => |f x - a| := fun a => (mf.sub_const a).abs
  have mh : Measurable h := (mfa a1).min measurable_const
  have h0 : ∀ x, 0 ≤ h x := fun x => le_min (abs_nonneg _) (abs_nonneg _)
  have hc := change M mD D0 DB D1 D2 mh h0 fun x => min_le_right _ _
  have ifa : Integrable (fun x => |f x - a0|) M := Integrable.of_bound (mfa a0).aestronglyMeasurable (1 + |a0|)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (f01 x).1]; linarith [(f01 x).2])
  have ih : Integrable h M := Integrable.of_bound mh.aestronglyMeasurable gap (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact min_le_right _ _)
  have hsum : gap ≤ ∫ x, |f x - a0| ∂M + ∫ x, h x ∂M := by
    rw [← integral_add ifa ih]
    calc gap = ∫ _, gap ∂M := by simp
      _ ≤ _ := integral_mono (integrable_const _) (ifa.add ih) fun x => by
          show gap ≤ |f x - a0| + min |f x - a1| gap
          rcases min_cases |f x - a1| gap with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
          · rw [hgapd, abs_sub_comm (f x) a1]
            calc |a1 - a0| = |(a1 - f x) + (f x - a0)| := by congr 1; ring
              _ ≤ |a1 - f x| + |f x - a0| := abs_add_le _ _
              _ = _ := add_comm _ _
          · linarith [abs_nonneg (f x - a0)]
  have htarget : |(law q).real A - (law p).real A| / 32 / √n = gap / 4 := by
    rw [hgap, hs]
    generalize |(law q).real A - (law p).real A| = z
    have h9 : √(n : ℝ) ≠ 0 := by positivity
    field_simp
    try ring_nf
  rw [htarget]
  by_cases hcase : gap / 4 ≤ ∫ x, |f x - a0| ∂M
  · refine ⟨u, hu, ?_⟩
    calc ENNReal.ofReal (gap / 4) ≤ ENNReal.ofReal (∫ x, |f x - a0| ∂M) := ENNReal.ofReal_le_ofReal hcase
      _ = ∫⁻ x, ENNReal.ofReal |f x - a0| ∂M := ofReal_integral_eq_lintegral_ofReal ifa (ae_of_all _ fun x => abs_nonneg _)
      _ ≤ _ := lintegral_mono fun x => tv_le _ _ hA
  · refine ⟨v, hv, ?_⟩
    have h1 : gap / 4 ≤ ∫ x, h x * D x ∂M := by push Not at hcase; linarith
    have ihD : Integrable (fun x => h x * D x) M := by
      refine Integrable.of_bound (mh.mul mD).aestronglyMeasurable (gap * 2 ^ n) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (h0 x) (D0 x))]
      exact mul_le_mul (min_le_right _ _) (DB x) (D0 x) (abs_nonneg _)
    calc ENNReal.ofReal (gap / 4) ≤ ENNReal.ofReal (∫ x, h x * D x ∂M) := ENNReal.ofReal_le_ofReal h1
      _ = ∫⁻ x, ENNReal.ofReal (h x * D x) ∂M :=
          ofReal_integral_eq_lintegral_ofReal ihD (ae_of_all _ fun x => mul_nonneg (h0 x) (D0 x))
      _ ≤ ∫⁻ x, ENNReal.ofReal (D x) * ENNReal.ofReal |f x - a1| ∂M := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (D0 x), mul_comm]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (D0 x))
      _ = ∫⁻ x, ENNReal.ofReal |f x - a1| ∂(Measure.pi fun _ : Fin n => law v) := by
          rw [hM, lintegral_withDensity_eq_lintegral_mul _ mD.ennreal_ofReal (mfa a1).ennreal_ofReal]; rfl
      _ ≤ _ := lintegral_mono fun x => tv_le _ _ hA

end P2601

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715_c2.main := by
  rintro d b g C L ⟨p, hp, q, hq, hne⟩
  haveI := P2601.law_prob hp
  haveI := P2601.law_prob hq
  obtain ⟨A, hA, hA2⟩ : ∃ A, MeasurableSet A ∧ (OMA.S_arxiv_2601_06715_c2.law q).real A ≠
      (OMA.S_arxiv_2601_06715_c2.law p).real A := by
    by_contra h
    push Not at h
    apply hne
    ext A hA
    rw [← ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)]
    exact (h A hA).symm
  refine ⟨_, div_pos (abs_pos.2 (sub_ne_zero.2 hA2)) (by norm_num : (0 : ℝ) < 32), fun n hn Q hQ => ?_⟩
  exact P2601.lower hp hq hA hn Q
