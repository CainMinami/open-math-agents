import OMAStatements.S_mo_220800_c2

/- Heavy-tail construction adapted from @connoranderson, proofs/mo-220800.lean. -/
namespace OMA.S_mo_220800_c2
open MeasureTheory Set
open scoped ENNReal NNReal
private instance sample_prob {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sample n μ) := by unfold sample; infer_instance
private lemma max_witness {n} (x : Arr n) : ∃ i, ‖x‖=|x i| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) Finset.univ_nonempty (fun i => ‖x i‖₊)
  exact ⟨i,congrArg (fun r : ℝ≥0 => (r:ℝ)) hi⟩
private noncomputable def weight (k : ℕ) : ℝ := (1/4)*(1/8)^k
private noncomputable def branch (s : ℝ) : Measure ℝ :=
  Measure.sum (fun k => ENNReal.ofReal (weight k) • Measure.dirac (s*2^k))
private noncomputable def heavy : Measure ℝ :=
  (ENNReal.ofReal (3/7) • Measure.dirac 0) + branch 1 + branch (-1)
private lemma wm (k p : ℕ) (s : ℝ) :
    weight k*(s*2^k)^p = (s^p/4)*(((2:ℝ)^p)/8)^k := by
  simp only [weight,mul_pow,div_pow,one_pow,←pow_mul,Nat.mul_comm k p]
  ring
private lemma branch_moment (s : ℝ) (p : ℕ) (hp : (2:ℝ)^p/8<1) :
    Integrable (fun x : ℝ => x^p) (branch s) ∧
      (∫ x,x^p ∂branch s) = (s^p/4)/(1-(2:ℝ)^p/8) := by
  have hg := hasSum_geometric_of_norm_lt_one (show ‖(2:ℝ)^p/8‖<1 by rwa [Real.norm_eq_abs,abs_of_pos (by positivity)])
  have hW : HasSum (fun k => weight k*(s*2^k)^p) ((s^p/4)/(1-(2:ℝ)^p/8)) := by
    simp only [wm,div_eq_mul_inv] at *
    exact hg.mul_left _
  have hn (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity
  have hw (k : ℕ) := ENNReal.toReal_ofReal (hn k)
  constructor
  · apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    apply hW.summable.abs.congr
    intro k
    simp only [hw,abs_mul,abs_of_nonneg (hn k),Real.norm_eq_abs]
  · unfold branch
    rw [integral_sum_dirac (by simp)]
    simpa [hw,smul_eq_mul] using hW.tsum_eq
private lemma heavy_all (p : ℕ) (hp : (2:ℝ)^p/8<1) :
    Integrable (fun x : ℝ => x^p) heavy ∧ (∫ x,x^p ∂heavy) =
      (3/7)*(0:ℝ)^p + ((1:ℝ)^p/4)/(1-2^p/8) + ((-1:ℝ)^p/4)/(1-2^p/8) := by
  have h := branch_moment 1 p hp
  have g := branch_moment (-1) p hp
  have h0 : Integrable (fun x : ℝ => x^p) (ENNReal.ofReal (3/7) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(h0.add_measure h.1).add_measure g.1,?_⟩
  rw [heavy,integral_add_measure (h0.add_measure h.1) g.1,integral_add_measure h0 h.1,
    integral_smul_measure,integral_dirac,h.2,g.2]
  norm_num [smul_eq_mul]
private lemma heavy_standard : standard heavy := by
  have h₀ := (heavy_all 0 (by norm_num)).2
  have h₁ := heavy_all 1 (by norm_num)
  have h₂ := heavy_all 2 (by norm_num)
  norm_num at h₀ h₁ h₂
  exact ⟨isProbabilityMeasure_iff_real.mpr h₀,h₁.1,h₂.1,h₁.2,h₂.2⟩
private lemma mass_at (s : ℝ) (k : ℕ) : ENNReal.ofReal (weight k) ≤ branch s {s*2^k} := by
  have h := Measure.le_sum (fun j => ENNReal.ofReal (weight j) • Measure.dirac (s*2^j)) k {s*2^k}
  simpa [branch] using h
private lemma heavy_cancel (k : ℕ) : 1/(16*((2:ℝ)^k)^6) ≤ dropProb heavy heavy 0 (2^k) := by
  let := heavy_standard.1
  let x : ℝ := 2^k
  have w : 0 ≤ weight k := by unfold weight; positivity
  have a : weight k ≤ heavy.real {x} := by
    rw [←ENNReal.toReal_ofReal w]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    calc _ ≤ branch 1 {x} := by simpa [x] using mass_at 1 k
         _ ≤ _ := by unfold heavy; simp only [Measure.add_apply]; exact le_trans (le_add_self) le_self_add
  have b : weight k ≤ heavy.real {-x} := by
    rw [←ENNReal.toReal_ofReal w]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    calc _ ≤ branch (-1) {-x} := by simpa [x] using mass_at (-1) k
         _ ≤ _ := by unfold heavy; simp only [Measure.add_apply]; exact le_add_self
  calc _ = weight k*weight k := by
          unfold weight
          have h8 : (8:ℝ)^k = (2^k)^3 := by
            rw [show (8:ℝ)=2^3 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm]
          rw [one_div_pow,h8]
          ring
       _ ≤ heavy.real {x}*heavy.real {-x} := mul_le_mul a b w measureReal_nonneg

       _ = (sample 0 heavy).real {fun _ => x} * (sample 0 heavy).real {fun _ => -x} := by
         simp [sample, Measure.real, Measure.pi_singleton, Fin.prod_univ_one]
       _ = ((sample 0 heavy).prod (sample 0 heavy)).real
           ({fun _ => x} ×ˢ {fun _ => -x}) := (measureReal_prod_prod _ _).symm
       _ ≤ _ := by
         refine measureReal_mono ?_
         rintro ⟨u,v⟩ ⟨hu,hv⟩
         obtain rfl := mem_singleton_iff.mp hu
         obtain rfl := mem_singleton_iff.mp hv
         let a : Arr 0 := fun _ => x
         let b : Arr 0 := fun _ => -x
         change ‖a+b‖ + 2^k ≤ ‖a‖
         obtain ⟨i, hi⟩ := max_witness a
         obtain ⟨j, hj⟩ := max_witness (a+b)
         rw [hi, hj]
         simp [a, b, x]
private lemma slow (c : ℝ) (hc : 0<c) : ∃ t : ℝ, 1 ≤ t ∧ Real.exp (-c*t^2) < dropProb heavy heavy 0 t := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((Real.log 16+6*Real.log 2)/c+1)
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk1 : 1 ≤ (k:ℝ) := by linarith [show 0 ≤ (Real.log 16+6*Real.log 2)/c by positivity]
  have hkc : Real.log 16+6*Real.log 2 < k*c := (div_lt_iff₀ hc).mp (by linarith)
  have hkpow : 1+(k:ℝ) ≤ (2:ℝ)^k := by simpa only [mul_one,show (1:ℝ)+1=2 by norm_num] using one_add_mul_le_pow (a:=(1:ℝ)) (by norm_num) k
  refine ⟨2^k,by linarith,lt_of_lt_of_le ?_ (heavy_cancel k)⟩
  apply (Real.log_lt_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp,Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_pow]
  have hcmp := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by linarith : 0 ≤ (k:ℝ))
    (by positivity)).mpr (show (k:ℝ) ≤ 2^k by linarith)) hc.le
  have hr := mul_lt_mul_of_pos_right hkc (show 0 < (k:ℝ) by linarith)
  have hfin : Real.log 16+6*((k:ℝ)*Real.log 2) < c*(2^k)^2 := calc
    _ ≤ (Real.log 16+6*Real.log 2)*(k:ℝ) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) h16]
    _ < (k:ℝ)*c*k := hr
    _ ≤ _ := by nlinarith only [hcmp]
  push_cast
  linarith only [hfin]
end OMA.S_mo_220800_c2

open OMA.S_mo_220800_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220800_c2.main) := by
  intro h
  obtain ⟨c, hc, bound⟩ := h heavy heavy heavy_standard heavy_standard
  obtain ⟨t, ht, bad⟩ := slow c hc
  exact (bound 0 t (by linarith)).asymm bad
