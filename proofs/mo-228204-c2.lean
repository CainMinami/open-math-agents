import OMAStatements.S_mo_228204_c2

/- 混合分布的构造与 L² 上界沿用 mo-228204 的证明（@connoranderson）。 -/
namespace OMA.S_mo_228204_c2
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
noncomputable abbrev ν : Measure ℝ := gaussianReal 0 2
noncomputable def coupled (s : ℝ) : Measure (ℝ×ℝ) :=
  (γ.prod γ).map (fun p : ℝ×ℝ => (s*p.1,p.1+p.2))
noncomputable def joint : Measure (ℝ×ℝ) :=
  ((1:ℝ≥0∞)/4) • coupled 1 + ((1:ℝ≥0∞)/2) • coupled 2 + ((1:ℝ≥0∞)/4) • (γ.prod ν)
noncomputable def μX : Measure ℝ := ((1:ℝ≥0∞)/2) • γ + ((1:ℝ≥0∞)/2) • gaussianReal 0 4
private noncomputable abbrev D := γ.prod γ
private def S (p : ℝ×ℝ) := p.1+p.2
private lemma sum_map : D.map S = ν := by
  change Measure.conv γ γ = ν
  rw [gaussianReal_conv_gaussianReal]
  norm_num [ν]
private lemma twice_map : γ.map (2*·) = gaussianReal 0 4 := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  norm_num
private lemma cfst (s : ℝ) : (coupled s).map Prod.fst = γ.map (s*·) := by
  rw [coupled,Measure.map_map measurable_fst (by fun_prop)]
  change D.map ((s*·) ∘ Prod.fst) = _
  rw [←Measure.map_map (by fun_prop) measurable_fst]
  simp [D]
private lemma csnd (s : ℝ) : (coupled s).map Prod.snd = ν := by
  rw [coupled,Measure.map_map measurable_snd (by fun_prop)]
  exact sum_map
private lemma ratio_enn : ((1:ℝ≥0∞)/4)+1/4=1/2 ∧ (1:ℝ≥0∞)/2+1/2=1 := by
  constructor <;> apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;> norm_num [ENNReal.toReal_add]
private lemma marginals : joint.map Prod.fst = μX ∧ joint.map Prod.snd = ν := by
  constructor
  · simp only [joint,Measure.map_add _ _ measurable_fst,Measure.map_smul,cfst,one_mul,Measure.map_id',
      Measure.map_fst_prod,measure_univ,one_smul,twice_map,μX]
    rw [add_right_comm,←add_smul,ratio_enn.1]
  · simp only [joint,Measure.map_add _ _ measurable_snd,Measure.map_smul,csnd,
      Measure.map_snd_prod,measure_univ,one_smul]
    rw [add_right_comm,←add_smul,ratio_enn.1,←add_smul,ratio_enn.2,one_smul]
private lemma prob_joint : IsProbabilityMeasure joint := by
  constructor
  have h := congrArg (fun σ : Measure ℝ => σ Set.univ) marginals.2
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using h
end OMA.S_mo_228204_c2

namespace OMA.S_mo_228204_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
private lemma int_X {f : ℝ → ℝ} (h1 : Integrable f γ) (h4 : Integrable f (gaussianReal 0 4)) :
    (∫ x,f x ∂μX)=((∫ x,f x ∂γ)+(∫ x,f x ∂gaussianReal 0 4))/2 := by
  rw [μX,integral_add_measure (h1.smul_measure (by finiteness)) (h4.smul_measure (by finiteness))]
  simp only [integral_smul_measure, smul_eq_mul]
  norm_num
  ring
private lemma id_lp (v : ℝ≥0) : MemLp (id : ℝ→ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' _ (by norm_num)
private lemma gauss_sq (v : ℝ≥0) : (∫ z,z^2 ∂gaussianReal 0 v) = v := by
  have h := variance_eq_sub (id_lp v)
  simpa [variance_id_gaussianReal] using h.symm
private lemma stats : centered μX id ∧ centered ν id ∧ (∫ x,x^2 ∂μX)=5/2 ∧ (∫ y,y^2 ∂ν)=2 := by
  have h1 := id_lp 1
  have h4 := id_lp 4
  have hm : (∫ x,x ∂μX)=0 := by
    change (∫ x,id x ∂μX)=0
    rw [int_X (f := id) (h1.integrable (by norm_num)) (h4.integrable (by norm_num))]
    simp
  have hs : (∫ x,x^2 ∂μX)=5/2 := by
    change (∫ x,(id x)^2 ∂μX)=5/2
    rw [int_X h1.integrable_sq h4.integrable_sq]; simp only [id_eq,gauss_sq]; norm_num
  refine ⟨⟨measurable_id, ?_,hm⟩,⟨measurable_id,id_lp 2,integral_id_gaussianReal⟩,hs,?_⟩
  · apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    exact (h1.integrable_sq.smul_measure (by finiteness)).add_measure (h4.integrable_sq.smul_measure (by finiteness))
  · simpa using gauss_sq 2
private lemma l2_inner {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f g : α→ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x,f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  simp [hx,hy,mul_comm]
private lemma integral_cs {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f g : α→ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x,f x*g x ∂μ)^2 ≤ (∫ x,(f x)^2 ∂μ)*(∫ x,(g x)^2 ∂μ) := by
  simpa only [l2_inner,pow_two] using real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
end OMA.S_mo_228204_c2

namespace OMA.S_mo_228204_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
private lemma mS : Measurable S := measurable_fst.add measurable_snd
private lemma pS : MeasurePreserving S D ν := ⟨mS,sum_map⟩
private lemma imul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => f x*g x) μ := hf.integrable_mul hg
private lemma int_sum (g : ℝ→ℝ) (hg : Measurable g) : (∫ p,g (S p) ∂D) = ∫ z,g z ∂ν := by
  rw [←sum_map,integral_map mS.aemeasurable hg.aestronglyMeasurable]
private lemma int_left (f : ℝ→ℝ) : (∫ p : ℝ×ℝ,f p.1 ∂D)=∫ z,f z ∂γ := by
  simpa [D] using (integral_prod_mul (μ := γ) (ν := γ) f (fun _ => (1:ℝ)))
private lemma int_right (f : ℝ→ℝ) : (∫ p : ℝ×ℝ,f p.2 ∂D)=∫ z,f z ∂γ := by
  simpa [D] using (integral_prod_mul (μ := γ) (ν := γ) (fun _ => (1:ℝ)) f)
private lemma int_sq_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α→ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x,(f x+g x)^2 ∂μ)=(∫ x,(f x)^2 ∂μ)+2*(∫ x,f x*g x ∂μ)+(∫ x,(g x)^2 ∂μ) := by
  simp only [add_sq,mul_assoc]
  rw [integral_add (f := fun x => f x^2+2*(f x*g x)) (hf.integrable_sq.add ((imul hf hg).const_mul 2)) hg.integrable_sq,
    integral_add hf.integrable_sq ((imul hf hg).const_mul 2),integral_const_mul]
private lemma exchange {h g : ℝ→ℝ} (hh : MemLp h 2 γ) (hg : centered ν g) :
    (∫ p,h p.1*g (S p) ∂D)^2 ≤ (1/2:ℝ)*(∫ x,(h x)^2 ∂γ)*(∫ y,(g y)^2 ∂ν) := by
  let c := ∫ x,h x ∂γ
  let F := fun x => h x-c
  let G := fun p => g (S p)
  have hF : MemLp F 2 γ := hh.sub (memLp_const _)
  have hG : MemLp G 2 D := hg.2.1.comp_measurePreserving pS
  have hG0 : (∫ p,G p ∂D)=0 := (int_sum g hg.1).trans hg.2.2
  have hF0 : (∫ x,F x ∂γ)=0 := by
    dsimp [F]
    rw [integral_sub (hh.integrable (by norm_num)) (integrable_const _)]
    simp [c]
  have hFB : (∫ x,(F x)^2 ∂γ) ≤ ∫ x,(h x)^2 ∂γ := by
    change (∫ x,(h x - ∫ z,h z ∂γ)^2 ∂γ) ≤ _
    rw [←variance_eq_integral hh.aestronglyMeasurable.aemeasurable,variance_eq_sub hh]
    exact sub_le_self _ (sq_nonneg _)
  have hl := hF.comp_fst γ
  have hr := hF.comp_snd γ
  have hs : (∫ p,F p.2*G p ∂D) = ∫ p,F p.1*G p ∂D := by
    simpa [G,S,D,add_comm] using integral_prod_swap (μ := γ) (ν := γ) (fun p : ℝ×ℝ => F p.1*G p)
  have hcross : (∫ p,F p.1*G p ∂D) = ∫ p,h p.1*G p ∂D := by
    simp only [F,sub_mul]
    rw [integral_sub (imul (hh.comp_fst γ) hG) ((hG.integrable (by norm_num)).const_mul _),
      integral_const_mul,hG0,mul_zero,sub_zero]
  have hsum : (∫ p,(F p.1+F p.2)*G p ∂D)=2*(∫ p,h p.1*g (S p) ∂D) := by
    simp_rw [add_mul]
    rw [integral_add (imul hl hG) (imul hr hG),hs,hcross]
    ring
  have henergy : (∫ p : ℝ×ℝ,(F p.1+F p.2)^2 ∂D)=2*(∫ x,(F x)^2 ∂γ) := by
    rw [int_sq_add hl hr,int_left (fun z => F z^2),int_right (fun z => F z^2),
      integral_prod_mul,hF0]
    ring
  have hh' := integral_cs (hl.add hr) hG
  change (∫ p,(F p.1+F p.2)*G p ∂D)^2 ≤ (∫ p : ℝ×ℝ,(F p.1+F p.2)^2 ∂D)*(∫ p,G p^2 ∂D) at hh'
  rw [hsum,henergy,int_sum (fun y => g y^2) (hg.1.pow_const _)] at hh'
  nlinarith [mul_le_mul_of_nonneg_right hFB (integral_nonneg (fun y => sq_nonneg (g y)) (μ := ν))]
end OMA.S_mo_228204_c2

namespace OMA.S_mo_228204_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
private noncomputable def H (f : ℝ→ℝ) (z : ℝ) : ℝ := (1/4)*f z+(1/2)*f (2*z)
private lemma split_lp {f : ℝ→ℝ} (hf : centered μX f) :
    MemLp f 2 γ ∧ MemLp f 2 (gaussianReal 0 4) := by
  have h := hf.2.1.integrable_sq
  rw [μX,integrable_add_measure,integrable_smul_measure (by norm_num) (by finiteness)] at h
  exact ⟨(memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mpr h.1,
    (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mpr
      ((integrable_smul_measure (by norm_num) (by finiteness)).mp h.2)⟩
private lemma lp2 {f : ℝ→ℝ} (hf : centered μX f) : MemLp (fun x => f (2*x)) 2 γ :=
  (split_lp hf).2.comp_measurePreserving (show MeasurePreserving (2*·) γ (gaussianReal 0 4) from ⟨by fun_prop,twice_map⟩)
private lemma Hlp {f : ℝ→ℝ} (hf : centered μX f) : MemLp (H f) 2 γ :=
  ((split_lp hf).1.const_mul (1/4)).add ((lp2 hf).const_mul (1/2))
private lemma int_c {f g : ℝ→ℝ} (hf : Measurable f) (hg : Measurable g) (s : ℝ) :
    (∫ p,f p.1*g p.2 ∂coupled s) = ∫ p,f (s*p.1)*g (S p) ∂D := by
  rw [coupled,integral_map (φ := fun p : ℝ×ℝ => (s*p.1,p.1+p.2)) (by fun_prop) (by fun_prop)]
  rfl
private lemma score_repr {f g : ℝ→ℝ} (hf : centered μX f) (hg : centered ν g) :
    (∫ p,f p.1*g p.2 ∂joint) = ∫ p,H f p.1 * g (S p) ∂D := by
  have h1 : MemLp f 2 ((coupled 1).map Prod.fst) := by simpa only [cfst,one_mul,Measure.map_id'] using (split_lp hf).1
  have h2 : MemLp f 2 ((coupled 2).map Prod.fst) := by simpa only [cfst,twice_map] using (split_lp hf).2
  have hc (s : ℝ) (hs : MemLp f 2 ((coupled s).map Prod.fst)) : Integrable (fun p : ℝ×ℝ => f p.1*g p.2) (coupled s) :=
    imul (hs.comp_of_map measurable_fst.aemeasurable) (hg.2.1.comp_measurePreserving (show MeasurePreserving Prod.snd (coupled s) ν from ⟨measurable_snd,csnd _⟩))
  have h3 := imul ((split_lp hf).1.comp_fst ν) (hg.2.1.comp_snd γ)
  have h1' := (hc 1 h1).smul_measure (c := (1:ℝ≥0∞)/4) (by finiteness)
  have h2' := (hc 2 h2).smul_measure (c := (1:ℝ≥0∞)/2) (by finiteness)
  have h3' := h3.smul_measure (c := (1:ℝ≥0∞)/4) (by finiteness)
  rw [joint,integral_add_measure (h1'.add_measure h2') h3',integral_add_measure h1' h2']
  simp only [integral_smul_measure,smul_eq_mul,int_c hf.1 hg.1,integral_prod_mul,hg.2.2,mul_zero,
    add_zero,one_mul]
  have hG := hg.2.1.comp_measurePreserving pS
  have h1G : Integrable (fun p : ℝ×ℝ => f p.1*g (S p)) D := imul ((split_lp hf).1.comp_fst γ) hG
  have h2G : Integrable (fun p : ℝ×ℝ => f (2*p.1)*g (S p)) D := imul ((lp2 hf).comp_fst γ) hG
  simp only [H,add_mul,mul_assoc]
  rw [integral_add (h1G.const_mul _) (h2G.const_mul _),integral_const_mul,integral_const_mul]
  norm_num
private lemma Hsmall {f : ℝ→ℝ} (hf : centered μX f) :
    (∫ x,H f x^2 ∂γ) ≤ (5/8:ℝ)*(∫ x,f x^2 ∂μX) := by
  have h1 := (split_lp hf).1
  have h2 := lp2 hf
  have h4 := (split_lp hf).2
  have hfour : (∫ x,f (2*x)^2 ∂γ) = ∫ x,f x^2 ∂gaussianReal 0 4 := by
    rw [←twice_map,integral_map (φ := (2*·)) (by fun_prop) (hf.1.pow_const 2).aestronglyMeasurable]
  have h := integral_mono (Hlp hf).integrable_sq ((h1.integrable_sq.add h2.integrable_sq).const_mul (5/16)) (fun x => show H f x^2 ≤ (5/16)*(f x^2+f (2*x)^2) by dsimp [H]; nlinarith [sq_nonneg (2*f x-f (2*x))])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add h1.integrable_sq h2.integrable_sq,hfour] at h
  rw [int_X h1.integrable_sq h4.integrable_sq]
  linarith

open Filter Topology
open scoped RealInnerProductSpace

private lemma diag_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (a : SimpleFunc ℝ ℝ) :
    diagonal μ a = energy μ a := by
  let h := fun z : ℝ => z^2
  change _ = ∫ x, (a.map h) x ∂μ
  rw [← SimpleFunc.integral_eq_integral _ (SimpleFunc.integrable_of_isFiniteMeasure _),
    SimpleFunc.map_integral a h a.integrable_of_isFiniteMeasure (by simp [h])]
  rfl

private lemma table_eq (P : Measure (ℝ × ℝ)) [IsFiniteMeasure P] (a b : SimpleFunc ℝ ℝ) :
    table P a b = cross P a b := by
  let F := (a.comp Prod.fst measurable_fst).pair (b.comp Prod.snd measurable_snd)
  let h := fun z : ℝ × ℝ => z.1 * z.2
  change _ = ∫ x, (F.map h) x ∂P
  rw [← SimpleFunc.integral_eq_integral _ (SimpleFunc.integrable_of_isFiniteMeasure _),
    SimpleFunc.map_integral F h F.integrable_of_isFiniteMeasure (by simp [h])]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  have e : F ⁻¹' {(i,j)} = (a ⁻¹' {i}) ×ˢ (b ⁻¹' {j}) := by
    unfold F; rw [SimpleFunc.pair_preimage_singleton]
    rfl
  rw [e]
  rfl

private noncomputable def steps (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ) :=
  SimpleFunc.approxOn f hf Set.univ 0 (Set.mem_univ _) n

private lemma step_limit {α : Type} [MeasurableSpace α] {M : Measure α}
    {X Y : α → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : MemLp (f ∘ X) 2 M) (hj : MemLp (g ∘ Y) 2 M) :
    Tendsto (fun n => ∫ z, steps f hf n (X z) * steps g hg n (Y z) ∂M)
      atTop (𝓝 (∫ z, f (X z) * g (Y z) ∂M)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => 4 * ‖f (X z) * g (Y z)‖)
  · intro n
    exact (((steps f hf n).measurable.comp hX).mul
      ((steps g hg n).measurable.comp hY)).aestronglyMeasurable
  · exact (imul hi hj).norm.const_mul _
  · intro n
    refine ae_of_all _ fun z => ?_
    rw [norm_mul, norm_mul]
    have h := mul_le_mul
      (SimpleFunc.norm_approxOn_zero_le hf (Set.mem_univ _) (X z) n)
      (SimpleFunc.norm_approxOn_zero_le hg (Set.mem_univ _) (Y z) n)
      (norm_nonneg _) (by positivity)
    exact h.trans_eq (by ring)
  · refine ae_of_all _ fun z => ?_
    exact (SimpleFunc.tendsto_approxOn hf (Set.mem_univ _) (x := X z) (by simp)).mul
      (SimpleFunc.tendsto_approxOn hg (Set.mem_univ _) (x := Y z) (by simp))

private lemma energy_limit {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hi : MemLp f 2 μ) :
    Tendsto (fun n => energy μ (steps f hf n)) atTop (𝓝 (energy μ f)) := by
  simpa only [energy, pow_two, id_eq] using
    (step_limit (M := μ) measurable_id measurable_id hf hf hi hi)

section Criterion
variable {P : Measure (ℝ × ℝ)} {μ η : Measure ℝ} {f g : ℝ → ℝ} {q : ℝ}

private lemma en_nonneg (μ : Measure ℝ) (f : ℝ → ℝ) : 0 ≤ energy μ f :=
  integral_nonneg fun _ => sq_nonneg _

private lemma pull {α : Type} [MeasurableSpace α] {M : Measure α}
    {X : α → ℝ} (hm : MeasurePreserving X M μ) (hf : Measurable f) :
    (∫ z, f (X z) ∂M) = ∫ x, f x ∂μ := by
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]

private lemma cs (hx : MeasurePreserving Prod.fst P μ) (hy : MeasurePreserving Prod.snd P η)
    (hf : centered μ f) (hg : centered η g) :
    cross P f g ^ 2 ≤ energy μ f * energy η g := by
  have h := integral_cs (hf.2.1.comp_measurePreserving hx) (hg.2.1.comp_measurePreserving hy)
  simp only [Function.comp_apply] at h
  rw [pull hx (hf.1.pow_const 2), pull hy (hg.1.pow_const 2)] at h
  exact h

private lemma to_bound (hx : MeasurePreserving Prod.fst P μ) (hy : MeasurePreserving Prod.snd P η)
    (h : maximalSq P μ η = q) (hf : centered μ f) (hg : centered η g) :
    cross P f g ^ 2 ≤ q * (energy μ f * energy η g) := by
  have hb : BddAbove (attainable P μ η) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a,b,ha,hb,h1,h2,rfl⟩
    exact (div_le_iff₀ (mul_pos h1 h2)).2 (by rw [one_mul]; exact cs hx hy ha hb)
  rcases (en_nonneg μ f).eq_or_lt with e|ef
  · have c := cs hx hy hf hg
    simpa [← e] using c
  rcases (en_nonneg η g).eq_or_lt with e|eg
  · have c := cs hx hy hf hg
    simpa [← e] using c
  apply (div_le_iff₀ (mul_pos ef eg)).mp
  rw [← h]
  exact le_csSup hb (show score P μ η f g ∈ attainable P μ η from ⟨f,g,hf,hg,ef,eg,rfl⟩)

private lemma center_aux [IsProbabilityMeasure μ] (hf : Measurable f) (hi : MemLp f 2 μ) :
    centered μ (fun x => f x - ∫ z, f z ∂μ) ∧
    energy μ (fun x => f x - ∫ z, f z ∂μ) ≤ energy μ f := by
  refine ⟨⟨hf.sub measurable_const,hi.sub (memLp_const _),?_⟩,?_⟩
  · rw [integral_sub (hi.integrable (by norm_num)) (integrable_const _)]
    simp
  · unfold energy
    rw [← variance_eq_integral hf.aemeasurable, variance_eq_sub hi]
    exact sub_le_self _ (sq_nonneg _)

private lemma covariance_aux [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hx : MeasurePreserving Prod.fst P μ) (hy : MeasurePreserving Prod.snd P η)
    (hf : Measurable f) (hg : Measurable g) (hi : MemLp f 2 μ) (hj : MemLp g 2 η) :
    cross P (fun x => f x - ∫ z, f z ∂μ) (fun y => g y - ∫ z, g z ∂η) =
      cross P f g - cross (μ.prod η) f g := by
  have hi' := hi.comp_measurePreserving hx
  have hj' := hj.comp_measurePreserving hy
  have hc := (center_aux hg hj).1
  have hk := hc.2.1.comp_measurePreserving hy
  change MemLp (fun p : ℝ × ℝ => f p.1) 2 P at hi'
  change MemLp (fun p : ℝ × ℝ => g p.2) 2 P at hj'
  change MemLp (fun p : ℝ × ℝ => g p.2 - ∫ z, g z ∂η) 2 P at hk
  unfold cross
  simp only [sub_mul]
  rw [integral_sub (imul hi' hk) ((hk.integrable (by norm_num)).const_mul _),
      integral_const_mul, pull hy hc.1, hc.2.2, mul_zero, sub_zero]
  simp only [mul_sub]
  rw [integral_sub (imul hi' hj') ((hi'.integrable (by norm_num)).mul_const _),
    integral_mul_const, pull hx hf, integral_prod_mul]

private lemma necessity [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hx : MeasurePreserving Prod.fst P μ) (hy : MeasurePreserving Prod.snd P η)
    (hq : 0 ≤ q) (he : maximalSq P μ η = q) : tablesPSD P μ η q := by
  intro A B u v
  let a := A.map u
  let b := B.map v
  change 2 * (table P a b - table (μ.prod η) a b) ≤ q * diagonal μ a + diagonal η b
  rw [table_eq,table_eq,diag_eq,diag_eq]
  have hi := a.memLp_of_isFiniteMeasure 2 μ
  have hj := b.memLp_of_isFiniteMeasure 2 η
  have ha := center_aux a.measurable hi
  have hb := center_aux b.measurable hj
  have h := to_bound hx hy he ha.1 hb.1
  rw [covariance_aux hx hy a.measurable b.measurable hi hj] at h
  have hs := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ha.2 hb.2 (en_nonneg _ _) (en_nonneg _ _)) hq)
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hq (en_nonneg _ _)) (en_nonneg _ _))
  nlinarith only [hs, sq_nonneg (q * energy μ a - energy η b)]

private lemma extendPSD [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hx : MeasurePreserving Prod.fst P μ) (hy : MeasurePreserving Prod.snd P η)
    (ht : tablesPSD P μ η q) (hf : centered μ f) (hg : centered η g) :
    2 * cross P f g ≤ q * energy μ f + energy η g := by
  have hp : Tendsto (fun n => cross P (steps f hf.1 n) (steps g hg.1 n))
      atTop (𝓝 (cross P f g)) := step_limit measurable_fst measurable_snd hf.1 hg.1
        (hf.2.1.comp_measurePreserving hx) (hg.2.1.comp_measurePreserving hy)
  have hi : Tendsto (fun n => cross (μ.prod η) (steps f hf.1 n) (steps g hg.1 n))
      atTop (𝓝 (cross (μ.prod η) f g)) := step_limit measurable_fst measurable_snd hf.1 hg.1
        (hf.2.1.comp_fst η) (hg.2.1.comp_snd μ)
  have h0 : cross (μ.prod η) f g = 0 := by rw [cross, integral_prod_mul, hf.2.2, zero_mul]
  rw [h0] at hi
  have hl := (hp.sub hi).const_mul 2
  rw [sub_zero] at hl
  apply le_of_tendsto_of_tendsto' hl
    (((energy_limit hf.1 hf.2.1).const_mul q).add (energy_limit hg.1 hg.2.1))
  intro n
  have hn := ht (steps f hf.1 n) (steps g hg.1 n) id id
  dsimp only at hn
  rw [table_eq,table_eq,diag_eq,diag_eq] at hn
  exact hn

private lemma scale_center {c : ℝ} (hf : centered μ f) :
    centered μ (fun x => c * f x) := by
  refine ⟨measurable_const.mul hf.1,hf.2.1.const_mul _,?_⟩
  rw [integral_const_mul,hf.2.2,mul_zero]

private lemma scale_energy (μ : Measure ℝ) (f : ℝ → ℝ) (c : ℝ) :
    energy μ (fun x => c * f x) = c^2 * energy μ f := by
  simp only [energy, mul_pow, integral_const_mul]

private lemma sufficiency [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hx : MeasurePreserving Prod.fst P μ) (hy : MeasurePreserving Prod.snd P η)
    (ht : tablesPSD P μ η q) (hmem : q ∈ attainable P μ η) : maximalSq P μ η = q := by
  suffices IsGreatest (attainable P μ η) q from this.csSup_eq
  refine ⟨hmem,?_⟩
  rintro _ ⟨a,b,ha,hb,ea,eb,rfl⟩
  have h := extendPSD hx hy ht (scale_center (c := energy η b) ha)
    (scale_center (c := cross P a b) hb)
  have he : cross P (fun x => energy η b * a x) (fun y => cross P a b * b y) =
      (energy η b * cross P a b) * cross P a b := by
    unfold cross
    simp_rw [mul_mul_mul_comm (energy η b) (a _)]
    rw [integral_const_mul]
  rw [he, scale_energy, scale_energy] at h
  apply (div_le_iff₀ (mul_pos ea eb)).2
  apply le_of_mul_le_mul_left _ eb
  nlinarith only [h]

private lemma criterion (P : Measure (ℝ × ℝ)) (μ η : Measure ℝ) (hl : validLaw P μ η) :
    maximalSq P μ η = pearsonSq P μ η ↔ tablesPSD P μ η (pearsonSq P μ η) := by
  obtain ⟨hp,hx,hy,_,_,_,hi,hj,ex,ey⟩ := hl
  have : IsProbabilityMeasure μ := hx ▸ Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have : IsProbabilityMeasure η := hy ▸ Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hx' : MeasurePreserving Prod.fst P μ := ⟨measurable_fst,hx⟩
  have hy' : MeasurePreserving Prod.snd P η := ⟨measurable_snd,hy⟩
  exact ⟨necessity hx' hy' (div_nonneg (sq_nonneg _) (mul_pos ex ey).le),
    fun ht => sufficiency hx' hy' ht ⟨shift μ,shift η,(center_aux measurable_id hi).1,
      (center_aux measurable_id hj).1,ex,ey,rfl⟩⟩
end Criterion

/- 用两个特征函数值分离整个高斯族。 -/
private lemma normal_cf_norm (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    ‖charFun (gaussianReal m v) t‖ = Real.exp (-(v : ℝ) * t^2 / 2) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  ring

private lemma normal_test (m : ℝ) (v : ℝ≥0) :
    ‖charFun (gaussianReal m v) 2‖ = ‖charFun (gaussianReal m v) 1‖ ^ 4 := by
  rw [normal_cf_norm,normal_cf_norm, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma mix_cf (t : ℝ) :
    ‖charFun μX t‖ = (Real.exp (-1 * t^2 / 2) + Real.exp (-4 * t^2 / 2)) / 2 := by
  let F := fun x : ℝ => Complex.exp (t * x * Complex.I)
  have hi (v : ℝ≥0) : Integrable F (gaussianReal 0 v) := by
    apply (integrable_const (1 : ℝ)).mono' (by unfold F; fun_prop)
    exact ae_of_all _ fun x => by simp [F, Complex.norm_exp]
  have e : charFun μX t = ((charFun γ t + charFun (gaussianReal 0 4) t) / 2) := by
    simp only [charFun_apply_real, μX]
    rw [integral_add_measure ((hi 1).smul_measure (by finiteness))
      ((hi 4).smul_measure (by finiteness))]
    simp only [integral_smul_measure, Complex.real_smul]
    norm_num [γ]
    ring
  have hc (v : ℝ≥0) : charFun (gaussianReal 0 v) t =
      (Real.exp (-(v : ℝ) * t^2 / 2) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [e, hc, hc]
  norm_num only [NNReal.coe_one,NNReal.coe_ofNat]
  rw [← Complex.ofReal_add, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  norm_num

private lemma mix_test : ‖charFun μX 1‖ ^ 4 < ‖charFun μX 2‖ := by
  rw [mix_cf,mix_cf]
  let a := Real.exp (-(1/2))
  let b := Real.exp (-2)
  have ha : Real.exp (-2) = a^4 := by
    unfold a
    rw [← Real.exp_nat_mul]; norm_num
  have hb : Real.exp (-8) = b^4 := by
    unfold b
    rw [← Real.exp_nat_mul]; norm_num
  have hd : 0 < (a-b)^2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.exp_injective.ne (by norm_num)))
  have hpos : 0 < (7*a^2+10*a*b+7*b^2) := by unfold a b; positivity
  norm_num
  change ((a+b)/2)^4 < (Real.exp (-2) + Real.exp (-8))/2
  rw [ha,hb]
  nlinarith only [mul_pos hd hpos]

private lemma separation : ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℝ) (v : ℝ≥0),
    δ ≤ dist (frequencies μX) (frequencies (gaussianReal m v)) := by
  let U := {z : ℂ × ℂ | ‖z.1‖ ^ 4 < ‖z.2‖}
  have ho : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho (frequencies μX) mix_test
  refine ⟨δ,hδ,fun m v => le_of_not_gt fun h => ?_⟩
  have hn := hd (Metric.mem_ball.mpr (by rw [dist_comm]; exact h))
  exact (normal_test m v).not_gt hn

/- 在 |y| < t 上反射。这个保持高斯测度的对合只改变线性相关。 -/
private def band (t : ℝ) := {y : ℝ | |y| < t}
private lemma band_meas (t : ℝ) : MeasurableSet (band t) :=
  measurableSet_lt measurable_id.abs measurable_const

private noncomputable def reflectY (t y : ℝ) := if |y| < t then -y else y

private lemma meas_reflect (t : ℝ) : Measurable (reflectY t) :=
  Measurable.ite (band_meas t) measurable_id.neg measurable_id

private lemma reflect_twice (t y : ℝ) : reflectY t (reflectY t y) = y := by
  by_cases h : |y| < t <;> simp [reflectY,h]

private lemma reflect_preserves (t : ℝ) : MeasurePreserving (reflectY t) ν ν := by
  have hs := band_meas t
  have neg : ν.map (fun x => -x) = ν := by simp [ν,gaussianReal_map_neg]
  have inside : (ν.restrict (band t)).map (reflectY t) = ν.restrict (band t) := by
    have he : (fun x : ℝ => -x) ⁻¹' band t = band t := by ext; simp [band]
    have h := Measure.restrict_map (μ := ν) measurable_id.neg hs
    change (ν.map (fun x => -x)).restrict (band t) =
      (ν.restrict ((fun x : ℝ => -x) ⁻¹' band t)).map (fun x => -x) at h
    rw [he,neg] at h
    refine (Measure.map_congr ?_).trans h.symm
    filter_upwards [ae_restrict_mem hs] with x hx
    exact if_pos hx
  have outside : (ν.restrict (band t)ᶜ).map (reflectY t) = ν.restrict (band t)ᶜ := by
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    exact if_neg hx
  refine ⟨meas_reflect t, ?_⟩
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := ν) hs]
  rw [Measure.map_add _ _ (meas_reflect t),inside,outside,Measure.restrict_add_restrict_compl hs]

private noncomputable def lost (t : ℝ) := ∫ y in band t, y^2 ∂ν

private lemma lost_bounds {t : ℝ} (ht : 0 < t) : 0 < lost t ∧ lost t ≤ t^2 := by
  have hi : Integrable (fun y : ℝ => y^2) ν := stats.2.1.2.1.integrable_sq
  constructor
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y => sq_nonneg y) hi.integrableOn).2
    have hpos : 0 < ν (Set.Ioo 0 t) := by
      apply pos_of_ne_zero
      intro he
      have hz := gaussianReal_absolutelyContinuous' 0 (v := 2) (by norm_num) he
      rw [Real.volume_Ioo,sub_zero] at hz
      exact (ENNReal.ofReal_pos.mpr ht).ne' hz
    refine hpos.trans_le (measure_mono ?_)
    intro y hy
    exact ⟨pow_ne_zero _ hy.1.ne',by simpa [band,abs_of_pos hy.1] using hy.2⟩
  · calc
      lost t ≤ ∫ _ in band t, t^2 ∂ν := by
        apply integral_mono_ae hi.integrableOn (integrable_const _)
        filter_upwards [ae_restrict_mem (band_meas t)] with y hy
        exact (sq_le_sq.mpr (by rw [abs_of_pos ht]; exact le_of_lt hy))
      _ ≤ t^2 := by
        rw [setIntegral_const,smul_eq_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one

private lemma mixed_moment (t : ℝ) :
    (∫ y, y * reflectY t y ∂ν) = 2 - 2 * lost t := by
  have hi : Integrable (fun y : ℝ => y^2) ν := stats.2.1.2.1.integrable_sq
  have he : (fun y => y * reflectY t y) =
      (fun y => y^2 - 2 * (band t).indicator (fun z => z^2) y) := by
    funext y
    by_cases h : |y| < t <;> simp [reflectY,Set.indicator,band,h] <;> ring
  rw [he, integral_sub hi ((hi.indicator (band_meas t)).const_mul _),
    integral_const_mul, integral_indicator (band_meas t), stats.2.2.2]
  rfl

private lemma regression {g : ℝ → ℝ} (hg : centered ν g) :
    cross joint id g = 5/8 * (∫ y, y * g y ∂ν) := by
  have he : H id = fun x => (5/4) * x := by funext x; dsimp [H]; ring
  have hG : MemLp (fun p => g (S p)) 2 D := hg.2.1.comp_measurePreserving pS
  have hl : MemLp (fun p : ℝ × ℝ => p.1) 2 D := (id_lp 1).comp_fst γ
  have hr : MemLp (fun p : ℝ × ℝ => p.2) 2 D := (id_lp 1).comp_snd γ
  have hs : (∫ p, p.2 * g (S p) ∂D) = ∫ p, p.1 * g (S p) ∂D := by
    simpa [S,D,add_comm] using integral_prod_swap (μ := γ) (ν := γ)
      (fun p : ℝ × ℝ => p.1 * g (S p))
  have hi := int_sum (fun y => y * g y) (measurable_id.mul hg.1)
  have ha : (∫ y, y * g y ∂ν) = 2 * ∫ p, p.1 * g (S p) ∂D := by
    rw [← hi]
    change (∫ p, (p.1 + p.2) * g (S p) ∂D) = _
    simp_rw [add_mul]
    rw [integral_add (imul hl hG) (imul hr hG),hs,two_mul]
  rw [cross,score_repr stats.1 hg,he,ha]
  simp only [mul_assoc,integral_const_mul]
  ring

private noncomputable def twist (t : ℝ) (p : ℝ × ℝ) := (p.1,reflectY t p.2)
private lemma twist_meas (t : ℝ) : Measurable (twist t) :=
  measurable_fst.prodMk ((meas_reflect t).comp measurable_snd)

private noncomputable def law (t : ℝ) := joint.map (twist t)

private lemma shift_x : shift μX = id := by
  have hx : (∫ x,x ∂μX) = 0 := stats.1.2.2
  funext x
  simp [shift,hx]

private lemma shift_y : shift ν = id := by
  have hy : (∫ y,y ∂ν) = 0 := stats.2.1.2.2
  funext y
  simp [shift,hy]

private lemma valid_twist (t : ℝ) : validLaw (law t) μX ν := by
  have := prob_joint
  refine ⟨Measure.isProbabilityMeasure_map (twist_meas t).aemeasurable, ?_, ?_, ?_,
    gaussianReal_absolutelyContinuous _ (by norm_num), ⟨0,2,rfl⟩, stats.1.2.1,stats.2.1.2.1,?_,?_⟩
  · rw [law,Measure.map_map measurable_fst (twist_meas t)]
    exact marginals.1
  · rw [law,Measure.map_map measurable_snd (twist_meas t)]
    change joint.map (reflectY t ∘ Prod.snd) = ν
    rw [← Measure.map_map (meas_reflect t) measurable_snd,marginals.2,(reflect_preserves t).map_eq]
  · exact ((gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).smul_left _).add_left
      ((gaussianReal_absolutelyContinuous 0 (v := 4) (by norm_num)).smul_left _)
  · rw [shift_x]; norm_num [energy,stats.2.2.1]
  · rw [shift_y]; norm_num [energy,stats.2.2.2]

private lemma cross_twist (t : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cross (law t) f g = cross joint f (g ∘ reflectY t) := by
  rw [cross,law, integral_map (twist_meas t).aemeasurable (by fun_prop)]
  rfl

private lemma center_reflect (t : ℝ) {g : ℝ → ℝ} (hg : centered ν g) :
    centered ν (g ∘ reflectY t) ∧ energy ν (g ∘ reflectY t) = energy ν g :=
  ⟨⟨hg.1.comp (meas_reflect t), hg.2.1.comp_measurePreserving (reflect_preserves t),
    (pull (reflect_preserves t) hg.1).trans hg.2.2⟩,pull (reflect_preserves t) (hg.1.pow_const 2)⟩

private lemma pearson_twist (t : ℝ) :
    pearsonSq (law t) μX ν = 5/16 * (1 - lost t)^2 := by
  rw [pearsonSq,shift_x,shift_y,score,cross_twist t measurable_id measurable_id,
    regression (center_reflect t stats.2.1).1]
  simp only [Function.comp_apply,id_eq,mixed_moment,energy,stats.2.2.1,stats.2.2.2]
  ring

private lemma maximum_twist (t : ℝ) : maximalSq (law t) μX ν = 5/16 := by
  suffices IsGreatest (attainable (law t) μX ν) (5/16) from this.csSup_eq
  have hy := center_reflect t stats.2.1
  have ex : energy μX id = 5/2 := stats.2.2.1
  have ey : energy ν id = 2 := stats.2.2.2
  constructor
  · refine ⟨id, id ∘ reflectY t, stats.1, hy.1, by rw [ex]; norm_num,
      by rw [hy.2,ey]; norm_num, ?_⟩
    have he : (id ∘ reflectY t) ∘ reflectY t = id := funext (reflect_twice t)
    rw [score, cross_twist t measurable_id hy.1.1, he, regression stats.2.1, ex,hy.2,ey]
    simp only [id_eq, ← sq,stats.2.2.2]
    norm_num
  · rintro _ ⟨f,g,hf,hg,hf0,hg0,rfl⟩
    have hk := center_reflect t hg
    apply (div_le_iff₀ (mul_pos hf0 hg0)).mpr
    rw [cross_twist t hf.1 hg.1,← hk.2,cross,score_repr hf hk.1]
    have h := exchange (Hlp hf) hk.1
    have hu := mul_le_mul_of_nonneg_right (Hsmall hf) (en_nonneg ν (g ∘ reflectY t))
    unfold energy at hu ⊢
    nlinarith only [h,hu]

private lemma near (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Measure (ℝ × ℝ), validLaw P μX ν ∧ maximalSq P μX ν = 5/16 ∧
      0 < pearsonSq P μX ν ∧ 0 < maximalSq P μX ν - pearsonSq P μX ν ∧
      maximalSq P μX ν - pearsonSq P μX ν < ε := by
  let t := min (1/2 : ℝ) ε
  have ht : 0 < t := lt_min (by norm_num) hε
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have ht2 : t ≤ ε := min_le_right _ _
  obtain ⟨hl,hu⟩ := lost_bounds ht
  have hlt : lost t < 1 := by nlinarith
  have hle : lost t ≤ ε := by nlinarith
  refine ⟨law t, valid_twist t,maximum_twist t,?_⟩
  rw [maximum_twist,pearson_twist]
  refine ⟨mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hlt)),?_,?_⟩
  · nlinarith [mul_pos hl (sub_pos.mpr hlt)]
  · nlinarith [sq_nonneg (lost t)]

end OMA.S_mo_228204_c2

open OMA.S_mo_228204_c2

theorem OMA.solution : type_of% @OMA.S_mo_228204_c2.main := by
  obtain ⟨δ,hδ,hd⟩ := separation
  exact ⟨criterion,μX,δ,hδ,hd,near⟩
