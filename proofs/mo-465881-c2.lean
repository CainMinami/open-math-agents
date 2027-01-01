import OMAStatements.S_mo_465881_c2
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_465881_c2
open scoped NNReal Topology

private lemma stepBound {X Z : ℝ≥0 → ℝ} {b : ℝ} (hz : trailing X Z b)
    {s t : ℝ≥0} (hst : s ≤ t) : max b (X t - X s) ≤ Z t - Z s := by
  have h := (hz.2 t).2
  have hb : b + Z s - X t ≤ Z t - X t :=
    h (Or.inr ⟨s, t, hst, le_rfl, rfl⟩)
  have hm : Z s - X s ≤ Z t - X t := by
    apply h
    rcases (hz.2 s).1 with e | ⟨i,n,hi,hn,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨i,n,hi,hn.trans hst,e⟩
  exact max_le (by linarith) (by linarith)

private lemma clipInt (μ b : ℝ) (v : ℝ≥0) :
    Integrable (fun y => max b y) (gaussianReal μ v) :=
  (integrable_const b).sup ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp))

private lemma gain (μ b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    μ < ∫ y, max b y ∂gaussianReal μ v := by
  let : Measure.IsOpenPosMeasure (gaussianReal μ v) :=
    ⟨fun U hU hne hzero => hU.measure_ne_zero volume hne
      (gaussianReal_absolutelyContinuous' μ hv hzero)⟩
  have hi : Integrable (fun x : ℝ => x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)
  have hp := integral_pos_of_integrable_nonneg_nonzero (x := b-1)
    (by fun_prop : Continuous (fun y : ℝ => max b y - y))
    ((clipInt μ b v).sub hi) (fun y => sub_nonneg.mpr (le_max_right _ _))
    (by dsimp; linarith [le_max_left b (b-1)])
  simp only [integral_sub (clipInt μ b v) hi, integral_id_gaussianReal] at hp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_465881_c2.main := by
  intro Ω m P inst B Z μ σ b hB hμ hσ hb hmeas hz
  have law (s h : ℝ≥0) :
      HasLaw (fun ω => (σ : ℝ) * (B (s+h) ω - B s ω) + μ * (h : ℝ))
        (gaussianReal (μ * (h : ℝ)) (σ ^ 2 * h)) P := by
    have hd : nndist ((s+h : ℝ≥0) : ℝ) (s : ℝ) = h := by
      ext
      simp
    have hl := hB.hasLaw_sub (s+h) s
    erw [hd] at hl
    have he : NNReal.mk ((σ : ℝ) ^ 2) (sq_nonneg _) = σ ^ 2 := rfl
    simpa only [Pi.sub_apply, mul_zero, zero_add, he] using
      gaussianReal_add_const (gaussianReal_const_mul hl σ) (μ * (h : ℝ))
  constructor
  · intro s h x
    rw [← (law s h).measure_eq (p := fun y => max b y ≤ x)
      (measurableSet_le (by fun_prop) measurable_const)]
    apply measure_mono_ae
    filter_upwards [hz] with ω hw
    intro hx
    have hh := stepBound hw (show s ≤ s+h by simp)
    simp only [NNReal.coe_add] at hh
    exact le_trans (by apply max_le_max le_rfl; linarith : max b
      ((σ : ℝ) * (B (s+h) ω - B s ω) + μ * (h : ℝ)) ≤
      max b (σ * B (s+h) ω + μ * ((s : ℝ) + h) - (σ * B s ω + μ * (s : ℝ)))) (hh.trans hx)
  · refine ⟨gain μ b (pow_ne_zero _ hσ.ne'), ?_⟩
    let D (i : ℕ) (ω : Ω) := (σ : ℝ) * (B (↑(i+1 : ℕ)) ω - B i ω) + μ
    let Y (i : ℕ) := (max b) ∘ D i
    have hd (i : ℕ) : HasLaw (D i) (gaussianReal μ (σ ^ 2)) P := by
      simpa [D] using law i 1
    have hi : Integrable (Y 0) P := by
      have hi' := clipInt μ b (σ ^ 2)
      rw [← (hd 0).map_eq] at hi'
      exact hi'.comp_aemeasurable (hd 0).aemeasurable
    have hind := hB.hasIndepIncrements.nat (t := fun n : ℕ => (n : ℝ≥0))
      (fun _ _ h => Nat.cast_le.mpr h)
    have hf : Measurable (fun x : ℝ => max b (σ * x + μ)) := by fun_prop
    have hm : Measurable (max b) := by fun_prop
    have hs := strong_law_ae_real Y hi
      (fun i j hij => (hind.indepFun hij).comp hf hf)
      (fun i => ((hd i).identDistrib (hd 0)).comp hm)
    have he : (∫ ω, Y 0 ω ∂P) = ∫ y, max b y ∂gaussianReal μ (σ ^ 2) :=
      (hd 0).integral_comp hm.aestronglyMeasurable
    rw [he] at hs
    filter_upwards [hz, hs] with ω hw hlim
    have hsum (n : ℕ) : (∑ i ∈ Finset.range n, Y i ω) ≤ Z n ω := by
      induction n with
      | zero => simpa using hw.1.ge
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hh := stepBound hw (show (n : ℝ≥0) ≤ ↑(n+1 : ℕ) by simp)
        have hy : Y n ω ≤ Z (↑(n+1 : ℕ)) ω - Z n ω := by
          refine le_trans (max_le_max le_rfl ?_) hh
          dsimp [D]
          push_cast
          linarith
        linarith
    intro c hc hcv
    obtain ⟨d, hcd, hdv⟩ := exists_between hcv
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hdv))
    obtain ⟨M, hM⟩ := exists_nat_gt ((c - b) / (d - c))
    refine eventually_atTop.2 ⟨↑(max N (M+1)), ?_⟩
    intro t ht
    let n := ⌊t⌋₊
    have hn : max N (M+1) ≤ n := Nat.le_floor ht
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdn := (lt_div_iff₀ hn0).mp (hN n (le_trans (le_max_left _ _) hn))
    have hgap := (div_lt_iff₀ (sub_pos.mpr hcd)).mp
      (hM.trans (show (M : ℝ) < n by exact_mod_cast (show M < n by omega)))
    have ht' : (t : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one t
    have hlast := (le_max_left _ _).trans (stepBound hw (Nat.floor_le (show 0 ≤ t from zero_le)))
    change b ≤ Z t ω - Z n ω at hlast
    linarith [hsum n, mul_lt_mul_of_pos_left ht' (hμ.trans hc)]
