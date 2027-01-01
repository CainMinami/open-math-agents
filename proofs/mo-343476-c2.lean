import OMAStatements.S_mo_343476_c2

open MeasureTheory OMA.S_mo_343476_c2

private lemma bound {A : Type} [MeasurableSpace A] {m : Measure A} [SigmaFinite m]
    {f : A → ℝ} {g : A × A → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 (m.prod m)) :
    Integrable (fun p => (f p.1 * f p.2) * g p) (m.prod m) ∧
    (∫ p, |(f p.1 * f p.2) * g p| ∂m.prod m) ≤
      (∫ x, f x ^ 2 ∂m) * Real.sqrt (∫ p, g p ^ 2 ∂m.prod m) := by
  let F := fun p : A × A => f p.1 * f p.2
  have hs := (memLp_two_iff_integrable_sq hf.1).mp hf
  have hF : MemLp F 2 (m.prod m) := by
    have hm : AEStronglyMeasurable F (m.prod m) := hf.1.comp_fst.mul hf.1.comp_snd
    apply (memLp_two_iff_integrable_sq hm).mpr
    simp only [F, mul_pow]
    exact hs.mul_prod hs
  refine ⟨hF.integrable_mul hg, ?_⟩
  have hh : Real.HolderConjugate 2 2 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have b := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := m.prod m) hh
    (f := fun p => |F p|) (g := fun p => |g p|)
    (Filter.Eventually.of_forall fun p => abs_nonneg _) (Filter.Eventually.of_forall fun p => abs_nonneg _)
    (by norm_num; exact hF.abs) (by norm_num; exact hg.abs)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, F, mul_pow] at b
  rw [integral_prod_mul (fun x => f x ^ 2) (fun x => f x ^ 2),
    Real.sqrt_mul_self (integral_nonneg fun x => sq_nonneg (f x))] at b
  simpa only [abs_mul] using b

theorem OMA.solution : type_of% @OMA.S_mo_343476_c2.main := by
  intro X T _ _ μ ν _ _ φ a C hφ hu ha hs hC
  let ρ := (μ.prod μ).prod (ν.prod ν)
  let S := fun n (p : X × X) => φ n p.1 * φ n p.2
  let D := fun n (p : T × T) => (a n p.1 * a n p.2) * C p
  let K := Real.sqrt (∫ _ : X × X, (1 : ℝ) ^ 2 ∂μ.prod μ)
  have hx (n : ℕ) : Integrable (S n) (μ.prod μ) ∧
      (∫ p, |S n p| ∂μ.prod μ) ≤ K := by
    have b := bound (hφ n) (g := fun _ => 1) (memLp_const 1)
    simpa only [S, K, mul_one, hu, one_mul] using b
  have hi (n : ℕ) : Integrable (term φ a C n) ρ :=
    (hx n).1.mul_prod (bound (ha n) hC).1
  refine ⟨hi, ?_⟩
  have hsum : Summable (fun n => ∫ z, |term φ a C n z| ∂ρ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun z => abs_nonneg _)
      ?_ ((hs.mul_right (Real.sqrt (∫ p, C p ^ 2 ∂ν.prod ν))).mul_left K)
    intro n
    change (∫ z, |S n z.1 * D n z.2| ∂(μ.prod μ).prod (ν.prod ν)) ≤ _
    simp_rw [abs_mul]
    rw [integral_prod_mul (fun p => |S n p|) (fun p => |D n p|)]
    exact mul_le_mul (hx n).2 (bound (ha n) hC).2
      (integral_nonneg fun _ => abs_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hsum, Summable.of_norm ?_⟩
  apply hsum.congr
  intro n
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(hi n).coeFn_toL1] with z hz
  rw [hz, Real.norm_eq_abs]
