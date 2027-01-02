import OMAStatements.S_mo_392480_c2

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_392480_c2.main := by
  intro ρ c hρ _ hc B
  let a (k : ℕ) := max c (max (B k) (k : ℝ))
  have ha (k : ℕ) : 0 < a k := hc.trans_le (le_max_left _ _)
  let p (k : ℕ) : unitInterval :=
    ⟨c / a k, div_nonneg hc.le (ha k).le, (div_le_one (ha k)).2 (le_max_left _ _)⟩
  let P (k : ℕ) := bernoulliMeasure true false (p k)
  haveI : ∀ k, IsProbabilityMeasure (P k) := fun k => by unfold P; infer_instance
  let μ := Measure.infinitePi P
  let f (k : ℕ) (b : Bool) := if b then a k else (0 : ℝ)
  let X (k : ℕ) (ω : ℕ → Bool) := f k (ω k)
  have mf (k : ℕ) : Measurable (f k) := measurable_of_countable _
  have mx (k : ℕ) : StronglyMeasurable (X k) :=
    ((mf k).comp (measurable_pi_apply k)).stronglyMeasurable
  have hi : iIndepFun X μ := iIndepFun_infinitePi (P := P) (X := f) mf
  have hn (k : ℕ) (ω : ℕ → Bool) : 0 ≤ X k ω := by
    unfold X f
    split
    · exact (ha k).le
    · exact le_rfl
  have he (k : ℕ) : (∫ ω, X k ω ∂μ) = c := by
    change (∫ ω : ℕ → Bool, f k (ω k) ∂Measure.infinitePi P) = c
    rw [← integral_map (measurable_pi_apply k).aemeasurable
      (mf k).aestronglyMeasurable, Measure.infinitePi_map_eval]
    unfold P
    rw [integral_bernoulliMeasure]
    simp [f, p, div_mul_cancel₀ _ (ha k).ne']
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, Filtration.natural X mx,
    X, hn, fun k => (Filtration.stronglyAdapted_natural mx k).measurable, ?_, ?_, ?_⟩
  · intro k
    change Integrable (f k ∘ fun ω : ℕ → Bool => ω k) (Measure.infinitePi P)
    apply Integrable.comp_aemeasurable _ (measurable_pi_apply k).aemeasurable
    rw [Measure.infinitePi_map_eval]
    exact integrable_bernoulliMeasure _ _ _ _
  · intro k
    filter_upwards [hi.condExp_natural_ae_eq_of_lt mx (Nat.lt_succ_self k)] with ω h
    rw [h, he]
    exact le_add_of_nonneg_left (mul_nonneg hρ.le (hn k ω))
  · intro k M _ hM
    have ht (ω : ℕ → Bool) :
        X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) = X k ω := by
      have hm : M ≤ a k := hM.trans (le_max_right _ _)
      unfold X f
      cases ω k <;> simp [hm]
    simp_rw [ht]
    exact he k
