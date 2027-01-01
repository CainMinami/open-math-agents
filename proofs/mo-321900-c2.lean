import OMAStatements.S_mo_321900_c2

open MeasureTheory OMA.S_mo_321900_c2
open scoped ComplexConjugate

private theorem separate {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) [μ.IsOpenPosMeasure] (D : Submodule ℂ (G → ℂ))
    (hc : ∀ f ∈ D, Continuous f)
    (hi : ∀ f ∈ D, ∀ g ∈ D, Integrable (fun x => f x * conj (g x)) μ)
    {u v : G → ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (he : ∀ g ∈ D, (∫ x, u x * conj (g x) ∂μ) = ∫ x, v x * conj (g x) ∂μ) :
    u = v := by
  have hd := D.sub_mem hu hv
  have hz : (∫ x, (u - v) x * conj ((u - v) x) ∂μ) = 0 := by
    have hsub := integral_sub (hi u hu _ hd) (hi v hv _ hd)
    rw [he _ hd, sub_self] at hsub
    simpa only [Pi.sub_apply, sub_mul] using hsub
  have h := hi _ hd _ hd
  simp only [Complex.mul_conj] at h hz
  have hr : (∫ x, Complex.normSq ((u - v) x) ∂μ) = 0 := by
    have hr := integral_re h
    rw [hz] at hr
    simpa using hr
  have ha := (integral_eq_zero_iff_of_nonneg
    (f := fun x => Complex.normSq ((u - v) x))
    (fun x => Complex.normSq_nonneg _) (by simpa using h.re)).mp hr
  apply Measure.eq_of_ae_eq (μ := μ) _ (hc _ hu) (hc _ hv)
  filter_upwards [ha] with x hx
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx)

theorem OMA.solution : type_of% @OMA.S_mo_321900_c2.main := by
  intro G _ _ _ _ _ μ _ _ D K t hc hi _ hD hF
  have swap (s : ℝ) (hs : s ∈ ({t, -t} : Set ℝ)) (f : G → ℂ) (hf : f ∈ D)
      (g : G → ℂ) (hg : g ∈ D) :
      (∫ x, transform μ K (-s) (transform μ K s f) x * conj (g x) ∂μ) =
      ∫ y, transform μ K s f y * (∫ x, K (-s) x y * conj (g x) ∂μ) ∂μ := by
    have h := integral_integral_swap
      (f := fun x y => K (-s) x y * transform μ K s f y * conj (g x))
      (hF s hs f hf g hg)
    simp only [integral_mul_const] at h
    refine h.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  constructor
  · intro h s hs f hf g hg
    rw [← swap s hs f hf g hg]
    rcases Set.mem_insert_iff.mp hs with rfl | hs'
    · rw [(h f hf).1]
    · rw [Set.mem_singleton_iff.mp hs', neg_neg, (h f hf).2]
  · intro h f hf
    have inv (s : ℝ) (hs : s ∈ ({t, -t} : Set ℝ)) :
        transform μ K (-s) (transform μ K s f) = f := by
      have hn : -s ∈ ({t, -t} : Set ℝ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
        rcases hs with rfl | hst
        · exact Or.inr rfl
        · exact Or.inl (by rw [hst, neg_neg])
      apply separate μ D hc hi (hD _ hn _ (hD _ hs _ hf)) hf
      intro g hg
      exact (swap s hs f hf g hg).trans (h s hs f hf g hg)
    exact ⟨inv t (by simp), by simpa only [neg_neg] using inv (-t) (by simp)⟩
