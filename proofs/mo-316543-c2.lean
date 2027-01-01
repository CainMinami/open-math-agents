import OMAStatements.S_mo_316543_c2
import Mathlib

namespace SobK
open OMA.S_mo_316543_c2 MeasureTheory
open scoped NNReal ENNReal ContDiff

variable {n : ℕ} {Ω : Set (Space n)} {p q : ℝ≥0∞}

lemma restrict_weak {u : Space n → ℝ} {h : Fin n → Space n → ℝ}
    (H : HasWeakGradient Set.univ u h) : HasWeakGradient Ω u h := by
  intro i φ h1 h2 h3
  have := H i φ h1 h2 (Set.subset_univ _)
  rw [Measure.restrict_univ] at this
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero,
    this]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun hc => hx (h3 hc), mul_zero]
  · intro x hx
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) fun hc => hx (h3 hc)]
    simp

lemma restrict_sob {u : Space n → ℝ} {h : Fin n → Space n → ℝ}
    (H : IsSobolev Set.univ p u h) : IsSobolev Ω p u h :=
  ⟨H.1.mono_measure (Measure.restrict_mono_set _ (Set.subset_univ _)),
    fun i => (H.2.1 i).mono_measure (Measure.restrict_mono_set _ (Set.subset_univ _)),
    restrict_weak H.2.2⟩

lemma restrict_norm (u : Space n → ℝ) (h : Fin n → Space n → ℝ) :
    sobolevNorm Ω p u h ≤ sobolevNorm Set.univ p u h :=
  add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (Set.subset_univ _)))
    (Finset.sum_le_sum fun i _ =>
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (Set.subset_univ _)))

lemma null_sob {N : Space n → ℝ} (hN : N =ᵐ[volume.restrict Ω] 0) :
    IsSobolev Ω p N 0 ∧ sobolevNorm Ω p N 0 = 0 := by
  refine ⟨⟨(memLp_congr_ae hN).2 MemLp.zero, fun i => MemLp.zero, ?_⟩, ?_⟩
  · intro i φ _ _ _
    have : (fun x => N x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict Ω] 0 := by
      filter_upwards [hN] with x hx
      simp [hx]
    rw [integral_congr_ae this]
    simp
  · simp [sobolevNorm, eLpNorm_congr_ae hN]

lemma ext_null {E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ)} (hp : p ≠ 0) (hE : IsExtension E Ω p)
    {N : Space n → ℝ} (hN : N =ᵐ[volume.restrict Ω] 0) :
    E N =ᵐ[volume.restrict Set.univ] 0 := by
  obtain ⟨C, hC⟩ := hE
  obtain ⟨-, h, h1, h2⟩ := hC N 0 (null_sob hN).1
  rw [(null_sob hN).2, mul_zero] at h2
  have h3 : eLpNorm (E N) p (volume.restrict Set.univ) = 0 :=
    le_antisymm (le_trans le_self_add h2) zero_le
  exact (eLpNorm_eq_zero_iff h1.1.1 hp).1 h3

lemma ext_ae {E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ)} (hp : p ≠ 0) (hE : IsExtension E Ω p)
    (hE' : IsExtension E Ω q) {f : Space n → ℝ} (hf : InSum Ω p q f) :
    E f =ᵐ[volume.restrict Ω] f := by
  obtain ⟨f₀, g₀, f₁, g₁, h0, h1, h⟩ := hf
  have hN : f - f₀ - f₁ =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [h] with x hx
    simp [hx]
  have e1 := ae_mono (Measure.restrict_mono_set volume (Set.subset_univ Ω)) (ext_null hp hE hN)
  obtain ⟨C, hC⟩ := hE
  obtain ⟨C', hC'⟩ := hE'
  have hs : E f = E (f - f₀ - f₁) + E f₀ + E f₁ := by
    rw [← map_add, ← map_add]; congr 1; abel
  rw [hs]
  filter_upwards [h, e1, (hC _ _ h0).1, (hC' _ _ h1).1] with x a1 a2 a3 a4
  simp only [Pi.add_apply, Pi.zero_apply] at a1 a2 ⊢
  rw [a1, a2, a3, a4, zero_add]

lemma K_left {E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ)} {f : Space n → ℝ}
    (hf : E f =ᵐ[volume.restrict Ω] f) (t : ℝ≥0) : K Ω p q t f ≤ K Set.univ p q t (E f) := by
  refine le_sInf ?_
  rintro _ ⟨f₀, g₀, f₁, g₁, h0, h1, h, rfl⟩
  have h' := ae_mono (Measure.restrict_mono_set volume (Set.subset_univ Ω)) h
  refine le_trans (sInf_le ⟨f₀, g₀, f₁, g₁, restrict_sob h0, restrict_sob h1, hf.symm.trans h', rfl⟩) ?_
  gcongr <;> exact restrict_norm _ _

lemma K_right {E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ)} (hp : p ≠ 0) (hE : IsExtension E Ω p)
    (hE' : IsExtension E Ω q) : ∃ C : ℝ≥0, ∀ f t, K Set.univ p q t (E f) ≤ C * K Ω p q t f := by
  have hE0 := hE
  obtain ⟨C₀, hC₀⟩ := hE
  obtain ⟨C₁, hC₁⟩ := hE'
  refine ⟨1 + C₀ + C₁, fun f t => ?_⟩
  have hne : ((1 + C₀ + C₁ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have : (1 + C₀ + C₁ : ℝ≥0) ≠ 0 := by positivity
    exact_mod_cast this
  rw [← ENNReal.div_le_iff' hne ENNReal.coe_ne_top]
  refine le_sInf ?_
  rintro _ ⟨f₀, g₀, f₁, g₁, h0, h1, h, rfl⟩
  rw [ENNReal.div_le_iff' hne ENNReal.coe_ne_top]
  have hN : f - f₀ - f₁ =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [h] with x hx
    simp [hx]
  have e1 := ext_null hp hE0 hN
  obtain ⟨-, k₀, a0, b0⟩ := hC₀ _ _ h0
  obtain ⟨-, k₁, a1, b1⟩ := hC₁ _ _ h1
  have hs : E f = E (f - f₀ - f₁) + E f₀ + E f₁ := by
    rw [← map_add, ← map_add]; congr 1; abel
  have hd : E f =ᵐ[volume.restrict Set.univ] E f₀ + E f₁ := by
    rw [hs]
    filter_upwards [e1] with x hx
    simp only [Pi.add_apply, hx, Pi.zero_apply, zero_add]
  refine le_trans (sInf_le ⟨_, k₀, _, k₁, a0, a1, hd, rfl⟩) ?_
  have c0 : (C₀ : ℝ≥0∞) ≤ ((1 + C₀ + C₁ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (le_add_self.trans le_self_add : C₀ ≤ 1 + C₀ + C₁)
  have c1 : (C₁ : ℝ≥0∞) ≤ ((1 + C₀ + C₁ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (le_add_self : C₁ ≤ 1 + C₀ + C₁)
  rw [mul_add, mul_left_comm]
  exact add_le_add (b0.trans (mul_le_mul_left c0 _))
    (mul_le_mul_right (b1.trans (mul_le_mul_left c1 _)) _)

lemma interp_mono {Ω' : Set (Space n)} {f f' : Space n → ℝ} {C : ℝ≥0}
    (h : ∀ t, K Ω p q t f ≤ C * K Ω' p q t f') (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    interpNorm Ω p q θ s f ≤ C * interpNorm Ω' p q θ s f' := by
  unfold interpNorm
  have h1 : ∀ t : ℝ, (ENNReal.ofReal (t ^ (-θ)) * K Ω p q t.toNNReal f) ^ s * ENNReal.ofReal t⁻¹ ≤
      (C : ℝ≥0∞) ^ s *
        ((ENNReal.ofReal (t ^ (-θ)) * K Ω' p q t.toNNReal f') ^ s * ENNReal.ofReal t⁻¹) := by
    intro t
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hs.le) _
    rw [mul_left_comm]
    exact mul_le_mul_right (h _) _
  have hC : (C : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.coe_ne_top
  calc _ ≤ (∫⁻ t in Set.Ioi (0 : ℝ), (C : ℝ≥0∞) ^ s *
        ((ENNReal.ofReal (t ^ (-θ)) * K Ω' p q t.toNNReal f') ^ s * ENNReal.ofReal t⁻¹)) ^ (1 / s) := by
        exact ENNReal.rpow_le_rpow (lintegral_mono h1) (by positivity)
    _ = _ := by
        rw [lintegral_const_mul' _ _ hC, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one]

end SobK

open OMA.S_mo_316543_c2 MeasureTheory SobK in
theorem OMA.solution : type_of% @OMA.S_mo_316543_c2.main := by
  intro n Ω hO hB p q hp hpq E hE hE'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨C, hC⟩ := K_right hp0 hE hE'
  have hl : ∀ f, InSum Ω p q f → ∀ θ s : ℝ, 0 < s →
      interpNorm Ω p q θ s f ≤ interpNorm Set.univ p q θ s (E f) := by
    intro f hf θ s hs
    have := interp_mono (C := 1) (fun t => by
      simpa using K_left (p := p) (q := q) (ext_ae hp0 hE hE' hf) t) θ hs
    simpa using this
  have hr : ∀ f, ∀ θ s : ℝ, 0 < s →
      interpNorm Set.univ p q θ s (E f) ≤ C * interpNorm Ω p q θ s f :=
    fun f θ s hs => interp_mono (hC f) θ hs
  refine ⟨⟨C, fun f hf => ⟨fun t => ⟨K_left (ext_ae hp0 hE hE' hf) t, hC f t⟩,
    fun θ s hs => ⟨hl f hf θ s hs, hr f θ s hs⟩⟩⟩, ?_⟩
  intro r θ hpr hrq ⟨A, hA⟩
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_le.trans_lt hpr).ne' (hrq.trans_le le_top).ne
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  have hsum : ∀ f g, IsSobolev Ω r f g → InSum Ω p q f := by
    intro f g h
    refine ⟨f, g, 0, 0, ⟨h.1.mono_exponent hpr.le, fun i => (h.2.1 i).mono_exponent hpr.le, h.2.2⟩,
      (null_sob (Filter.EventuallyEq.refl _ _)).1, by simp⟩
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨A * D, fun f g h => ?_⟩
    obtain ⟨-, k, h1, h2⟩ := hD f g h
    calc _ ≤ _ := hl f (hsum f g h) θ _ hr0
      _ ≤ _ := (hA (E f)).1 k h1
      _ ≤ A * (D * sobolevNorm Ω r f g) := by gcongr
      _ = _ := by push_cast; rw [mul_assoc]
  · rintro ⟨B, hB'⟩
    refine ⟨A * (C * B), fun f g h => ⟨ext_ae hp0 hE hE' (hsum f g h), ?_⟩⟩
    have h1 : interpNorm Set.univ p q θ r.toReal (E f) ≤ C * (B * sobolevNorm Ω r f g) :=
      (hr f θ _ hr0).trans (by gcongr; exact hB' f g h)
    have hfin : sobolevNorm Ω r f g < ⊤ :=
      ENNReal.add_lt_top.2 ⟨h.1.2, ENNReal.sum_lt_top.2 fun i _ => (h.2.1 i).2⟩
    obtain ⟨k, h2, h3⟩ := (hA (E f)).2 (h1.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)))
    refine ⟨k, h2, h3.trans ?_⟩
    calc _ ≤ (A : ENNReal) * (C * (B * sobolevNorm Ω r f g)) := by gcongr
      _ = _ := by push_cast; rw [mul_assoc, mul_assoc]
