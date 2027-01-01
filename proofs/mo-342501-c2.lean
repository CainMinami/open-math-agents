import OMAStatements.S_mo_342501_c2
open OMA.S_mo_342501_c2
open scoped NNReal
namespace SectionGeometry
variable {𝕜 E F : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

private theorem transfer (P : Submodule 𝕜 E → Prop) :
    (∀ f : E →L[𝕜] F, Function.Surjective f → P (LinearMap.ker f.toLinearMap)) ↔
    ∀ K : Submodule 𝕜 E, IsClosed (K : Set E) →
      Nonempty ((E ⧸ K) ≃L[𝕜] F) → P K := by
  constructor
  · rintro h K _ ⟨e⟩
    let f := e.toContinuousLinearMap.comp K.mkQL
    have hf : Function.Surjective f := e.surjective.comp K.mkQ_surjective
    have he : LinearMap.ker f.toLinearMap = K := by
      ext x
      change e (K.mkQ x) = 0 ↔ x ∈ K
      simp
    exact he ▸ h f hf
  · intro h f hf
    let K := LinearMap.ker f.toLinearMap
    have hc : IsClosed (K : Set E) := f.isClosed_ker
    let : IsClosed (K : Set E) := hc
    let e : (E ⧸ K) ≃ₗ[𝕜] F := f.toLinearMap.quotKerEquivOfSurjective hf
    have he : Continuous e := by
      apply K.isQuotientMap_mkQL.continuous_iff.mpr
      exact f.continuous
    exact h K hc ⟨e.toContinuousLinearEquivOfContinuous he⟩

variable (f : E →L[𝕜] F)

private theorem covers_range {g : F → E} (hg : Function.RightInverse g f) :
    Covers (LinearMap.ker f.toLinearMap) (Set.range g) := by
  intro x
  refine ⟨g (f x), ⟨_, rfl⟩, ?_⟩
  change f (x - g (f x)) = 0
  rw [map_sub, hg, sub_self]

private theorem select_points (hf : Function.Surjective f) {A : Set E}
    (h : Covers (LinearMap.ker f.toLinearMap) A) :
    ∃ g : F → E, Function.RightInverse g f ∧ ∀ y, g y ∈ A := by
  have p : ∀ y : F, ∃ a : E, f a = y ∧ a ∈ A := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨a, ha, hx⟩ := h x
    change f (x - a) = 0 at hx
    rw [map_sub, sub_eq_zero] at hx
    exact ⟨a, hx.symm, ha⟩
  choose g hg hm using p
  exact ⟨g, hg, hm⟩

private theorem estimate {g : F → E} (hg : Function.RightInverse g f)
    (x y : F) (k : E) (hk : k ∈ LinearMap.ker f.toLinearMap) :
    dist x y ≤ ‖f‖ * ‖g x - g y - k‖ := by
  have h := f.le_opNorm (g x - g y - k)
  change f k = 0 at hk
  rw [map_sub, map_sub, hg, hg, hk, sub_zero, ← dist_eq_norm] at h
  exact h

private theorem lift_bound (hf : Function.Surjective f) {g : F → E}
    (hg : Function.RightInverse g f) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y, ∃ k ∈ LinearMap.ker f.toLinearMap,
      ‖g x - g y - k‖ ≤ D * dist x y := by
  obtain ⟨D, hd, h⟩ := f.exists_preimage_norm_le hf
  refine ⟨D, hd, fun x y => ?_⟩
  obtain ⟨z, hz, hb⟩ := h (x - y)
  refine ⟨g x - g y - z, ?_, ?_⟩
  · change f (g x - g y - z) = 0
    rw [map_sub, map_sub, hg, hg, hz, sub_self]
  · rwa [sub_sub_cancel, dist_eq_norm]

end SectionGeometry
open SectionGeometry

theorem OMA.solution : type_of% @OMA.S_mo_342501_c2.main := by
  intro 𝕜 E F _ _ _ _ _ _ _
  constructor
  · rw [← transfer (F := F) (SeparatedAtScales (𝕜 := 𝕜) (E := E))]
    constructor
    · intro h f hf
      obtain ⟨g, hg, hu⟩ := h f hf
      refine ⟨Set.range g, covers_range f hg, ?_⟩
      intro ε he
      obtain ⟨δ, hd, H⟩ := Metric.uniformContinuous_iff.mp hu ε he
      refine ⟨δ / (‖f‖ + 1), by positivity, ?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ k hk hsmall
      apply H
      apply (estimate f hg x y k hk).trans_lt
      have t := (lt_div_iff₀ (by positivity : 0 < ‖f‖ + 1)).mp hsmall
      nlinarith [norm_nonneg (g x - g y - k)]
    · intro h f hf
      obtain ⟨A, ha, hs⟩ := h f hf
      obtain ⟨g, hg, hm⟩ := select_points f hf ha
      obtain ⟨D, hd, H⟩ := lift_bound f hf hg
      refine ⟨g, hg, Metric.uniformContinuous_iff.mpr ?_⟩
      intro ε he
      obtain ⟨δ, hp, ht⟩ := hs ε he
      refine ⟨δ / D, by positivity, ?_⟩
      intro x y hxy
      obtain ⟨k, hk, hb⟩ := H x y
      apply ht _ (hm x) _ (hm y) k hk
      exact hb.trans_lt ((lt_div_iff₀' hd).mp hxy)
  · rw [← transfer (F := F) (Angled (𝕜 := 𝕜) (E := E))]
    constructor
    · intro h f hf
      obtain ⟨g, hg, L, hl⟩ := h f hf
      refine ⟨Set.range g, covers_range f hg, (L : ℝ) * ‖f‖ + 1, by positivity, ?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ k hk
      calc
        _ ≤ (L : ℝ) * dist x y := hl.dist_le_mul x y
        _ ≤ (L : ℝ) * (‖f‖ * ‖g x - g y - k‖) :=
          mul_le_mul_of_nonneg_left (estimate f hg x y k hk) L.coe_nonneg
        _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith
    · intro h f hf
      obtain ⟨A, ha, C, hc, hs⟩ := h f hf
      obtain ⟨g, hg, hm⟩ := select_points f hf ha
      obtain ⟨D, hd, H⟩ := lift_bound f hf hg
      refine ⟨g, hg, ⟨C * D, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      obtain ⟨k, hk, hb⟩ := H x y
      change dist (g x) (g y) ≤ C * D * dist x y
      rw [mul_assoc]
      exact (hs _ (hm x) _ (hm y) k hk).trans (mul_le_mul_of_nonneg_left hb hc.le)
