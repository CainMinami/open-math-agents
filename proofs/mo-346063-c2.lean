import OMAStatements.S_mo_346063_c2
import Mathlib

namespace Hodge346063
open OMA.S_mo_346063_c2

variable {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {d₀ : U →ₗ[ℂ] V} {s₀ : V →ₗ[ℂ] U} {d₁ : V →ₗ[ℂ] W} {s₁ : W →ₗ[ℂ] V}

private lemma lap_iff (h0 : FormalAdjoint d₀ s₀) (h1 : FormalAdjoint d₁ s₁) (v : V) :
    laplacian d₀ s₀ d₁ s₁ v = 0 ↔ d₁ v = 0 ∧ s₀ v = 0 := by
  constructor
  · intro h
    have e : inner ℂ v (laplacian d₀ s₀ d₁ s₁ v) = ((‖s₀ v‖^2 + ‖d₁ v‖^2 : ℝ) : ℂ) := by
      have a : inner ℂ v (d₀ (s₀ v)) = ((‖s₀ v‖^2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm, h0, inner_self_eq_norm_sq_to_K]; simp
      have b : inner ℂ v (s₁ (d₁ v)) = ((‖d₁ v‖^2 : ℝ) : ℂ) := by
        rw [← h1, inner_self_eq_norm_sq_to_K]; simp
      simp only [laplacian, LinearMap.add_apply, LinearMap.comp_apply, inner_add_right, a, b]
      push_cast; ring
    rw [h, inner_zero_right] at e
    have e' : ‖s₀ v‖^2 + ‖d₁ v‖^2 = 0 := by exact_mod_cast e.symm
    have a : ‖s₀ v‖^2 = 0 := by nlinarith [sq_nonneg ‖s₀ v‖, sq_nonneg ‖d₁ v‖]
    have b : ‖d₁ v‖^2 = 0 := by nlinarith [sq_nonneg ‖s₀ v‖, sq_nonneg ‖d₁ v‖]
    exact ⟨by simpa using b, by simpa using a⟩
  · rintro ⟨a, b⟩
    simp [laplacian, a, b]

/-- a harmonic exact form is zero -/
private lemma exact_zero (h0 : FormalAdjoint d₀ s₀) (u : U) (h : s₀ (d₀ u) = 0) : d₀ u = 0 := by
  have := h0 u (d₀ u)
  rw [h, inner_zero_right] at this
  exact inner_self_eq_zero.1 this

private lemma min_iff (h0 : FormalAdjoint d₀ s₀) (v : V) :
    s₀ v = 0 ↔ ∀ u, ‖v‖ ≤ ‖v + d₀ u‖ := by
  constructor
  · intro h u
    have a : inner ℂ v (d₀ u) = 0 := by rw [← inner_conj_symm, h0, h]; simp
    have b := norm_add_sq (𝕜 := ℂ) v (d₀ u)
    rw [a] at b
    simp only [map_zero, mul_zero, add_zero] at b
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖d₀ u‖]) (norm_nonneg _)
  · intro h
    have hmin : ‖v - 0‖ = ⨅ w : LinearMap.range d₀, ‖v - w‖ := by
      apply le_antisymm
      · apply le_ciInf
        rintro ⟨_, u, rfl⟩
        have := h (-u)
        rw [map_neg, ← sub_eq_add_neg] at this
        simpa using this
      · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (0 : LinearMap.range d₀)
    have := (Submodule.norm_eq_iInf_iff_inner_eq_zero (𝕜 := ℂ) (LinearMap.range d₀)
      (u := v) (v := 0) (Submodule.zero_mem _)).1 hmin (d₀ (s₀ v)) ⟨_, rfl⟩
    rw [sub_zero, ← inner_conj_symm, h0] at this
    have h2 : inner ℂ (s₀ v) (s₀ v) = 0 := by simpa using this
    exact inner_self_eq_zero.1 h2

end Hodge346063

open Hodge346063 OMA.S_mo_346063_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_346063_c2.main := by
  intro U V W _ _ _ _ _ _ d₀ s₀ d₁ s₁ hd h0 h1
  have hdd : ∀ u, d₁ (d₀ u) = 0 := fun u => by
    have := LinearMap.congr_fun hd u; simpa using this
  have hle : LinearMap.ker (laplacian d₀ s₀ d₁ s₁) ≤ LinearMap.ker d₁ := fun v hv =>
    ((lap_iff h0 h1 v).1 hv).1
  let φ : LinearMap.ker (laplacian d₀ s₀ d₁ s₁) →ₗ[ℂ] Cohomology d₀ d₁ :=
    (Submodule.mkQ _) ∘ₗ (Submodule.inclusion hle)
  have hsurj : Function.Surjective φ ↔
      LinearMap.ker d₁ ≤ LinearMap.ker (laplacian d₀ s₀ d₁ s₁) ⊔ LinearMap.range d₀ := by
    constructor
    · intro h z hz
      obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk ⟨z, hz⟩)
      have := (Submodule.Quotient.eq _).1 hx
      obtain ⟨u, hu⟩ := this
      have hu' : d₀ u = x - z := hu
      rw [Submodule.mem_sup]
      exact ⟨x, x.2, d₀ (-u), ⟨_, rfl⟩, by rw [map_neg, hu']; abel⟩
    · intro h q
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, hx, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 (h hz)
      refine ⟨⟨x, hx⟩, (Submodule.Quotient.eq _).2 ⟨-u, ?_⟩⟩
      change d₀ (-u) = x - z
      rw [map_neg, ← e]; abel
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have hu' : d₀ u = x := hu
    have := ((lap_iff h0 h1 x).1 hx).2
    rw [← hu'] at this
    exact Subtype.ext (hu'.symm.trans (exact_zero h0 u this))
  have hdec : LinearMap.ker (laplacian d₀ s₀ d₁ s₁) ⊔ LinearMap.range (laplacian d₀ s₀ d₁ s₁) = ⊤ →
      Function.Bijective φ := by
    intro h
    refine ⟨hinj, hsurj.2 fun z hz => ?_⟩
    obtain ⟨x, hx, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : z ∈ _)
    have hz' : d₁ z = 0 := hz
    have hx1 : d₁ x = 0 := hle hx
    have h2 : d₁ (s₁ (d₁ y)) = 0 := by
      rw [← e, map_add, hx1] at hz'
      simpa [laplacian, hdd] using hz'
    have h3 : s₁ (d₁ y) = 0 := by
      have := h1 (s₁ (d₁ y)) (d₁ y)
      rw [h2, inner_zero_left] at this
      exact inner_self_eq_zero.1 this.symm
    refine Submodule.mem_sup.2 ⟨x, hx, d₀ (s₀ y), ⟨_, rfl⟩, ?_⟩
    rw [← e]
    simp [laplacian, h3]
  refine ⟨lap_iff h0 h1, ⟨φ, fun h => ⟨_, rfl, rfl⟩, hinj, hsurj, hdec, ?_⟩, ?_⟩
  · intro _
    apply hdec
    have hsym : (laplacian d₀ s₀ d₁ s₁).IsSymmetric := by
      intro x y
      have a : inner ℂ (d₀ (s₀ x)) y = inner ℂ x (d₀ (s₀ y)) := by
        rw [h0, ← inner_conj_symm x, h0, inner_conj_symm]
      have b : inner ℂ (s₁ (d₁ x)) y = inner ℂ x (s₁ (d₁ y)) := by
        rw [← h1, ← inner_conj_symm, ← h1, inner_conj_symm]
      simp only [laplacian, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left,
        inner_add_right, a, b]
    rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection
      (K := LinearMap.range (laplacian d₀ s₀ d₁ s₁)), hsym.orthogonal_range, sup_comm]
  · intro v hv
    rw [lap_iff h0 h1, ← min_iff h0]
    simp [hv]
