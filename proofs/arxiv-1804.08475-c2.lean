import OMAStatements.S_arxiv_1804_08475_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475_c2.main := by
  intro Γ G _ _ σ H
  constructor
  · rintro ⟨μ, -, -, hc, hb⟩ s h hh
    have h1 : (h • (QuotientGroup.mk 1 : G ⧸ H)) = QuotientGroup.mk 1 := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
      simpa using hh
    have h2 := hc s h (QuotientGroup.mk 1)
    rw [h1, hb s, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq] at h2
    simpa using h2
  · intro hs
    have resp : ∀ s (a b : G), a⁻¹ * b ∈ H → (σ s a)⁻¹ * σ s b ∈ H := by
      intro s a b hab
      have := hs s _ hab
      simpa [map_mul, map_inv] using this
    let μ : Γ → G ⧸ H → G ⧸ H := fun s =>
      Quotient.map' (σ s) (fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        exact resp s a b hab)
    have hμ : ∀ s (a : G), μ s (QuotientGroup.mk a) = QuotientGroup.mk (σ s a) := fun s a => rfl
    refine ⟨μ, ?_, ?_, ?_, ?_⟩
    · intro x
      induction x using QuotientGroup.induction_on with
      | H a => rw [hμ]; simp
    · intro s t x
      induction x using QuotientGroup.induction_on with
      | H a => rw [hμ, hμ, hμ, map_mul, MulAut.mul_apply]
    · intro s g x
      induction x using QuotientGroup.induction_on with
      | H a => rw [MulAction.Quotient.smul_mk, hμ, hμ, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, map_mul]
    · intro s
      rw [hμ, map_one]
