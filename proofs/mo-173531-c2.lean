import OMAStatements.S_mo_173531_c2
import Mathlib

namespace W5_173531

open OMA.S_mo_173531_c2

lemma bij {M : Type} [Fintype M] [MetricSpace M] (K : ℝ) (hK : 1 ≤ K) (φ : M → M)
    (h : ∀ x y, K⁻¹ * dist x y ≤ dist (φ x) (φ y)) : Function.Bijective φ := by
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  have h1 := h x y
  rw [hxy, dist_self] at h1
  have hKpos : 0 < K⁻¹ := inv_pos.mpr (by linarith)
  have h2 : dist x y ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hKpos hc
    linarith
  exact dist_le_zero.mp h2

lemma to_perm {M : Type} [Fintype M] [MetricSpace M] (K ε : ℝ) (hK : 1 ≤ K) (φ : M → M)
    (hφ : Sol K ε φ) : ∃ σ : Equiv.Perm M, σ ≠ 1 ∧ Sol K ε σ ∧ ∀ x, σ x = φ x := by
  have hb := bij K hK φ (fun x y => (hφ.2.1 x y).1)
  refine ⟨Equiv.ofBijective φ hb, ?_, ?_, fun x => rfl⟩
  · intro h1
    obtain ⟨x, hx⟩ := hφ.1
    apply hx
    have := congrArg (fun s : Equiv.Perm M => s x) h1
    simpa using this
  · simpa [Sol, BiLip] using hφ

end W5_173531

open W5_173531 OMA.S_mo_173531_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_173531_c2.main := by
  intro M _ _ K ε hK
  refine ⟨fun φ h => bij K hK φ h, ⟨fun ⟨φ, hφ⟩ => ?_, fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩⟩, ?_⟩
  · obtain ⟨σ, h1, h2, -⟩ := to_perm K ε hK φ hφ
    exact ⟨σ, h1, h2⟩
  · intro hε hmin
    constructor
    · rintro ⟨φ, hφ⟩
      obtain ⟨σ, h1, h2, -⟩ := to_perm K ε hK φ hφ
      refine ⟨σ, h1, ?_, h2.2.1⟩
      ext x
      by_contra hne
      have := hmin _ _ hne
      have := h2.2.2 x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id] at *
      linarith
    · rintro ⟨σ, h1, h2, h3⟩
      refine ⟨σ, ?_, h3, fun x => ?_⟩
      · by_contra hc
        push Not at hc
        exact h1 (Equiv.ext hc)
      · have : σ (σ x) = x := by
          have := congrArg (fun s : Equiv.Perm M => s x) h2
          simpa using this
        rw [this, dist_self]
        exact hε
