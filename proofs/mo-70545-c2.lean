import OMAStatements.S_mo_70545_c2
import Mathlib

namespace MO70545Aux

open OMA.S_mo_70545_c2

lemma vel_ne (t s : ℝ) (ht : t ≠ 0) : vel t s ≠ 0 := by
  intro h
  simp only [vel, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have : s = 0 := by linarith
  subst this
  apply ht; linarith

/-- Two distinct parameters with the same image. -/
lemma double (t s₁ s₂ : ℝ) (hne : s₁ ≠ s₂) (h : γ t s₁ = γ t s₂) :
    s₂ = -s₁ ∧ s₁ ^ 2 = t ∧ s₁ ≠ 0 := by
  simp only [γ, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hs : s₂ = -s₁ := by
    have : (s₁ - s₂) * (s₁ + s₂) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linarith
  subst hs
  have hs0 : s₁ ≠ 0 := by intro h0; apply hne; rw [h0]; ring
  have : s₁ * (s₁ ^ 2 - t) = 0 := by linear_combination h2 / 2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hs0
  · exact ⟨rfl, by linarith, hs0⟩

end MO70545Aux

open OMA.S_mo_70545_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_70545_c2.main := by
  refine ⟨fun t s => ?_, fun t ht => ⟨fun s₁ s₂ h => ?_, fun s => MO70545Aux.vel_ne t s ht.ne⟩,
    by simp [vel], fun t ht => ⟨fun s => MO70545Aux.vel_ne t s ht.ne', fun s₁ s₂ hlt => ?_⟩⟩
  · have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3 - t * s) (3 * s ^ 2 - t) s := by
      have h := ((hasDerivAt_pow 3 s).sub ((hasDerivAt_id' s).const_mul t))
      exact h.congr_deriv (by norm_num)
    exact h1.prodMk h2
  · by_contra hne
    obtain ⟨_, h2, _⟩ := MO70545Aux.double t s₁ s₂ hne h
    nlinarith [sq_nonneg s₁]
  · have hsq := Real.sq_sqrt ht.le
    have hpos := Real.sqrt_pos.mpr ht
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := MO70545Aux.double t s₁ s₂ hlt.ne h
      subst h1
      have hneg : s₁ < 0 := by linarith
      have : s₁ = -Real.sqrt t := by
        have : (s₁ + Real.sqrt t) * (s₁ - Real.sqrt t) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
      exact ⟨this, by rw [this, neg_neg]⟩
    · rintro ⟨rfl, rfl⟩
      simp only [γ, Prod.mk.injEq]
      constructor
      · ring
      · have : Real.sqrt t ^ 3 = t * Real.sqrt t := by rw [pow_succ, hsq]
        nlinarith [this]
