import OMAReductions.R_oeis_a350086_R1
import Mathlib

/-!
# Eliminating the composite conditions by a progression

Each unwanted coefficient can be assigned its own large prime divisor.
Imposing these congruences preserves local admissibility of the required
linear forms. The prime existence problem then has only positive tests.
-/

namespace OMA.R_oeis_a350086_R1_H1_R1

/-- Force all the unwanted forms to be composite everywhere on a progression
while preserving local admissibility at every prime. -/
def H1 : Prop := ∀ A B : Finset ℕ,
    (∀ d ∈ B, 0 < d) → Disjoint A B →
    (∀ q : ℕ, q.Prime → ∃ r : ℕ, ¬ q ∣ r ∧ ∀ d ∈ A, ¬ q ∣ d*r+1) →
    ∃ u v : ℕ, 0 < v ∧
      (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ u+v*t ∧ ∀ d ∈ A, ¬ q ∣ d*(u+v*t)+1) ∧
      ∀ d ∈ B, ∀ t : ℕ, ¬ (d*(u+v*t)+1).Prime

/-- Simultaneous primality for the admissible positive linear forms alone. -/
def H2 : Prop := ∀ (A : Finset ℕ) (u v : ℕ), 0 < v → (∀ d ∈ A, 0 < d) →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ u+v*t ∧ ∀ d ∈ A, ¬ q ∣ d*(u+v*t)+1) →
    ∀ L : ℕ, ∃ t : ℕ, L < t ∧ (u+v*t).Prime ∧ ∀ d ∈ A, (d*(u+v*t)+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a350086_R1.H1 := by
  intro h1 h2 A B M ha hb hdis hadm
  obtain ⟨u,v,hv,hlocal,havoid⟩ := h1 A B hb hdis hadm
  obtain ⟨t,ht,hp,hgood⟩ := h2 A u v hv ha hlocal M
  have hv' : t ≤ v*t := Nat.le_mul_of_pos_left t hv
  exact ⟨u+v*t, hp, by omega, hgood, fun d hd => havoid d hd t⟩

end OMA.R_oeis_a350086_R1_H1_R1
