import OMAReductions.R_oeis_a307087_R1_H2_R1

/-!
# Returns of the second coordinate and fixed differences

When the second coordinate a is fixed and the other coordinate
is sufficiently large, two steps produce a pair separated by
exactly a²-1. Thus one can study returns of just one coordinate
and control excursions along individual translated diagonals.
The zero coordinate instead forces a fixed point.
-/
namespace OMA.R_oeis_a307087_R1_H2_R1_H2_R1
open OMA.S_oeis_a307087 Filter Finset

def H1 : Prop := ∀ a b : ℕ, 0 < a → 2*a^2 ≤ b →
  let w := step^[2] (b,a)
  w.1 + a^2 = b+1 ∧ w.2 + a^2 = w.1+1

def H2 : Prop := ∀ (f : ℕ → ℕ) (B : ℕ), (∃ᶠ i : ℕ in atTop, f i ≤ B) →
  ∃ a ≤ B, ∃ᶠ i : ℕ in atTop, f i = a

def H3 : Prop := ∀ k : ℕ, k % 2 = 1 →
  k % 4563 ≠ 1306 → k % 59163 ≠ 7141 → k % 59163 ≠ 27343 →
  let u := fun j : ℕ => step^[j] (3*k+3,6*k+6)
  ∃ B : ℕ, ∃ᶠ j : ℕ in atTop, (u j).2 ≤ B

def H4 : Prop := ∀ k : ℕ, k % 2 = 1 →
  k % 4563 ≠ 1306 → k % 59163 ≠ 7141 → k % 59163 ≠ 27343 →
  let u := fun j : ℕ => step^[j] (3*k+3,6*k+6)
  ∀ a : ℕ, 0 < a → ∃ M : ℕ, ∀ j : ℕ,
    (u j).2 + a^2 = (u j).1 + 1 → (u j).1 ≤ M

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a307087_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ k hk c1 c3 c5
  let u := fun j : ℕ => step^[j] (3*k+3,6*k+6)
  obtain ⟨B,hB⟩ := h₃ k hk c1 c3 c5
  obtain ⟨a,_,ha⟩ := h₂ (fun j => (u j).2) B hB
  rw [Filter.frequently_atTop] at ha
  by_cases h0 : a = 0
  · refine ⟨0,?_⟩
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j,hj,he⟩ := ha N
    change (u j).2 = a at he
    refine ⟨j+1,by omega,?_⟩
    change (u (j+1)).1 + (u (j+1)).2 ≤ 0
    rw [show u (j+1) = step (u j) from Function.iterate_succ_apply' _ _ _]
    simp [step,he,h0]
  obtain ⟨M,hM⟩ := h₄ k hk c1 c3 c5 a (Nat.pos_of_ne_zero h0)
  refine ⟨max (2*a^2+a) (2*M+1),?_⟩
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨j,hj,he⟩ := ha N
  change (u j).2 = a at he
  rcases lt_or_ge (u j).1 (2*a^2) with h | h
  · refine ⟨j,hj,?_⟩
    change (u j).1 + (u j).2 ≤ _
    omega
  · have hw : u (2+j) = step^[2] ((u j).1,a) := by
      rw [← he,Prod.mk.eta]
      exact Function.iterate_add_apply _ _ _ _
    have hdiff : (u (2+j)).2 + a^2 = (u (2+j)).1 + 1 := by
      rw [hw]
      exact (h₁ a _ (by omega) h).2
    have hb : (u (2+j)).1 ≤ M := hM _ hdiff
    refine ⟨2+j,by omega,?_⟩
    change (u (2+j)).1 + (u (2+j)).2 ≤ _
    omega

end OMA.R_oeis_a307087_R1_H2_R1_H2_R1
