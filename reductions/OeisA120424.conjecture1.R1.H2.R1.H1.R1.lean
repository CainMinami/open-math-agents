import OMAReductions.R_OeisA120424_conjecture1_R1_H2_R1

/-!
Keep only the even transformed values E and their odd successors O.
The weighted sum of the pair is preserved during a run of averages,
while each difference is multiplied by minus one half. This gives a
closed recurrence on event pairs, with no subsequence enumeration.
-/

namespace OMA.R_OeisA120424_conjecture1_R1_H2_R1_H1_R1

open OeisA120424 Finset Filter

def H1 : Prop :=
  let pos := Nat.nth (fun n => f (a n)%2=0)
  let E := fun j => f (a (pos j))
  let O := fun j => f (a (pos j + 1))
  E 0 = 2 ∧ O 0 = 5 ∧ ∀ j : ℕ, E (j+1) + O (j+1) = 2*E j + 3*O j ∧
    2*(E (j+1):ℤ) - O (j+1) =
      (-1:ℤ)^(padicValNat 2 (E j)) * Nat.divMaxPow (E j) 2

def H2 : Prop :=
  ∀ E : ℕ → ℕ, (∀ j, 0 < E j) → ∀ m t : ℕ,
    ((range m).filter (fun j => 2^(t+1) ∣ E j)).card * ((t+1)*(t+2)) ≤
      2 * ∑ j ∈ range m, padicValNat 2 (E j)^2

def H3 : Prop :=
  ∀ E O : ℕ → ℕ, E 0 = 2 → O 0 = 5 →
    (∀ j : ℕ, E (j+1) + O (j+1) = 2*E j + 3*O j ∧
      2*(E (j+1):ℤ) - O (j+1) =
        (-1:ℤ)^(padicValNat 2 (E j)) * Nat.divMaxPow (E j) 2) →
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
      (∑ j ∈ range m, padicValNat 2 (E j)^2) ≤ K*m

theorem main : H1 → H2 → H3 → OMA.R_OeisA120424_conjecture1_R1_H2_R1.H1 := by
  intro law markov moment
  unfold OMA.R_OeisA120424_conjecture1_R1_H2_R1.H1
  intro pos
  let E := fun j => f (a (pos j))
  let O := fun j => f (a (pos j+1))
  obtain ⟨K,hK,bound⟩ := moment E O law.1 law.2.1 law.2.2
  have hp : ∀ j, 0 < E j := fun j => OMA.R_OeisA120424_conjecture1_R1_H2_R1.transformed_pos (pos j)
  refine ⟨2*(K:ℝ),by positivity,?_⟩
  filter_upwards [bound] with m hm
  intro t
  let D := ((t:ℝ)+1)*(t+2)
  have hD : 0 < D := by unfold D; positivity
  let S := (range m).filter (fun j => 2^(t+1) ∣ E j)
  have h : (S.card:ℝ) * D ≤ 2*((K:ℝ)*m) := by
    unfold D S
    exact_mod_cast (markov E hp m t).trans (Nat.mul_le_mul_left 2 hm)
  change (S.card:ℝ) ≤ 2*(K:ℝ)*((m:ℝ)/D+1)
  have h' : (S.card:ℝ) ≤ 2*((K:ℝ)*m)/D := (le_div_iff₀ hD).mpr h
  apply h'.trans
  rw [← mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

end OMA.R_OeisA120424_conjecture1_R1_H2_R1_H1_R1
