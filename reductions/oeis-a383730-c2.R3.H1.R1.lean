import OMAReductions.R_oeis_a383730_c2_R3
import Mathlib

/-!
For H1 of #423807 by @al5ar8, detect near-origin steps by two
statistics of the positions alone. The exact overlap consists of
crossings starting at less than a third of the next step length.

Source https://oeis.org/A383730, corrected statement by @PieLord757.
The increment formula is the parent's step lemma.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a383730_c2_R3_H1_R1

open OMA.S_oeis_a383730_c2 Finset

private lemma events (n : ℕ) :
    let cross := (a n < 0 ∧ 0 < a (n+1)) ∨ (a (n+1) < 0 ∧ 0 < a n)
    let grow := 2 * |a n| < |a (n+1)|
    (|a n| < (t (n+1) : ℤ) ↔ cross ∨ grow) ∧
    (cross ∧ grow ↔ cross ∧ 3 * |a n| < (t (n+1) : ℤ)) := by
  have eq := OMA.R_oeis_a383730_c2_R3.step n
  dsimp only
  simp only [abs_eq_max_neg]
  rcases neg_one_pow_eq_or ℤ n with h | h <;>
    simp only [h, mul_one, mul_neg_one] at eq <;> split at eq <;> omega

/-- Count strict sign crossings and more-than-doublings with multiplicity. -/
def H1 : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ N : ℕ, ∃ D : ℕ, N ≤ D ∧
    let I := range (D*(D+1)/2)
    (p+1)*D < p * (#(I.filter fun n => (a n < 0 ∧ 0 < a (n+1)) ∨ (a (n+1) < 0 ∧ 0 < a n)) +
      #(I.filter fun n => 2 * |a n| < |a (n+1)|))

/-- Crossings starting inside the smaller band contribute sublinearly. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ N : ℕ, ∀ D : ℕ, N ≤ D →
    q * #((range (D*(D+1)/2)).filter fun n =>
      ((a n < 0 ∧ 0 < a (n+1)) ∨ (a (n+1) < 0 ∧ 0 < a n)) ∧
      3 * |a n| < (t (n+1) : ℤ)) ≤ D

theorem main : H1 → H2 → OMA.R_oeis_a383730_c2_R3.H1 := by
  rintro ⟨p,hp,h⟩ hsmall
  obtain ⟨M, hM⟩ := hsmall (2*p)
  refine ⟨2*p, by omega, ?_⟩
  intro N
  obtain ⟨D,hD,hcount⟩ := h (max M N)
  refine ⟨D, by omega, ?_⟩
  let I := range (D*(D+1)/2)
  let C := I.filter fun n => (a n < 0 ∧ 0 < a (n+1)) ∨ (a (n+1) < 0 ∧ 0 < a n)
  let G := I.filter fun n => 2 * |a n| < |a (n+1)|
  let B := I.filter fun n => |a n| < (t (n+1) : ℤ)
  let S := I.filter fun n => ((a n < 0 ∧ 0 < a (n+1)) ∨ (a (n+1) < 0 ∧ 0 < a n)) ∧
    3 * |a n| < (t (n+1) : ℤ)
  have hu : C ∪ G = B := by
    ext n
    simp only [C, G, B, mem_union, mem_filter]
    rw [(events n).1]
    tauto
  have hi : C ∩ G = S := by
    ext n
    simp only [C, G, S, mem_inter, mem_filter]
    rw [← (events n).2]
    tauto
  have total := card_union_add_card_inter C G
  rw [hu, hi] at total
  have loss : 2*p * S.card ≤ D := hM D (by omega)
  change (p+1)*D < p * (C.card + G.card) at hcount
  rw [← total] at hcount
  change (2*p+1)*D < 2*p * B.card
  nlinarith only [loss, hcount]

end OMA.R_oeis_a383730_c2_R3_H1_R1
