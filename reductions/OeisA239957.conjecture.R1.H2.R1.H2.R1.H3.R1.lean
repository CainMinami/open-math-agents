import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Classify the small prime supports of the sieve

The trigger below five distinct odd primes allows just two supports.
For those, the deviation is a sum of eleven specified terms, with
the prime product evaluated explicitly. Larger supports are separate.
-/
namespace OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H3_R1

open Finset

set_option maxHeartbeats 900000 in
private theorem sum_four : ∀ q : ℕ, q = 11 ∨ q = 13 → ∀ F : ℕ → ℕ → ℚ,
    (∑ t ∈ ({3,5,7,q} : Finset ℕ).powerset with 2 ≤ t.card, F t.card (∏ r ∈ t, r)) =
    ∑ z ∈ ({(2,15),(2,21),(2,35),(2,3*q),(2,5*q),(2,7*q),
      (3,105),(3,15*q),(3,21*q),(3,35*q),(4,105*q)} : Finset (ℕ × ℕ)), F z.1 z.2 := by
  intro q hq F
  let V := (({3,5,7,q} : Finset ℕ).powerset.filter fun t => 2 ≤ t.card)
  let f := fun t : Finset ℕ => (t.card, ∏ r ∈ t, r)
  let W : Finset (ℕ × ℕ) := {(2,15),(2,21),(2,35),(2,3*q),(2,5*q),(2,7*q),
      (3,105),(3,15*q),(3,21*q),(3,35*q),(4,105*q)}
  have hw : V.image f = W ∧ (V.image f).card = V.card := by
    unfold V W f
    rcases hq with rfl | rfl <;> decide +kernel
  change _ = ∑ z ∈ W, F z.1 z.2
  rw [← hw.1, sum_image (card_image_iff.mp hw.2)]

def H1 : Prop :=
  ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ≠ 2) → Q.card ≤ 4 →
    1 ≤ (∑ q ∈ Q, 1/(q:ℚ)) + 3/5 * (∏ q ∈ Q, (1-1/(q:ℚ))) →
    Q = {3,5,7,11} ∨ Q = {3,5,7,13}

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2551 < p →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) →
    ∀ q : ℕ, q = 11 ∨ q = 13 → (p-1).primeFactors.erase 2 = {3,5,7,q} →
    let C (d : ℕ) : ℚ := ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ((k : ZMod p)^2+1)^((p-1)/(2*d)) = -1).card
    (∑ z ∈ ({(2,15),(2,21),(2,35),(2,3*q),(2,5*q),(2,7*q),
      (3,105),(3,15*q),(3,21*q),(3,35*q),(4,105*q)} : Finset (ℕ × ℕ)),
      max 0 ((-1 : ℚ)^z.1 * (C 1 / z.2 - C z.2))) ≤
    3/8 * (C 1 * (16/35 * (1 - 1/(q:ℚ))))

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2551 < p →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) →
    let Q := (p-1).primeFactors.erase 2
    let C (d : ℕ) : ℚ := ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ((k : ZMod p)^2+1)^((p-1)/(2*d)) = -1).card
    5 ≤ Q.card →
    1 ≤ (∑ q ∈ Q, 1/(q : ℚ)) + 3/5 * (∏ q ∈ Q, (1 - 1/(q : ℚ))) →
    (∑ t ∈ Q.powerset with 2 ≤ t.card,
      max 0 ((-1 : ℚ)^t.card * (C 1 / (∏ q ∈ t, q : ℕ) - C (∏ q ∈ t, q)))) ≤
      3/8 * (C 1 * ∏ q ∈ Q, (1 - 1/(q : ℚ)))

theorem main : H1 → H2 → H3 → OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro h₁ h₂ h₃ p hp hb ha hq Q C h
  by_cases hbig : 5 ≤ Q.card
  · exact h₃ p hp hb ha hq hbig h
  have hpr : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := by
    intro q hq'
    obtain ⟨hn,hm⟩ := mem_erase.mp hq'
    exact ⟨(Nat.mem_primeFactors.mp hm).1, hn⟩
  obtain ⟨q,he,heq⟩ : ∃ q : ℕ, (q = 11 ∨ q = 13) ∧ Q = {3,5,7,q} := by
    rcases h₁ Q hpr (by omega) h with hl | hr
    · exact ⟨11,Or.inl rfl,hl⟩
    · exact ⟨13,Or.inr rfl,hr⟩
  have hr : (∏ r ∈ ({3,5,7,q} : Finset ℕ), (1-1/(r:ℚ))) =
      16/35 * (1 - 1/(q:ℚ)) := by
    rcases he with rfl | rfl <;> decide +kernel
  let F := fun j d : ℕ => max 0 ((-1 : ℚ)^j * (C 1 / d - C d))
  rw [heq, hr]
  exact (sum_four q he F).trans_le (h₂ p hp hb ha hq q he heq)

end OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H3_R1
