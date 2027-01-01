import OMAReductions.R_oeis_a347344_c2_R1
import Mathlib

/-!
For the four shifts in A347344, first stop at Z^(9/10). For each row
let b count the shifts that fail the last stage. A row failing two
shifts contributes twice to the first moment. The ordered pairs of
distinct failures recover part of that loss, using only b ≤ 4.

Source https://oeis.org/A347344, corrected statement by @jarrettbranch,
parent #423438 by @Rahpaka. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a347344_c2_R1_H1_R1
open Finset

/-- Count at the earlier cutoff. -/
def H1 : Prop := ∃ M : ℕ, ∀ m ≥ M,
  let X := 10^(2*m)
  let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
  let S := (range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac
  let Z := 10^m / (m+1)^8
  let I := S.filter fun i => ∀ c ∈ C, Z^9 ≤ (i+c).minFac^10
  5*S.card ≤ 3*m^4*I.card

/-- Upper bound on the number of failed shifts. -/
def H2 : Prop := ∃ M : ℕ, ∀ m ≥ M,
  let X := 10^(2*m)
  let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
  let S := (range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac
  let Z := 10^m / (m+1)^8
  let I := S.filter fun i => ∀ c ∈ C, Z^9 ≤ (i+c).minFac^10
  let b := fun i : ℕ => (C.filter fun c => (i+c).minFac < Z).card
  50*(∑ i ∈ I, b i) ≤ 21*I.card

/-- Lower bound on ordered pairs of distinct failures in the same row. -/
def H3 : Prop := ∃ M : ℕ, ∀ m ≥ M,
  let X := 10^(2*m)
  let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
  let S := (range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac
  let Z := 10^m / (m+1)^8
  let I := S.filter fun i => ∀ c ∈ C, Z^9 ≤ (i+c).minFac^10
  let b := fun i : ℕ => (C.filter fun c => (i+c).minFac < Z).card
  I.card ≤ 10*(∑ i ∈ I, b i * (b i - 1))

lemma survivors (I : Finset ℕ) (b : ℕ → ℕ) (cap : ∀ i ∈ I, b i ≤ 4)
    (first : 50*(∑ i ∈ I, b i) ≤ 21*I.card)
    (pairs : I.card ≤ 10*(∑ i ∈ I, b i * (b i - 1))) :
    3*I.card ≤ 5*(I.filter fun i => b i = 0).card := by
  have point (i : ℕ) (hi : i ∈ I) :
      4 + b i * (b i - 1) ≤ 4*(if b i = 0 then 1 else 0) + 4*b i := by
    have hi4 := cap i hi
    generalize b i = k at hi4 ⊢
    interval_cases k <;> decide
  have h := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at h
  rw [card_filter]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a347344_c2_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨D, hd⟩
  refine ⟨A+B+D, ?_⟩
  intro m hm
  let X := 10^(2*m)
  let C : Finset ℕ := {6*X, 6*X+2, 66*X, 66*X+2}
  let S := (range (X-2)).filter fun i => ∀ c ∈ C, m < (i+c).minFac
  let Z := 10^m / (m+1)^8
  let I := S.filter fun i => ∀ c ∈ C, Z^9 ≤ (i+c).minFac^10
  let b := fun i : ℕ => (C.filter fun c => (i+c).minFac < Z).card
  let R := S.filter fun i => ∀ c ∈ C, Z ≤ (i+c).minFac
  have size : C.card ≤ 4 := by
    have h₁ := card_insert_le (6*X) ({6*X+2, 66*X, 66*X+2} : Finset ℕ)
    have h₂ := card_insert_le (6*X+2) ({66*X, 66*X+2} : Finset ℕ)
    have h₃ := card_insert_le (66*X) ({66*X+2} : Finset ℕ)
    rw [card_singleton] at h₃
    unfold C
    omega
  have cap (i : ℕ) (_hi : i ∈ I) : b i ≤ 4 :=
    (card_filter_le _ _).trans size
  have many := survivors I b cap (hb m (by omega)) (hd m (by omega))
  have sub : (I.filter fun i => b i = 0) ⊆ R := by
    intro i hi
    obtain ⟨hI, zero⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨(mem_filter.mp hI).1, ?_⟩
    intro c hc
    by_contra! h
    have pos : 0 < b i := card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, h⟩⟩
    exact pos.ne' zero
  have bound : 3*I.card ≤ 5*R.card := many.trans (Nat.mul_le_mul_left 5 (card_le_card sub))
  have early : 5*S.card ≤ 3*m^4*I.card := ha m (by omega)
  change S.card ≤ m^4*R.card
  have h := Nat.mul_le_mul_left (m^4) bound
  linarith

end OMA.R_oeis_a347344_c2_R1_H1_R1
