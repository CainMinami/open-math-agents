import OMAReductions.R_oeis_a108315_R1

/-!
# Switching to divisors indexed by the gap from the linear form

For a composite value x²+4, subtract its least prime divisor l
from x. The resulting even gap d satisfies l dividing d²+4.
Thus the positive terms of the signed sum can be covered by taking
prime divisors of a second sequence indexed by even gaps and
sifting in the residue class 37 modulo 60.
-/

namespace OMA.R_oeis_a108315_R1_H1_R1
open Finset OMA.S_oeis_a108315

def H1 : Prop := ∀ x : ℕ, 5 ≤ x → Odd x → ¬ (x^2+4).Prime →
  ∃ d : ℕ, d < x ∧ Even d ∧ x ≤ d^2+d+4 ∧
    ∃ l ∈ (d^2+4).divisors, Nat.Prime l ∧ x = l+d

def H2 : Prop := ∀ (S B : Finset ℕ) (f : ℕ → ℕ),
  (∀ t ∈ S, 1 < f t ∧ f t < (f t).minFac^3) →
  (∀ t ∈ S, ¬ (f t).Prime → t ∈ B) →
  (∑ t ∈ S, (-1 : ℤ)^omega (f t)) ≤ 2*((S ∩ B).card : ℤ) - S.card

def H3 : Prop := ∀ K : ℕ, ∃ X ≥ K,
  let S := (Ico X (2 * X)).filter fun t : ℕ =>
    (60*t+37).Prime ∧ (8*t+5).Prime ∧
    (60*t+37)^2 + 4 < ((60*t+37)^2 + 4).minFac ^ 3 ∧
    (8*t+5)^3 + 152 < ((8*t+5)^3 + 152).minFac ^ 3
  let D := (range (120*X+37)).filter (fun d => Even d ∧ 60*X+37 ≤ d^2+d+4)
  let B := D.biUnion (fun d =>
    ((d^2+4).divisors.filter (fun l => Nat.Prime l ∧ (l+d)%60 = 37)).image
      (fun l => (l+d-37)/60))
  2 * (S ∩ B).card < S.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a108315_R1.H1 := by
  intro h₁ h₂ h₃ K
  obtain ⟨X,hX,hcount⟩ := h₃ K
  refine ⟨X,hX,?_⟩
  let S := (Ico X (2 * X)).filter fun t : ℕ =>
    (60*t+37).Prime ∧ (8*t+5).Prime ∧
    (60*t+37)^2 + 4 < ((60*t+37)^2 + 4).minFac ^ 3 ∧
    (8*t+5)^3 + 152 < ((8*t+5)^3 + 152).minFac ^ 3
  let D := (range (120*X+37)).filter (fun d => Even d ∧ 60*X+37 ≤ d^2+d+4)
  let B := D.biUnion (fun d =>
    ((d^2+4).divisors.filter (fun l => Nat.Prime l ∧ (l+d)%60 = 37)).image
      (fun l => (l+d-37)/60))
  change 2 * (S ∩ B).card < S.card at hcount
  let f := fun t : ℕ => (60*t+37)^2 + 4
  have hrough (t : ℕ) (ht : t ∈ S) : 1 < f t ∧ f t < (f t).minFac^3 :=
    ⟨by unfold f; omega,(mem_filter.mp ht).2.2.2.1⟩
  have hcover (t : ℕ) (ht : t ∈ S) (hc : ¬ (f t).Prime) : t ∈ B := by
    have ht' := mem_Ico.mp (mem_filter.mp ht).1
    have ho : Odd (60*t+37) := by rw [Nat.odd_iff]; omega
    obtain ⟨d,hd,he,hle,l,hl,hp,eq⟩ := h₁ _ (by omega) ho hc
    have hm : d ∈ D := mem_filter.mpr ⟨mem_range.mpr (by omega),he,by omega⟩
    exact mem_biUnion.mpr ⟨d,hm,mem_image.mpr ⟨l,mem_filter.mpr
      ⟨hl,hp,by omega⟩,by omega⟩⟩
  exact lt_of_le_of_lt (h₂ S B f hrough hcover) (by omega)

end OMA.R_oeis_a108315_R1_H1_R1
