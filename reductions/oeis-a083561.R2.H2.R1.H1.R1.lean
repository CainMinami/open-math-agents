import OMAReductions.R_oeis_a083561_R2_H2_R1
import Mathlib

/-!
Write b = 6k+4 and v = a(b-1). A tested descent forces an odd prime
common to b/2 and the absolute difference between b(b+1) and 3(v+1).
Prime divisors with bounded cofactor affect only a zero-density set.
The remaining estimate involves only a(b-1), without testing descents.
-/

namespace OMA.R_oeis_a083561_R2_H2_R1_H1_R1

open OMA.S_oeis_a083561 Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, a (6*k+3) % 6 = 2 → a (6*k+4) < a (6*k+3) →
    ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ d ∣ (6*k+4)*(6*k+5) - 3*(a (6*k+3)+1) + (3*(a (6*k+3)+1) - (6*k+4)*(6*k+5))

def H2 : Prop :=
  ∀ B : ℕ, ∀ r : ℝ, 0 < r →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ((∑ k ∈ range m, if ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ 3*k+2 ≤ B*d then 1 else 0 : ℕ) : ℝ) ≤ r * m + C

def H3 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    ((∑ k ∈ range m, if a (6*k+3) % 6 = 2 ∧
      ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ d ∣ (6*k+4)*(6*k+5) - 3*(a (6*k+3)+1) + (3*(a (6*k+3)+1) - (6*k+4)*(6*k+5)) ∧ B*d < 3*k+2
      then 1 else 0 : ℕ) : ℝ) ≤ r * m + C

theorem combine (P L S : ℕ → Prop) [DecidablePred P] [DecidablePred L] [DecidablePred S]
    (h : ∀ k, P k → L k ∨ S k) (m : ℕ) :
    ((∑ k ∈ range m, if P k then 1 else 0 : ℕ):ℝ) ≤
      ((∑ k ∈ range m, if L k then 1 else 0 : ℕ):ℝ) +
      ((∑ k ∈ range m, if S k then 1 else 0 : ℕ):ℝ) := by
  rw [← Nat.cast_add, Nat.cast_le, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  by_cases hp : P k
  · rcases h k hp with hl | hs
    · simp [hp,hl]
    · simp [hp,hs]
  · simp [hp]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a083561_R2_H2_R1.H1 := by
  intro h1 h2 h3 r hr
  have hp : 0 < r/2 := by positivity
  obtain ⟨B,C,hc,hs⟩ := h3 _ hp
  obtain ⟨A,ha,hl⟩ := h2 B _ hp
  refine ⟨A+C, by positivity, fun m => ?_⟩
  refine (combine (fun k => a (6*k+3) % 6 = 2 ∧ a (6*k+4) < a (6*k+3))
    (fun k => ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ 3*k+2 ≤ B*d)
    (fun k => a (6*k+3) % 6 = 2 ∧
      ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ d ∣ (6*k+4)*(6*k+5) - 3*(a (6*k+3)+1) + (3*(a (6*k+3)+1) - (6*k+4)*(6*k+5)) ∧ B*d < 3*k+2) ?_ m).trans ?_
  · intro k hk
    obtain ⟨d,hd,hm,hdv⟩ := h1 k hk.1 hk.2
    rcases le_or_gt (3*k+2) (B*d) with he | he
    · exact Or.inl ⟨d,hd,hm,he⟩
    · exact Or.inr ⟨hk.1,d,hd,hm,hdv,he⟩
  · refine (add_le_add (hl m) (hs m)).trans ?_
    exact le_of_eq (by ring)

end OMA.R_oeis_a083561_R2_H2_R1_H1_R1
