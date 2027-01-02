import OMAReductions.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1

import Mathlib

/-! Sieve a cousin prime pair and a twin prime pair together.
For a surviving parameter t the midpoints are 6t+3 and 12t+6. Both
pairs are automatically consecutive. The sieve is over a finite interval
and the remaining question only asks for arbitrarily large successful
cutoffs, with no asymptotic lower bound on the number of survivors. -/

namespace OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1_H2_R1
open OeisA167918

/-- Passage from the four prime values to the minimal index. -/
def H1 : Prop := ∀ t : ℕ, 0 < t →
    (6*t+1).Prime → (6*t+5).Prime → (12*t+5).Prime → (12*t+7).Prime →
    ∃ n : ℕ, 0 < n ∧ P n = 6*t+1 ∧ S (a n) = 2*S n

/-- Exact simultaneous sieve on all four forms at a given cutoff. -/
def H2 : Prop := ∀ b t : ℕ, 1 ≤ b → b ≤ t → 12*t+7 ≤ b^2 →
    ((Nat.factorial b).Coprime ((6*t+1)*(6*t+5)*(12*t+5)*(12*t+7)) ↔
    (6*t+1).Prime ∧ (6*t+5).Prime ∧ (12*t+5).Prime ∧ (12*t+7).Prime)

/-- Existence of survivors in the sieved window. There is no local obstruction
since for every odd prime one may take 2t+1 congruent to zero. -/
def H3 : Prop := ∀ N : ℕ, ∃ b t : ℕ, N < b ∧ b ≤ t ∧ 12*t+7 ≤ b^2 ∧
    (Nat.factorial b).Coprime ((6*t+1)*(6*t+5)*(12*t+5)*(12*t+7))

theorem main : H1 → H2 → H3 → OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 M _
  obtain ⟨b,t,hb,ht,hu,hc⟩ := h3 (P M)
  obtain ⟨p,q,r,s⟩ := (h2 b t (by omega) ht hu).mp hc
  obtain ⟨n,hn,he,hv⟩ := h1 t (by omega) p q r s
  refine ⟨n,?_,hn,hv⟩
  by_contra! h
  have hle : P n ≤ P M :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (Nat.sub_le_sub_right h.le 1)
  omega

end OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1_H2_R1
