import OMAReductions.R_oeis_a367750_R1_H2_R2_H2_R1

/-!
A large ratio immediately after a prime records many earlier choices.
If prime q is followed by a term greater than p*q, then p*q was used
before q. For p prime, the only way that can first happen is selection
of the least unused multiple of p. It suffices to show arbitrarily large
ratios along the prime terms. This condition concerns consecutive values
alone and does not mention the selection rule.
-/

namespace OMA.R_oeis_a367750_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a367750
open OMA.R_oeis_a367750_R1_H2_R2

/-- Recover a prior selection for each prime below the observed ratio. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → (a (k+3)).Prime → p * a (k+3) < a (k+4) →
    ∃ n < k, next (terms n) = lnm (terms n) p ∧ next (terms n) = p * a (k+3)

/-- Both the prime term and the following ratio can be arbitrarily large. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ k : ℕ, (a (k+3)).Prime ∧ M < a (k+3) ∧ M * a (k+3) < a (k+4)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 p hp _ _ b
  obtain ⟨k,hq,hbig,hjump⟩ := h2 (p + (terms b).sum)
  have hlt : p * a (k+3) < a (k+4) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hjump
  obtain ⟨n,_,he,hm⟩ := h1 p k hp hq hlt
  refine ⟨n, ?_, he⟩
  by_contra! hn
  have hold : next (terms n) ∈ terms b := by
    apply mem_prior_terms (u := n+1) hn
    rw [terms]
    exact List.mem_cons_self
  have hs := member_le_sum _ hold
  rw [hm] at hs
  have hh : a (k+3) ≤ p * a (k+3) := Nat.le_mul_of_pos_left _ hp.pos
  omega

end OMA.R_oeis_a367750_R1_H2_R2_H2_R1_H2_R1