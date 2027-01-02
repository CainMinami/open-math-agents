import OMAReductions.R_oeis_a367750_R1_H2_R2_H2_R1

/-!
The two ways to produce a term are multiplication of the two previous
terms and selection of a least unused multiple. The multiplication
rule cannot produce a pure prime power above the cube. Thus it suffices
to establish that the set of terms contains the successor of each
positive exponent it realizes for a given prime base.
-/

namespace OMA.R_oeis_a367750_R1_H2_R2_H2_R1_H1_R1

open OMA.S_oeis_a367750
open OMA.R_oeis_a367750_R1_H2_R2

/-- A high prime power identifies exactly which minimum produced it. -/
def H1 : Prop :=
  ∀ k p e : ℕ, p.Prime → 3 < e → next (terms k) = p ^ e →
    next (terms k) = lnm (terms k) p

/-- For these bases, the positive exponents realized in the sequence
are closed under successor. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≤ 300 → 1 ≤ e →
    (∃ i : ℕ, 1 ≤ i ∧ a i = p ^ e) → ∃ j : ℕ, 1 ≤ j ∧ a j = p ^ (e+1)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 p hp hle hseen b
  have all (m : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ a i = p ^ (m + 1) := by
    induction m with
    | zero => simpa using hseen
    | succ m ih => exact h2 p (m+1) hp hle (by omega) ih
  let e := (terms b).sum + 4
  have high : (terms b).sum < p ^ e := by
    have h := Nat.lt_two_pow_self (n := e)
    exact lt_trans (by unfold e; omega) (h.trans_le (Nat.pow_le_pow_left hp.two_le e))
  obtain ⟨i,hi,hai⟩ := all ((terms b).sum + 3)
  change a i = p ^ e at hai
  have late : b+2 < i := by
    by_contra! hl
    exact high.not_ge (member_le_sum (terms b) (mem_terms_iff.mpr ⟨i,hi,hl,hai⟩))
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3, by omega⟩
  rw [next_eq_a] at hai
  exact ⟨k,by omega,h1 k p e hp (by unfold e; omega) hai⟩

end OMA.R_oeis_a367750_R1_H2_R2_H2_R1_H1_R1