import OMAReductions.R_mo_515132_R2_H2_R1

-- Step mo-515132.R2.H2.R1.H1
-- Split by @thread3d (parent reduction by @bigdegenenergy). Proof written by Claude Code (Claude Opus) agents.
-- Base case n = 31: every spiral entry up to ring 31 is at most 3969 < 64 ^ 2, so primality
-- agrees with trial division by numbers below 64. With that predicate the kernel evaluates
-- axisPrimeSum 31 = 41301 = 3 ^ 2 * 13 * 353 and checks that it does not divide the
-- (squarefree) diagonal prime product.

namespace OMA.Aux_mo_515132_R2_H2_R1_H1

open OMA.S_mo_515132

/-- Trial division by numbers below 64. -/
def smallPrime (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m < 64, 2 ≤ m → m < p → ¬ m ∣ p

instance : DecidablePred smallPrime := fun p => by unfold smallPrime; infer_instance

theorem prime_iff_smallPrime (p : ℕ) (hp : p ≤ 3969) : Nat.Prime p ↔ smallPrime p := by
  constructor
  · intro h
    refine ⟨h.two_le, fun m _ h2 hlt hd => ?_⟩
    have := (Nat.prime_def_lt.1 h).2 m hlt hd
    omega
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hsq : (Nat.minFac p) ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 : 2 ≤ Nat.minFac p := (Nat.minFac_prime (by omega)).two_le
    have h64 : Nat.minFac p < 64 := by nlinarith
    have hltp : Nat.minFac p < p := by nlinarith
    exact h _ h64 hm2 hltp (Nat.minFac_dvd p)

theorem filter_eq (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ 3969) :
    s.filter Nat.Prime = s.filter smallPrime :=
  Finset.filter_congr (fun x hx => prime_iff_smallPrime x (hs x hx))

theorem entries_le (k : ℕ) (hk : k ∈ Finset.Icc 1 31) :
    (∀ x ∈ axisEntries k, x ≤ 3969) ∧ (∀ x ∈ diagonalEntries k, x ≤ 3969) := by
  rw [Finset.mem_Icc] at hk
  have hk2 : k ^ 2 ≤ 961 := by nlinarith
  constructor <;> intro x hx <;>
    simp only [axisEntries, diagonalEntries, Finset.mem_insert, Finset.mem_singleton] at hx <;>
    rcases hx with rfl | rfl | rfl | rfl <;> omega

theorem base_case : ¬ (axisPrimeSum 31 ∣ diagonalPrimeProduct 31) := by
  have hA : axisPrimeSum 31 =
      ∑ k ∈ Finset.Icc 1 31, ((axisEntries k).filter smallPrime).sum id :=
    Finset.sum_congr rfl (fun k hk => by rw [filter_eq _ (entries_le k hk).1])
  have hP : diagonalPrimeProduct 31 =
      ∏ k ∈ Finset.Icc 1 31, ((diagonalEntries k).filter smallPrime).prod id :=
    Finset.prod_congr rfl (fun k hk => by rw [filter_eq _ (entries_le k hk).2])
  rw [hA, hP]
  decide +kernel

end OMA.Aux_mo_515132_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_515132_R2_H2_R1.H1 := by
  intro n _ h
  subst h
  exact OMA.Aux_mo_515132_R2_H2_R1_H1.base_case
