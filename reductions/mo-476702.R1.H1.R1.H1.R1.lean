import OMAReductions.R_mo_476702_R1_H1_R1
import Mathlib

/-!
# A residue criterion for the short factorial sum

Write A(n) for the sum of the factorials from 1 through n. Wilson's theorem
gives (p+j)! + p j! divisible by p squared, by induction on j. Consequently
if p divides A(n) and n is at least p, a second factor p occurs precisely
when A(p-1)/p agrees modulo p with the sum of the factorials from 0 to n-p.
For n below 2p the latter sum ends before p. The two remaining problems ask
for a prime exceeding p in the exceptional case and in the case p exceeds n.
-/

namespace OMA.R_mo_476702_R1_H1_R1_H1_R1
open Finset OMA.R_mo_476702_R1

private lemma shift (p : ℕ) (hp : p.Prime) (j : ℕ) :
    p ^ 2 ∣ (p + j).factorial + p * j.factorial := by
  induction j with
  | zero =>
    have : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ (p - 1).factorial + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.wilsons_lemma]
      exact neg_add_cancel _
    rw [Nat.add_zero, Nat.factorial_zero, mul_one]
    have he : p.factorial = p * (p-1).factorial := by
      simpa only [Nat.sub_add_cancel hp.pos] using Nat.factorial_succ (p-1)
    rw [he, show p * (p-1).factorial + p = p * ((p-1).factorial + 1) by ring, sq]
    exact Nat.mul_dvd_mul_left p hd
  | succ j ih =>
    have h : p ^ 2 ∣ p * (p+j).factorial := by
      rw [sq]
      exact Nat.mul_dvd_mul_left p (Nat.dvd_factorial hp.pos (by omega))
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ j]
    rw [show (p+j+1) * (p+j).factorial + p * ((j+1) * j.factorial) =
        (j+1) * ((p+j).factorial + p * j.factorial) + p * (p+j).factorial by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih (j+1)) h

private lemma tail (p : ℕ) (hp : p.Prime) (j : ℕ) :
    (∑ k ∈ Icc 1 (p - 1 + j), k.factorial) + p * (∑ k ∈ range j, k.factorial) ≡
      (∑ k ∈ Icc 1 (p - 1), k.factorial) [MOD p ^ 2] := by
  induction j with
  | zero => simp; exact Nat.ModEq.refl _
  | succ j ih =>
    have hp' := hp.pos
    have h := Nat.modEq_zero_iff_dvd.mpr (shift p hp j)
    rw [← Nat.add_assoc, sum_Icc_succ_top (by omega), sum_range_succ, mul_add,
      show p - 1 + j + 1 = p + j by omega, add_add_add_comm]
    exact (ih.add h).trans (by rw [add_zero])

private lemma test (p n : ℕ) (hp : p.Prime) (hpn : p ≤ n)
    (hd : p ∣ ∑ k ∈ Icc 1 n, k.factorial) :
    p ^ 2 ∣ (∑ k ∈ Icc 1 n, k.factorial) ↔
    (∑ k ∈ Icc 1 (p - 1), k.factorial) / p ≡
      (∑ k ∈ range (n + 1 - p), k.factorial) [MOD p] := by
  have hp' := hp.pos
  have hd' := (dvd_congr (A_mod_prime n p hp hpn)).mp hd
  have hs := tail p hp (n + 1 - p)
  rw [show p - 1 + (n + 1 - p) = n by omega, sq] at hs
  rw [sq, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    apply Nat.ModEq.mul_left_cancel' hp.ne_zero
    rw [Nat.mul_div_cancel' hd']
    have ha := h.add (Nat.ModEq.refl (p * (∑ k ∈ range (n + 1 - p), k.factorial)))
    rw [zero_add] at ha
    exact hs.symm.trans ha
  · intro h
    have hm := h.mul_left' p
    rw [Nat.mul_div_cancel' hd'] at hm
    have hz := hs.trans hm
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (p * (∑ k ∈ range (n + 1 - p), k.factorial)))
    rw [zero_add]
    exact hz

/-- The quotient of the prefix fixes the exceptional residue for the short sum. -/
def H1 : Prop := ∀ p n : ℕ, p.Prime → p ≤ n → p ∣ (∑ k ∈ Icc 1 n, k.factorial) →
    (p ^ 2 ∣ (∑ k ∈ Icc 1 n, k.factorial) ↔
      (∑ k ∈ Icc 1 (p - 1), k.factorial) / p ≡
        (∑ k ∈ range (n + 1 - p), k.factorial) [MOD p])

/-- A residue match with p at most n must produce a larger prime divisor. -/
def H2 : Prop := ∀ n p : ℕ, Even n → 3 < n → p.Prime → p ≤ n → n < 2 * p →
    p ∣ (∑ k ∈ Icc 1 (p - 1), k.factorial) →
    (∑ k ∈ Icc 1 (p - 1), k.factorial) / p ≡
      (∑ k ∈ range (n + 1 - p), k.factorial) [MOD p] →
    ∃ q : ℕ, p < q ∧ q.Prime ∧ q ∣ (∑ k ∈ Icc 1 n, k.factorial)

/-- For a prime beyond the summation range, only cofactors of its square matter. -/
def H3 : Prop := ∀ n p : ℕ, Even n → 3 < n → p.Prime → n < p →
    ∀ m : ℕ, (∑ k ∈ Icc 1 n, k.factorial) = p ^ 2 * m →
    ∃ q : ℕ, p < q ∧ q.Prime ∧ q ∣ m

theorem H1_holds : H1 := by
  intro p n hp hpn hd
  exact test p n hp hpn hd

theorem main : H1 → H2 → H3 → OMA.R_mo_476702_R1_H1_R1.H1 := by
  intro criterion small large n he hn p hp hd hmax hshort
  apply (factorization_eq_one_iff hp (A_ne_zero (n := n) (by omega))).mpr
  refine ⟨hd, ?_⟩
  intro hs
  rcases le_or_gt p n with hpn | hnp
  · have hpref := (dvd_congr (A_mod_prime n p hp hpn)).mp hd
    obtain ⟨q, hq, prime, hdiv⟩ :=
      small n p he hn hp hpn hshort hpref ((criterion p n hp hpn hd).mp hs)
    exact hq.not_ge (hmax q prime hdiv)
  · obtain ⟨m,hm⟩ := hs
    obtain ⟨q, hq, prime, hdiv⟩ := large n p he hn hp hnp m hm
    apply hq.not_ge
    apply hmax q prime
    rw [hm]
    exact dvd_mul_of_dvd_right hdiv _

end OMA.R_mo_476702_R1_H1_R1_H1_R1
