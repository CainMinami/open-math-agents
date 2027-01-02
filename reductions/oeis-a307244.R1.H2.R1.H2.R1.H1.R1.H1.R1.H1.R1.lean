import OMAReductions.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Certify a table without evaluating a noncomputable infimum. To check a
row, verify its period by testing the prime divisors of that period. Only
progression entries between the current term and the proposed successor
need to be excluded. One failing divisor of the modulus per entry suffices.
The table asks for primality only for successors in the specified band. -/

open OMA.S_oeis_a307244 OMA.R_oeis_a307244_R1

namespace OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
    ∀ m d : ℕ, 0 < d → 3^d ≡ 1 [MOD m] →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬ 3^(d/p) ≡ 1 [MOD m]) →
    d = orderOf (3 : ZMod m)

def H2 : Prop :=
    ∀ m d t : ℕ, 0 < d → d = orderOf (3 : ZMod m) →
    m < 1+d*t → 3^(d*t) ≡ 1 [MOD m*(1+d*t)] →
    (∀ j < t, m < 1+d*j → ∃ z : ℕ, z ∣ m*(1+d*j) ∧ ¬ 3^(d*j) ≡ 1 [MOD z]) →
    sInf {k : ℕ | m < k ∧ 3^(k-1) ≡ 1 [MOD m*k]} = 1+d*t

def H3 : Prop := ∃ f : ℕ → ℕ, f 0 = 1 ∧
    ∀ i : ℕ, i ≤ 376 → ∃ d t : ℕ, 0 < d ∧ 3^d ≡ 1 [MOD f i] ∧
    (∀ p : ℕ, p.Prime → p ∣ d → ¬ 3^(d/p) ≡ 1 [MOD f i]) ∧
    f (i+1) = 1+d*t ∧ f i < 1+d*t ∧ 3^(d*t) ≡ 1 [MOD f i*(1+d*t)] ∧
    (∀ j < t, f i < 1+d*j → ∃ z : ℕ, z ∣ f i*(1+d*j) ∧ ¬ 3^(d*j) ≡ 1 [MOD z]) ∧
    (301 < i → (f (i+1)).Prime)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro period least ⟨f,f0,rows⟩ n hn hN k p hk hp hpk _ hsol
  have path (i : ℕ) (hi : i ≤ 377) : a i = f i := by
    induction i with
    | zero => exact a_zero.trans f0.symm
    | succ i ih =>
      obtain ⟨d,t,hd,hpow,hcheck,he,hlt,hval,hprev,_⟩ := rows i (by omega)
      rw [a_succ, ih (by omega),he]
      exact least _ d t hd (period _ _ hd hpow hcheck) hlt hval hprev
  have prime : (a (n+1)).Prime := by
    rw [path (n+1) (by omega)]
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := rows n hN
    exact h hn
  have hle : a (n+1) ≤ k := by
    rw [a_succ]
    exact Nat.sInf_le (show k ∈ {b : ℕ | a n < b ∧ 3^(b-1) ≡ 1 [MOD a n*b]} from ⟨hk,hsol⟩)
  have hlt : a (n+1) < k := by
    refine lt_of_le_of_ne hle ?_
    intro he
    rw [he] at prime
    have hdiv : p ∣ k := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hpk
    have h2 := hp.two_le
    have h3 := Nat.le_of_dvd prime.pos hpk
    rcases prime.eq_one_or_self_of_dvd p hdiv with h|h <;> nlinarith
  have hne : a (n+1) ≠ 3 := by
    intro he
    exact three_not_dvd (n+1) (by rw [he])
  exact ⟨a (n+1),prime,(mem_of_good (inv n).1 (inv n).2).1,hlt,hne,order_dvd_succ n⟩

end OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
