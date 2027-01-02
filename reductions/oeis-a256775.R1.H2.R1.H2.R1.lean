import OMAReductions.R_oeis_a256775_R1_H2_R1
import Mathlib

/-! # The large factor is counted by a unique even representative -/

namespace OMA.R_oeis_a256775_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Select the even representative from the pair of roots. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 41 < q → q%4 = 1 →
    ∃! n : ℕ, n < q ∧ n%2 = 0 ∧ q ∣ n^2+81

/-- Necessary conditions on the large factor and the sample point. -/
def H2 : Prop := ∀ n p q : ℕ, 41 < n → p.Prime → q.Prime → p ≤ q →
    n^2+81 = p*q → p*q < p^3 →
    n < q ∧ n%2 = 0 ∧ q%4 = 1 ∧ q^3 < (n^2+81)^2 ∧ (n^2+81)/q = p

/-- An unweighted estimate for primes whose even representative lies
in the interval and gives a prime complementary factor. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ, (∀ q : ℕ, q.Prime → 41 < q → q%4 = 1 →
    f q < q ∧ f q % 2 = 0 ∧ q ∣ (f q)^2+81) →
  ∃ A : ℕ, ∀ X ≥ A,
    let M := (2*X)^2+81
    let good := fun q : ℕ => q.Prime ∧ q%4 = 1 ∧ X < f q ∧ f q ≤ 2*X ∧
      q^3 < ((f q)^2 + 81)^2 ∧ (((f q)^2 + 81)/q).Prime
    4 * (2 * Nat.log 2 M + 4) * ((Ioc X M).filter good).card ≤ 9*X

theorem main : H1 → H2 → H3 → OMA.R_oeis_a256775_R1_H2_R1.H2 := by
  intro roots surface bound
  have ex (q : ℕ) : ∃ n : ℕ, (n < q ∧ n%2 = 0 ∧ q ∣ n^2+81) ∨
      ¬ (q.Prime ∧ 41 < q ∧ q%4 = 1) := by
    by_cases h : q.Prime ∧ 41 < q ∧ q%4 = 1
    · obtain ⟨n,hn⟩ := (roots q h.1 h.2.1 h.2.2).exists
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩
  choose f hf using ex
  have spec (q : ℕ) (hp : q.Prime) (hl : 41 < q) (hr : q%4 = 1) :=
    (hf q).resolve_right (not_not.mpr ⟨hp,hl,hr⟩)
  obtain ⟨A,ha⟩ := bound f spec
  refine ⟨max 41 A, fun X hx => ?_⟩
  let M := (2*X)^2+81
  let Q := Ioc X M
  let good := fun q : ℕ => q.Prime ∧ q%4 = 1 ∧ X < f q ∧ f q ≤ 2*X ∧
      q^3 < ((f q)^2 + 81)^2 ∧ (((f q)^2 + 81)/q).Prime
  let T := fun q : ℕ => (Ioc X (2*X)).filter fun n => ∃ p : ℕ, p.Prime ∧ q.Prime ∧
    p ≤ q ∧ n^2+81 = p*q ∧ p*q < p^3
  let W := 4 * (2 * Nat.log 2 M + 4)
  have info (q n : ℕ) (h : n ∈ T q) : n = f q ∧ good q ∧ q^3 < M^2 := by
    obtain ⟨hi,p,hp,hq,hle,he,hr⟩ := mem_filter.mp h
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    obtain ⟨hg,ho,h4,hc,hd⟩ := surface n p q (by omega) hp hq hle he hr
    have hlarge : 41 < q := by omega
    have heq : n = f q := (roots q hq hlarge h4).unique
      ⟨hg,ho,⟨p,he.trans (mul_comm _ _)⟩⟩ (spec q hq hlarge h4)
    refine ⟨heq,?_,hc.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.pow_le_pow_left up 2) 81) 2)⟩
    unfold good
    rw [← heq, hd]
    exact ⟨hq,h4,lo,up,hc,hp⟩
  have per (q : ℕ) (hq : q ∈ Q) :
      12 * ((Nat.log 2 q + 1) * (T q).card) ≤ if good q then W else 0 := by
    by_cases ht : (T q).Nonempty
    · obtain ⟨n,hn⟩ := ht
      obtain ⟨_,hg,hc⟩ := info q n hn
      rw [if_pos hg]
      have hcard : (T q).card ≤ 1 := by
        apply card_le_one.mpr
        exact fun i hi j hj => (info q i hi).1.trans (info q j hj).1.symm
      have hlo : 2^(Nat.log 2 q * 3) ≤ q^3 := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by
          have := (mem_Ioc.mp hq).1
          omega : q ≠ 0)) 3
      have hhi : M^2 < 2^((Nat.log 2 M+1)*2) := by
        rw [pow_mul]
        exact (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mpr
          (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) M)
      have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
        (hlo.trans_lt (hc.trans hhi))
      have ht := Nat.mul_le_mul_left (Nat.log 2 q+1) hcard
      unfold W
      omega
    · have he : T q = ∅ := not_nonempty_iff_eq_empty.mp ht
      simp [he]
  have hb : W * (Q.filter good).card ≤ 9*X := ha X (by omega)
  change 12 * (∑ q ∈ Q, (Nat.log 2 q + 1)*(T q).card) ≤ 9*X
  rw [mul_sum]
  apply (sum_le_sum per).trans
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  exact hb

end OMA.R_oeis_a256775_R1_H2_R1_H2_R1
