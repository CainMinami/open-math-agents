import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1
import Mathlib

/-!
# Three-factor endpoints against six or more factors in A056777

Prime factors are counted with multiplicity. The three-factor endpoint is squarefree,
a prime cube, or p²q with distinct primes.

The cube case is impossible. Equal totient jumps give m-φ(m)=p². Write m=ru with r the
least prime factor of m. Then u ≤ m-φ(m)=p² and r⁶ ≤ m, so r⁵ ≤ u. Hence m ≤ p^(12/5),
which is far below p³-12.

The two remaining shapes are the leaves.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H1_R1

open Nat OeisA56777
open scoped ArithmeticFunction.sigma

theorem minFac_pow_length_le {m : ℕ} (hm : m ≠ 0) :
    m.minFac ^ m.primeFactorsList.length ≤ m := by
  have h := List.pow_card_le_prod m.primeFactorsList m.minFac (fun x hx =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hx).two_le
      (Nat.dvd_of_mem_primeFactorsList hx))
  rwa [Nat.prod_primeFactorsList hm] at h

/-- A prime cube has no partner with at least six prime factors at distance twelve
with the same totient jump. -/
theorem no_cube_six_pair {p m : ℕ} (hp : p.Prime) (hm : 6 ≤ m.primeFactorsList.length)
    (hgap : p^3+12=m ∨ m+12=p^3)
    (hφ : (p^3).totient+m=m.totient+p^3) : False := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hm1 : m ≠ 1 := by rintro rfl; simp at hm
  have hdef : (p^3).totient+p^2=p^3 := by
    rw [show (p^3).totient=p^2*(p-1) from Nat.totient_prime_pow_succ hp 2]
    have hp1 := hp.pos
    zify [hp1]
    ring
  have hh : m.totient+p^2=m := by omega
  have hrp : m.minFac.Prime := Nat.minFac_prime hm1
  obtain ⟨u,hu⟩ := Nat.minFac_dvd m
  have hd := OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1.A056777EvenRepeatedThreeFive.phi_lower_defect
    (u:=u) hrp
  rw [← hu] at hd
  have hup : u ≤ p^2 := by omega
  have hpow : m.minFac^6 ≤ m :=
    (Nat.pow_le_pow_right hrp.pos hm).trans (minFac_pow_length_le hm0)
  have hr5 : m.minFac^5 ≤ u := by
    have h6 : m.minFac*m.minFac^5 ≤ m.minFac*u := by
      rw [← hu]
      calc m.minFac*m.minFac^5 = m.minFac^6 := by ring
        _ ≤ m := hpow
    exact Nat.le_of_mul_le_mul_left h6 hrp.pos
  have h64 : 64 ≤ m := by
    have h := (Nat.pow_le_pow_left hrp.two_le 6).trans hpow
    simpa using h
  have hmle : m ≤ m.minFac*p^2 := by
    calc m = m.minFac*u := hu
      _ ≤ m.minFac*p^2 := Nat.mul_le_mul_left _ hup
  have hm5 : m^5 ≤ p^12 := by
    calc m^5 ≤ (m.minFac*p^2)^5 := Nat.pow_le_pow_left hmle 5
      _ = m.minFac^5*p^10 := by ring
      _ ≤ p^2*p^10 := Nat.mul_le_mul_right _ (hr5.trans hup)
      _ = p^12 := by ring
  have hP : p^3 ≤ 2*m := by omega
  have hP4 : p^12 ≤ 16*m^4 := by
    calc p^12 = (p^3)^4 := by ring
      _ ≤ (2*m)^4 := Nat.pow_le_pow_left hP 4
      _ = 16*m^4 := by ring
  have hmm : m*m^4 ≤ 16*m^4 := by
    calc m*m^4 = m^5 := by ring
      _ ≤ 16*m^4 := hm5.trans hP4
  have h16 := Nat.le_of_mul_le_mul_right hmm (by positivity)
  omega

/-- The three-factor endpoint is p²q with distinct primes. -/
def H1 : Prop :=
  ∀ n : ℕ, A n →
    ((n.primeFactorsList.length = 3 ∧ 6 ≤ (n + 12).primeFactorsList.length ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p^2*q) ∨
      ((n + 12).primeFactorsList.length = 3 ∧ 6 ≤ n.primeFactorsList.length ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n + 12 = p^2*q)) →
    1 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card →
    1 ≤ ((n + 12).primeFactors.filter fun p =>
      p ≠ 2 ∧ Odd ((n + 12).factorization p)).card →
    ((n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card ≤ 2 ∨
      ((n + 12).primeFactors.filter fun p =>
        p ≠ 2 ∧ Odd ((n + 12).factorization p)).card ≤ 2) →
    False

/-- The three-factor endpoint is squarefree and its partner is not. -/
def H2 : Prop :=
  ∀ n : ℕ, A n →
    ((n.primeFactorsList.length = 3 ∧ Squarefree n ∧
        6 ≤ (n + 12).primeFactorsList.length ∧ ¬ Squarefree (n + 12)) ∨
      ((n + 12).primeFactorsList.length = 3 ∧ Squarefree (n + 12) ∧
        6 ≤ n.primeFactorsList.length ∧ ¬ Squarefree n)) →
    1 ≤ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card →
    1 ≤ ((n + 12).primeFactors.filter fun p =>
      p ≠ 2 ∧ Odd ((n + 12).factorization p)).card →
    ((n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card ≤ 2 ∨
      ((n + 12).primeFactors.filter fun p =>
        p ≠ 2 ∧ Odd ((n + 12).factorization p)).card ≤ 2) →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1.H1 := by
  intro hsq hfree n ha hcounts hsf hodd₁ hodd₂ hsupport
  have ht := ha.2.2.1
  rcases hcounts with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · by_cases hs : Squarefree n
    · exact hfree n ha (Or.inl ⟨h₁,hs,h₂,hsf.resolve_left (not_not.mpr hs)⟩) hodd₁ hodd₂ hsupport
    · obtain ⟨p,q,hp,hq,hform⟩ :=
        OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.A056777RepeatedTriple.pow_two_mul_of_nonsquarefree_length_three
          h₁ hs
      by_cases hpq : p = q
      · subst hpq
        have hc : n = p^3 := by rw [hform]; ring
        rw [hc] at ht h₂
        exact no_cube_six_pair hp h₂ (Or.inl rfl) (by omega)
      · exact hsq n ha (Or.inl ⟨h₁,h₂,p,q,hp,hq,hpq,hform⟩) hodd₁ hodd₂ hsupport
  · by_cases hs : Squarefree (n + 12)
    · exact hfree n ha (Or.inr ⟨h₁,hs,h₂,hsf.resolve_right (not_not.mpr hs)⟩) hodd₁ hodd₂ hsupport
    · obtain ⟨p,q,hp,hq,hform⟩ :=
        OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2.A056777RepeatedTriple.pow_two_mul_of_nonsquarefree_length_three
          h₁ hs
      by_cases hpq : p = q
      · subst hpq
        have hc : n + 12 = p^3 := by rw [hform]; ring
        rw [hc] at ht
        exact no_cube_six_pair hp h₂ (Or.inr hc) (by omega)
      · exact hsq n ha (Or.inr ⟨h₁,h₂,p,q,hp,hq,hpq,hform⟩) hodd₁ hodd₂ hsupport

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1_H1_R1
