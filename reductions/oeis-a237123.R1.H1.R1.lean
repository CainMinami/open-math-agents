import OMAReductions.R_oeis_a237123_R1

/-!
Index the possible summands by a finite prime support and a multiplier
on that support. Use one factor per numerical value, independent of the
number of certificates for it. The weight (n+1)^2 encodes cardinality
without a carry from the sum, even for the full set of candidates.
-/

namespace OMA.R_oeis_a237123_R1_H1_R1

open Finset Polynomial
open scoped Classical

def H1 : Prop :=
  ∀ a k : ℕ, 0 < a → ((∃ t : ℕ, a.totient = t^k) ↔
    ∃ (S : Finset ℕ) (m t : ℕ), (∀ p ∈ S, p.Prime) ∧
      m.primeFactors ⊆ S ∧ a = m * ∏ p ∈ S, p ∧ m * (∏ p ∈ S, (p-1)) = t^k)

def H2 : Prop :=
  ∀ (A : Finset ℕ) (n k : ℕ), A ⊆ Icc 1 n →
    (∏ a ∈ A, (1+(X : ℕ[X])^(a+(n+1)^2))).coeff (n+k*(n+1)^2) ≠ 0 →
    ∃ T ⊆ A, T.card = k ∧ (∑ a ∈ T, a) = n

def H3 : Prop :=
  ∀ (T : Finset ℕ) (k : ℕ), T.card = k →
    ∃ x : Fin k → ℕ, StrictMono x ∧ (∀ i, x i ∈ T) ∧ ∑ i, x i = ∑ a ∈ T, a

def H4 : Prop :=
  ∀ k : ℕ, k%2 = 0 → 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let A := (Icc 1 n).filter fun a =>
      ∃ (S : Finset ℕ) (m t : ℕ), (∀ p ∈ S, p.Prime) ∧
      m.primeFactors ⊆ S ∧ a = m * ∏ p ∈ S, p ∧ m * (∏ p ∈ S, (p-1)) = t^k
    (∏ a ∈ A, (1+(X : ℕ[X])^(a+(n+1)^2))).coeff (n+k*(n+1)^2) ≠ 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a237123_R1.H1 := by
  intro support extract sort coeffs k even hk
  obtain ⟨N,hN⟩ := coeffs k even hk
  refine ⟨N+1, by omega, ?_⟩
  intro n hn
  let A := (Icc 1 n).filter fun a =>
    ∃ (S : Finset ℕ) (m t : ℕ), (∀ p ∈ S, p.Prime) ∧
      m.primeFactors ⊆ S ∧ a = m * ∏ p ∈ S, p ∧ m * (∏ p ∈ S, (p-1)) = t^k
  obtain ⟨T,hT,ht,hs⟩ := extract A n k (filter_subset _ _) (hN n (by omega))
  obtain ⟨x,mono,hx,sum⟩ := sort T k ht
  have pos (i) : 0 < x i := (mem_Icc.mp (mem_filter.mp (hT (hx i))).1).1
  refine ⟨x,mono,pos,sum.trans hs,?_⟩
  exact fun i => (support _ k (pos i)).mpr (mem_filter.mp (hT (hx i))).2

end OMA.R_oeis_a237123_R1_H1_R1
