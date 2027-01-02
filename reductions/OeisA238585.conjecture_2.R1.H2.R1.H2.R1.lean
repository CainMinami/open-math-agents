import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1
import Mathlib

/-!
Pass from prime indices to primes q of prime rank. With x equal to
the offset, the primitive sum q²+x² has no prime divisor congruent to
three modulo four. A finite sieve over the remaining primes through
sqrt(2x²) detects compositeness exactly. A positive lower bound using
signed weights on subsets suffices. In particular the weights can
vanish for large subsets, without requiring full inclusion-exclusion.
-/

namespace OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 44 < n →
    let x := Nat.nth Nat.Prime (n-1) - 1
    10 ≤ x ∧ 44 < Nat.primeCounting (x+1) ∧ Even x ∧ (x+1).Prime ∧
    ∀ q : ℕ, 11 ≤ q → q ≤ x → q.Prime → (Nat.primeCounting q).Prime →
      ∃ p : ℕ, 5 ≤ p ∧ p < n ∧ p.Prime ∧ Nat.nth Nat.Prime (p-1) = q

def H2 : Prop :=
  ∀ x q : ℕ, 10 ≤ x → Even x → 11 ≤ q → q ≤ x → q.Prime → ¬ q ∣ x →
    ((q^2+x^2).Prime ↔
      ∀ r : ℕ, r.Prime → r^2 ≤ 2*x^2 → r%4=1 → ¬ r ∣ x → ¬ r ∣ q^2+x^2)

def H3 : Prop :=
  ∀ (S R : Finset ℕ) (f : ℕ → ℕ) (w : Finset ℕ → ℤ),
    (w ∅ = 1 ∧
    (∀ T ⊆ R, T.Nonempty → (∑ d ∈ T.powerset, w d) ≤ 0)) →
    (∑ d ∈ R.powerset, w d * ((S.filter (fun q => ∀ r ∈ d, r ∣ f q)).card:ℤ)) ≤
      ((S.filter (fun q => ∀ r ∈ R, ¬ r ∣ f q)).card:ℤ)

def H4 : Prop :=
  ∀ x : ℕ, 10 ≤ x → 44 < Nat.primeCounting (x+1) → Even x → (x+1).Prime →
    ((Nat.Prime (9+x^2) ∧ ¬ Nat.Prime (25+x^2)) ∨
     (Nat.Prime (25+x^2) ∧ ¬ Nat.Prime (9+x^2))) →
    let S := (Icc 11 x).filter (fun q =>
      q.Prime ∧ (Nat.primeCounting q).Prime ∧ ¬ q ∣ x)
    let R := (Icc 5 (2*x)).filter (fun r =>
      r.Prime ∧ r^2 ≤ 2*x^2 ∧ r%4=1 ∧ ¬ r ∣ x)
    let f := fun q : ℕ => q^2+x^2
    ∃ w : Finset ℕ → ℤ, (w ∅ = 1 ∧
    (∀ T ⊆ R, T.Nonempty → (∑ d ∈ T.powerset, w d) ≤ 0)) ∧
      0 < (∑ d ∈ R.powerset, w d * ((S.filter (fun q => ∀ r ∈ d, r ∣ f q)).card:ℤ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA238585_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn hx
  let x := Nat.nth Nat.Prime (n-1) - 1
  obtain ⟨hlo,hpc,he,hp,hind⟩ := h1 n hn
  obtain ⟨w,hw,hpos⟩ := h4 x hlo hpc he hp hx
  let S := (Icc 11 x).filter (fun q =>
    q.Prime ∧ (Nat.primeCounting q).Prime ∧ ¬ q ∣ x)
  let R := (Icc 5 (2*x)).filter (fun r =>
    r.Prime ∧ r^2 ≤ 2*x^2 ∧ r%4=1 ∧ ¬ r ∣ x)
  let f := fun q : ℕ => q^2+x^2
  have hs := hpos.trans_le (h3 S R f w hw)
  have hs' : 0 < (S.filter (fun q => ∀ r ∈ R, ¬ r ∣ f q)).card := by exact_mod_cast hs
  obtain ⟨q,hq⟩ := card_pos.mp hs'
  obtain ⟨hS,hsieve⟩ := mem_filter.mp hq
  obtain ⟨hI,hprime,hrank,hcop⟩ := mem_filter.mp hS
  obtain ⟨hl,hu⟩ := mem_Icc.mp hI
  obtain ⟨p,h5,hnp,hpp,hpi⟩ := hind q hl hu hprime hrank
  have hf : (q^2+x^2).Prime := by
    apply (h2 x q hlo he hl hu hprime hcop).mpr
    intro r hr hb hmod hrx
    have hrlo := hr.two_le
    have hrhi : r ≤ 2*x := by nlinarith
    exact hsieve r (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hrhi⟩,hr,hb,hmod,hrx⟩)
  refine ⟨p,h5,mem_Ico.mpr ⟨by omega,hnp⟩,hpp,?_⟩
  change (Nat.nth Nat.Prime (p-1)^2 + x^2).Prime
  rw [hpi]
  exact hf

end OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1
