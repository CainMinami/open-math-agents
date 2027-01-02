import OMAReductions.R_oeis_a238194_c2_R1
import Mathlib

/-!
# Separating the small factors of the discriminant

Remove the gcd with a primorial once. The gcd itself is squarefree
and its overlap with the quotient detects repeated small factors.
For larger primes the remaining obstruction has a root formulation
for X^n + (-1)^n (X-1) modulo the prime square.
-/

namespace OMA.R_oeis_a238194_c2_R1_H1_R1

open OMA.S_oeis_a238194_c2

/-- The quotient shares a prime with the removed part exactly on the list. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 0 → 2 ≤ n → n ≤ 1000 →
    let d := (v n).natAbs
    let g := Nat.gcd d (primorial 10000)
    (¬ g.Coprime (d/g)) ↔ n ∈ listed

/-- A repeated large factor would give a root at the unique solution
of (n-1)x = n modulo its square. -/
def H2 : Prop := ∀ n p : ℕ, 2 ≤ n → n ≤ 1000 → 10000 < p → p.Prime →
    p*p ∣ (v n).natAbs →
    ∃ x : ZMod (p*p), ((n : ZMod (p*p))-1)*x = n ∧
      x^n + (-1)^n * (x-1) = 0

/-- Exclude these specific modular roots for unlisted indices. -/
def H3 : Prop := ∀ n p : ℕ, n % 2 = 0 → 2 ≤ n → n ≤ 1000 → n ∉ listed →
    10000 < p → p.Prime → p*p ≤ (v n).natAbs →
    ∀ x : ZMod (p*p), ((n : ZMod (p*p))-1)*x = n →
      x^n + (-1)^n * (x-1) ≠ 0

private lemma criterion (P d : ℕ) (pos : 0 < d) (sfP : Squarefree P)
    (small : ∀ p : ℕ, p.Prime → p ≤ 10000 → p ∣ P)
    (large : ∀ p : ℕ, p.Prime → 10000 < p → p*p ≤ d → ¬ p*p ∣ d)
    (cop : (d.gcd P).Coprime (d / d.gcd P)) : Squarefree d := by
  let g := d.gcd P
  have hg : g ∣ d := Nat.gcd_dvd_left _ _
  have eq : g * (d/g) = d := Nat.mul_div_cancel' hg
  have sf : Squarefree g := sfP.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  rw [← eq, Nat.squarefree_mul_iff]
  refine ⟨cop, sf, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p hp hd
  have pd : p ∣ d/g := dvd_trans (dvd_mul_right p p) hd
  have div : d/g ∣ d := ⟨g, by rw [mul_comm, eq]⟩
  by_cases le : p ≤ 10000
  · have pg : p ∣ g := Nat.dvd_gcd (dvd_trans pd div) (small p hp le)
    have tmp := Nat.dvd_gcd pg pd
    change g.Coprime (d/g) at cop
    rw [cop.gcd_eq_one] at tmp
    exact hp.not_dvd_one tmp
  have all := dvd_trans hd div
  exact large p hp (by omega) (Nat.le_of_dvd pos all) all

theorem main : H1 → H2 → H3 → OMA.R_oeis_a238194_c2_R1.H1 := by
  intro h1 h2 h3 n even lo hi
  have pos : 0 < (v n).natAbs := by
    apply Int.natAbs_pos.mpr
    unfold v
    rw [(Nat.even_iff.mpr even).neg_one_pow]
    have : (0 : ℤ) < n - 1 := by omega
    positivity
  have sieve := h1 n even lo hi
  rw [← Int.squarefree_natAbs]
  constructor
  · intro bad
    by_contra out
    apply bad
    refine criterion _ _ pos (squarefree_primorial 10000)
      (fun p hp => hp.dvd_primorial_iff.mpr) ?_ (Classical.byContradiction fun h => out (sieve.mp h))
    intro p hp hlarge bound div
    obtain ⟨x,hx,hval⟩ := h2 n p lo hi hlarge hp div
    exact h3 n p even lo hi out hlarge hp bound x hx hval
  · intro listed' sq
    apply sieve.mpr listed'
    apply Nat.coprime_of_squarefree_mul
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact sq

end OMA.R_oeis_a238194_c2_R1_H1_R1
