import OMAReductions.R_OeisA210186_conjecture_2_R2
import Mathlib

/-!
Take a product of all crossing sums. Intersect its prime factors with
a primorial using gcd, so repeated hits cost nothing. Compare the
growth of that gcd to growth of the primorial itself. The exponents
use the uniform inequality (3u/4)^18 ≥ u^17 for u ≥ 196.
-/

namespace OMA.R_OeisA210186_conjecture_2_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ (S : Finset ℕ) (P : ℕ), (∀ p ∈ S, p.Prime ∧ p ∣ P) → (∏ p ∈ S, p) ∣ P

def H2 : Prop :=
  ∀ (u : ℕ) (S T : Finset ℕ), 196 ≤ u →
    (∀ p ∈ S, p < u) → (∀ p ∈ T, 3*u/4 < p) → S.card ≤ 2*T.card →
    (∏ p ∈ S, p)^17 ≤ (∏ p ∈ T, p)^36

def H3 : Prop :=
  ∀ l u : ℕ, l < u →
    let A := fun b : ℕ => ∏ p ∈ (range b).filter Nat.Prime, p
    let D := ∏ p ∈ (Ioo l u).filter Nat.Prime, p
    A u = A (l+1)*D ∧ (A (l+1)).Coprime D ∧ 0 < D

def H4 : Prop :=
  ∀ n : ℕ, 14 ≤ n →
  let A := fun b : ℕ => ∏ p ∈ (range b).filter Nat.Prime, p
  let l := 3*n^2/4
  let P := ∏ i ∈ Icc 1 (n/2), ∏ j ∈ Ioc (n/2) n,
    (Nat.kthPrimorial i + Nat.kthPrimorial j)
  (P.gcd (A (n^2)))^36 * A (l+1)^17 < (P.gcd (A (l+1)))^36 * A (n^2)^17

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA210186_conjecture_2_R2.H1 := by
  intro combine size splitBand growth n hn
  let A := fun b : ℕ => ∏ p ∈ (range b).filter Nat.Prime, p
  let l := 3*n^2/4
  let P := ∏ i ∈ Icc 1 (n/2), ∏ j ∈ Ioc (n/2) n,
    (Nat.kthPrimorial i + Nat.kthPrimorial j)
  let S := (Ioo l (n^2)).filter Nat.Prime
  let D := ∏ p ∈ S, p
  let pairs := Icc 1 n ×ˢ Icc 1 n
  let T := S.filter fun q =>
    (pairs.filter fun ij => ij.1 ≤ n/2 ∧ n/2 < ij.2 ∧
      q ∣ Nat.kthPrimorial ij.1 + Nat.kthPrimorial ij.2).Nonempty
  change 2 * T.card < S.card
  have hu : 196 ≤ n^2 := by nlinarith
  have hl : l < n^2 := by unfold l; omega
  obtain ⟨eq,cop,pos⟩ := splitBand l (n^2) hl
  have ht : T ⊆ S := filter_subset _ _
  have div : (∏ p ∈ T, p) ∣ P := by
    apply combine
    intro p hp
    obtain ⟨hs,ij,hij⟩ := mem_filter.mp hp
    obtain ⟨hij,hi,hj,hp⟩ := mem_filter.mp hij
    obtain ⟨hi',hj'⟩ := mem_product.mp hij
    refine ⟨(mem_filter.mp hs).2, hp.trans ?_⟩
    exact (dvd_prod_of_mem (fun j => Nat.kthPrimorial ij.1 + Nat.kthPrimorial j)
      (mem_Ioc.mpr ⟨hj,(mem_Icc.mp hj').2⟩)).trans
      (dvd_prod_of_mem (fun i => ∏ j ∈ Ioc (n/2) n, (Nat.kthPrimorial i + Nat.kthPrimorial j))
        (mem_Icc.mpr ⟨(mem_Icc.mp hi').1,hi⟩))
  have bd : (∏ p ∈ T, p) ≤ P.gcd D :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos)
      (Nat.dvd_gcd div (prod_dvd_prod_of_subset T S (fun p => p) ht))
  by_contra! many
  have lower := size (n^2) S T hu (fun _ h => (mem_Ioo.mp (mem_filter.mp h).1).2)
    (fun _ h => (mem_Ioo.mp (mem_filter.mp (ht h)).1).1) many
  have h : D^17 ≤ (P.gcd D)^36 := lower.trans (Nat.pow_le_pow_left bd 36)
  have g : (P.gcd (A (n^2)))^36 * A (l+1)^17 <
      (P.gcd (A (l+1)))^36 * A (n^2)^17 := growth n hn
  change A (n^2) = A (l+1)*D at eq
  change (A (l+1)).Coprime D at cop
  rw [eq, cop.gcd_mul, mul_pow, mul_pow] at g
  exact g.not_ge (by
    rw [mul_assoc, mul_comm ((P.gcd D)^36)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

end OMA.R_OeisA210186_conjecture_2_R2_H1_R1
