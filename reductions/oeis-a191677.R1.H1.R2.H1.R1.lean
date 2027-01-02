import OMAReductions.R_oeis_a191677_R1_H1_R2
import Mathlib

/-!
Parity forces the Giuga cofactor to be a positive even integer 2j.
For primes p other than 3 and 5, the three allowed residues modulo 30
make (p+1)/10 injective. The resulting harmonic sum bound requires
more than 2^(27j-8) such factors. The product of the distinct factors
also determines their number modulo 4.
-/

namespace OMA.R_oeis_a191677_R1_H1_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → Odd n.primeFactors.card →
    n ∣ (∑ p ∈ n.primeFactors, n / p) - 1 →
    (1 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) →
    ∃ j : ℕ, 1 ≤ j ∧ (∑ p ∈ n.primeFactors, n / p) = n*(2*j)+1 ∧
      2*(j:ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ)

def H2 : Prop :=
  ∀ S : Finset ℕ, ∀ j : ℕ, 1 ≤ j →
    (∀ p ∈ S, p%30=17 ∨ p%30=23 ∨ p%30=29) →
    2*(j:ℚ) < 1/3+1/5+∑ p ∈ S, (1:ℚ)/p → 2^(27*j-8) < S.card

def H3 : Prop :=
  ∀ n j : ℕ, Odd n → Squarefree n → n%4=1 →
    (∑ p ∈ n.primeFactors, n / p) = n*(2*j)+1 →
    n.primeFactors.card % 4 = (2*j+1)%4

def H4 : Prop :=
  ∀ n j : ℕ, 1 < n → ¬ n.Prime → Odd n → Squarefree n →
    3 ∣ n → n%9=3 → 5 ∣ n → n%25=5 → n%4=1 →
    1 ≤ j → 2^(27*j-8)+2 < n.primeFactors.card →
    n.primeFactors.card%4 = (2*j+1)%4 →
    (∀ p ∈ n.primeFactors, p=3 ∨ p=5 ∨ p%30=17 ∨ p%30=23 ∨ p%30=29) →
    (∑ p ∈ n.primeFactors, n / p) = n*(2*j)+1 →
    2*(j:ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n-1) ∧ p ∣ (n/p-1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a191677_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 n hn hnp ho hsq d3 r3 d5 r5 hc _ hr hd hsum hg
  obtain ⟨j,hj,he,hgt⟩ := h1 n hn ho hc hd hsum
  have h4n : 4 ∣ n-1 := (hg 5 (by decide) d5).1
  have hmod : n%4=1 := by omega
  have hm3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d3,by omega⟩
  have hm5 : 5 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d5,by omega⟩⟩
  let s := (n.primeFactors.erase 3).erase 5
  have ha : ∀ p ∈ s, p%30=17 ∨ p%30=23 ∨ p%30=29 := by
    intro p hp
    obtain ⟨h5,hp⟩ := mem_erase.mp hp
    obtain ⟨h3,hp⟩ := mem_erase.mp hp
    exact ((hr p hp).resolve_left h3).resolve_left h5
  have hcut : 2*(j:ℚ) < 1/3+1/5+∑ p ∈ s, (1:ℚ)/p := by
    rw [← add_sum_erase _ _ hm3, ← add_sum_erase _ _ hm5] at hgt
    norm_num only [Nat.cast_ofNat] at hgt
    rw [add_assoc]
    exact hgt
  have hsize := h2 s j hj ha hcut
  have h1c := card_erase_add_one hm3
  have h2c : s.card + 1 = (n.primeFactors.erase 3).card := card_erase_add_one hm5
  exact h4 n j hn hnp ho hsq d3 r3 d5 r5 hmod hj (by omega) (h3 n j ho hsq hmod he) hr he hgt hg

end OMA.R_oeis_a191677_R1_H1_R2_H1_R1
