import OMAReductions.R_oeis_a187808_R2_H2_R2

/-!
Refine H3 at n = 1000.
-/

namespace OMA.R_oeis_a187808_R2_H2_R2_H3_R1

open OMA.S_oeis_a187808

def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 1000 → n ∉ ({641, 711, 979} : Finset ℕ) →
    n ∉ ({507, 519, 573, 861, 879, 1809, 2129, 2391} : Finset ℕ) →
    let S := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2)
    let L := ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac)
    L.Nonempty → 2*L.card < S.card

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → n ∉ ({641, 711, 979} : Finset ℕ) →
    n ∉ ({507, 519, 573, 861, 879, 1809, 2129, 2391} : Finset ℕ) →
    let S := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2)
    let L := ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac)
    L.Nonempty → 2*L.card < S.card

theorem main : H1 → H2 → OMA.R_oeis_a187808_R2_H2_R2.H3 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187808_R2_H2_R2_H3_R1
