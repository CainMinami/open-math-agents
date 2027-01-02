import OMAReductions.R_oeis_a287299_R1_H2_R1_H2_R1

/- The bottom region uses exact finite certificates; the middle region has two difficult
residue classes and a shared certificate for the rest. The top region admits coarse prime estimates. -/

namespace OMA.R_oeis_a287299_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 5000 < n → n % 4 = 1 → n < 125225135033 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p =>
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    (if n ≤ 2000000 then 0 else 1 + B.card / Nat.log 2 n) < C.card

def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 125225135033 ≤ n → n < 540745792529 → (n % 36 = 1 ∨ n % 36 = 17) →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p =>
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    1 + B.card / Nat.log 2 n < C.card

def H3 : Prop := by
  classical
  exact ∀ n : ℕ, 125225135033 ≤ n → n < 540745792529 → n % 4 = 1 → n % 36 ≠ 1 → n % 36 ≠ 17 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p =>
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    1 + B.card / Nat.log 2 n < C.card

def H4 : Prop := by
  classical
  exact ∀ n : ℕ, 540745792529 ≤ n → n ≤ 4096000768000048000003 → n % 4 = 1 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p =>
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    1 + B.card / Nat.log 2 n < C.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a287299_R1_H2_R1_H2_R1.H1 := by
  classical
  intro small hard easy upper n hn hm hu
  by_cases low : n < 125225135033
  · exact small n hn hm low
  let B := (Finset.range n).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
  let C := B.filter fun p =>
    ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
  change (if n ≤ 2000000 then 0 else 1 + B.card / Nat.log 2 n) < C.card
  rw [if_neg (by omega : ¬ n ≤ 2000000)]
  by_cases mid : n < 540745792529
  · by_cases lane : n % 36 = 1 ∨ n % 36 = 17
    · exact hard n (by omega) mid lane
    · exact easy n (by omega) mid hm (by omega) (by omega)
  exact upper n (by omega) hu hm

end OMA.R_oeis_a287299_R1_H2_R1_H2_R1_H1_R1
