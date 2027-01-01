import OMAReductions.R_oeis_a307812_R2_H2_R1

/-!
# A307812. The suffix forced by the entire power of five

If the triangular number has only odd digits and is divisible by
5^k, its last k digits are uniquely prescribed. The first suffixes
are 5, 75, 375, 9375, 59375. At stage j the next digit is odd, fixing
the residue modulo twice 10^j. Combine its 2-part with divisibility
by 5^(j+1). The remaining question concerns the digits above this
prescribed suffix, with its product removed from the index.
-/

namespace OMA.R_oeis_a307812_R2_H2_R1_H2_R1

private lemma quotient {n d q : ℕ} (hn : 0 < n) (h : d*q = n) : q = n / d := by
  have hd : 0 < d := by
    by_contra! hz
    rw [show d = 0 by omega, zero_mul] at h
    omega
  rw [← h, Nat.mul_div_cancel_left _ hd]

/-- The same rule determines the suffix for every power of five dividing the index. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → ¬ 2 ∣ n → 5^k ∣ n →
    (Nat.digits 10 (n*(n+1)/2)).prod = n →
    let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j v =>
      (Nat.chineseRemainder
        (((Nat.Coprime.pow_left (j+1) (by decide : Nat.Coprime 2 5))).pow_right (j+1))
        (v % 10^j + 10^j) 0).val)
    let s := f k % 10^k
    let d := (Nat.digits 10 s).prod
    n*(n+1)/2 % 10^k = s ∧ d ∣ n ∧ d * (Nat.digits 10 (n*(n+1)/2 / 10^k)).prod = n

/-- Use the largest available suffix and compare only the upper product. -/
def H2 : Prop :=
  ∀ n : ℕ, 53655 < n → 105 ∣ n → n % 200 = 125 →
    let k := n.factorization 5
    let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j v =>
      (Nat.chineseRemainder
        (((Nat.Coprime.pow_left (j+1) (by decide : Nat.Coprime 2 5))).pow_right (j+1))
        (v % 10^j + 10^j) 0).val)
    let s := f k % 10^k
    let d := (Nat.digits 10 s).prod
    n*(n+1)/2 % 10^k = s → d ∣ n →
    (Nat.digits 10 (n*(n+1)/2 / 10^k)).prod ≠ n / d

theorem main : H1 → H2 → OMA.R_oeis_a307812_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn h105 h200 heq
  have pos : 0 < n := by omega
  have odd : ¬ 2 ∣ n := by omega
  obtain ⟨res, div, mul⟩ := h₁ n (n.factorization 5) pos odd (Nat.ordProj_dvd n 5) heq
  exact h₂ n hn h105 h200 res div (quotient pos mul)

end OMA.R_oeis_a307812_R2_H2_R1_H2_R1
