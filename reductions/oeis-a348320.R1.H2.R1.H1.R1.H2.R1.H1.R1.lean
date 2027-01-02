import OMAReductions.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a348320
namespace OMA.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-- Any palindromic number admits an exact head-tail test at
every width up to its length. -/
def H1 : Prop :=
  ∀ m k s : ℕ, (Nat.digits 10 m).length = s+k → IsPal m →
    m/10^s = Nat.ofDigits 10 (Nat.digitsAppend 10 k (m%10^k)).reverse

/-- Bounds for the middle length and a divisibility test for its parity. -/
def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 5 ≤ k → IsPal (n^k) →
    ∃ t : ℕ, 0 < t ∧ t ≤ k ∧ (Nat.digits 10 (n^k)).length = (k+t)+k ∧
      (Odd t ∨ 11 ∣ n)

/-- Cancel the entire common factor of the base and ten before
computing either decimal block. -/
def H3 : Prop :=
  ∀ n k t : ℕ,
    let g := n.gcd 10
    let a := n/g
    let b := 10/g
    n^k/10^(k+t) = a^k/(b^k*10^t) ∧
    n^k%10^k = g^k*(a^k%b^k)

/-- The remaining obstruction only tests the two end blocks.
The middle t digits are unrestricted. -/
def H4 : Prop :=
  ∀ n ∈ Finset.Ioc (150:ℕ) 300, ∀ k : ℕ, 5 ≤ k →
    let g := n.gcd 10
    let a := n/g
    let b := 10/g
    let r := g^k*(a^k%b^k)
    ∀ t ∈ Finset.Icc 1 k, (Odd t ∨ 11 ∣ n) →
      let h := a^k/(b^k*10^t)
      10^(k-1) ≤ h → h < 10^k →
      h ≠ Nat.ofDigits 10 (Nat.digitsAppend 10 k r).reverse

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro ends middle cancel test n k hl hi _ _ hk pal
  obtain ⟨t,tp,tk,len,par⟩ := middle n k hl hi hk pal
  have eq := ends _ _ _ len pal
  have low : 10^(k-1) ≤ n^k/10^(k+t) := by
    rw [Nat.le_div_iff_mul_le (by positivity),←pow_add]
    exact (Nat.lt_digits_length_iff (by decide : 1<10) _).mp (by omega)
  have up : n^k/10^(k+t) < 10^k := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
    exact (Nat.digits_length_le_iff (by decide : 1<10) _).mp (by omega)
  obtain ⟨q,r⟩ := cancel n k t
  rw [q] at low up eq
  rw [r] at eq
  exact test n (Finset.mem_Ioc.mpr ⟨hl,hi⟩) k hk t
    (Finset.mem_Icc.mpr ⟨tp,tk⟩) par low up eq

end OMA.R_oeis_a348320_R1_H2_R1_H1_R1_H2_R1_H1_R1

