import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1

/-!
The even part prescribes a single fifth-power-free multiplier for
the divisor sum of the odd part. It is always nontrivial. In particular
the two divisor sums must have overlapping prime support.
-/

namespace OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

/-- Complete each prime exponent to the next multiple of five. -/
def H1 : Prop := ∀ A B r : ℕ, A ≠ 0 → B ≠ 0 → A*B = r^5 →
    let D := ∏ p ∈ A.primeFactors, p ^ ((5-A.factorization p%5)%5)
    (∃ s : ℕ, A*D = s^5) ∧ ∃ t : ℕ, B = D*t^5

/-- A nonempty power of two cannot supply a fifth power by itself. -/
def H2 : Prop := ∀ e s : ℕ, 0 < e → sigma 5 (2^e) ≠ s^5

/-- Only an odd argument and a fixed nontrivial multiplier remain. -/
def H3 : Prop := ∀ e m : ℕ, 0 < e → 1 < m → Odd m → (e = 1 → ¬ m.Prime) →
    let A := sigma 5 (2^e)
    let D := ∏ p ∈ A.primeFactors, p ^ ((5-A.factorization p%5)%5)
    1 < D → ∀ t : ℕ, sigma 5 m ≠ D*t^5

theorem main : H1 → H2 → H3 → OMA.R_oeis_a297844_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ n r hn he np nt h
  obtain ⟨e,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have ep : 0 < e := by
    by_contra! h0
    rw [show e = 0 by omega,pow_zero,one_mul] at he
    exact ho.not_two_dvd_nat he.two_dvd
  have mp : 1 < m := by
    by_contra! h0
    have hm : m = 1 := by rcases ho with ⟨i,hi⟩; omega
    exact np e (by rw [hm,mul_one])
  have hnp (h : e = 1) (hp : m.Prime) := nt m hp ho (by rw [h,pow_one])
  have hcop : (2^e).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_left e
  rw [← sigma_apply, isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  let A := sigma 5 (2^e)
  let D := ∏ p ∈ A.primeFactors, p ^ ((5-A.factorization p%5)%5)
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h₁ A (sigma 5 m) r (sigma_pos_iff.mpr (by positivity)).ne'
    (sigma_pos_iff.mpr (by omega)).ne' h
  have hD : 1 < D := by
    change A*D = s^5 at hs
    change sigma 5 m = D*t^5 at ht
    have hz : D ≠ 0 := by
      intro h0
      exact (sigma_pos_iff.mpr (by omega : 0 < m) : 0 < sigma 5 m).ne' (by rw [ht,h0,zero_mul])
    have hne : D ≠ 1 := by
      intro h1
      rw [h1,mul_one] at hs
      exact h₂ e s ep hs
    omega
  exact h₃ e m ep mp ho hnp hD t ht

end OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1
