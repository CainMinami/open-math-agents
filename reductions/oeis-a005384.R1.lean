import OMAStatements.S_oeis_a005384

/-!
# Diagonal Reduction (`m = n`) and Prefix Discharge (`1 ≤ n ≤ 5`) for Sophie Germain Polynomials (oeis-a005384)

On the diagonal `m = n`, `∑ k ∈ Icc n n, a k * b^(n - k) = a n`, so `{b | a n < b ∧ (a n).Prime}.Infinite`
holds whenever `(a n).Prime`; evaluating `a 1..5 = [2, 3, 5, 11, 23]` discharges `m = n` for `1 ≤ n ≤ 5`
and reduces `oeis-a005384` to `(∀ n ≥ 6, (a n).Prime)` together with off-diagonal `m < n`.
-/

namespace OMA.R_oeis_a005384_R1

open OMA.S_oeis_a005384

/-- Diagonal infinitude whenever `(a n).Prime` and unconditional evaluation of `(a n).Prime` for `1 ≤ n ≤ 5`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 5 → (a n).Prime) ∧
  ∀ n : ℕ, (a n).Prime →
    {b : ℕ | a n < b ∧ (∑ k ∈ Finset.Icc n n, a k * b ^ (n - k)).Prime}.Infinite

/-- Primality of `a n` for `6 ≤ n` together with off-diagonal (`0 < m < n`) polynomial prime infinitude. -/
def H2 : Prop :=
  (∀ n : ℕ, 6 ≤ n → (a n).Prime) ∧
  ∀ m n : ℕ, 0 < m → m < n →
    {b : ℕ | a n < b ∧ (∑ k ∈ Finset.Icc m n, a k * b ^ (n - k)).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005384.main := by
  rintro ⟨ha5, hdiag⟩ ⟨ha6, hoff⟩ m n hm0 hmn
  by_cases heq : m = n
  · subst heq
    by_cases hle : m ≤ 5
    · exact hdiag m (ha5 m hm0 hle)
    · exact hdiag m (ha6 m (by omega))
  · exact hoff m n hm0 (by omega)

end OMA.R_oeis_a005384_R1
