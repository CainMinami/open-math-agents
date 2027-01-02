-- corrects: mo-238078
import Mathlib

/-!
Choice of digits for extensions of ℚ_p, https://mathoverflow.net/questions/238078
Credit: @pankajarm
Partial answer: what exactly works in the digit set proposed in the question. Let R be a commutative ring in which p is
not a zero divisor and no nonzero element is divisible by every pⁿ, and let `B` be a family in R whose images form an
𝔽_p-basis of R/pR. The digits are the finite combinations of `B` with coefficients in {0, ..., p-1}. `main` proves: they
represent R/pR; each x in R has exactly one expansion ∑ s_k p^k; this expansion is eventually constant if and only if
(p-1)x lies in the ℤ-span of `B`; so sums of two digits always are, and products of two digits always are if and only if
(p-1)B_iB_j lies in the ℤ-span for all i, j. No standard choice of `B` is proposed.
-/

namespace OMA.S_mo_238078_c2

/-- The images of the `B i` form an `𝔽_p`-basis of `R/pR`: they span it, and a combination with integer coefficients
vanishes mod `p` only if all coefficients do. -/
def IsBasisModP {R ι : Type} [CommRing R] (p : ℕ) (B : ι → R) : Prop :=
  (∀ x : R, ∃ m : ι →₀ ℤ, (p : R) ∣ x - Finsupp.linearCombination ℤ B m) ∧
    ∀ m : ι →₀ ℤ, (p : R) ∣ Finsupp.linearCombination ℤ B m → ∀ i, (p : ℤ) ∣ m i

/-- The digits: finite combinations of the `B i` with coefficients in `{0, ..., p - 1}`. -/
def Digits {R ι : Type} [CommRing R] (p : ℕ) (B : ι → R) : Set R :=
  {x | ∃ m : ι →₀ ℤ, (∀ i, 0 ≤ m i ∧ m i < p) ∧ x = Finsupp.linearCombination ℤ B m}

/-- `x = ∑ s_k p^k` with all `s_k` digits, the sum being `p`-adic. -/
def IsExpansion {R ι : Type} [CommRing R] (p : ℕ) (B : ι → R) (x : R) (s : ℕ → R) : Prop :=
  (∀ k, s k ∈ Digits p B) ∧ ∀ n, (p : R) ^ n ∣ x - ∑ k ∈ Finset.range n, s k * (p : R) ^ k

/-- `x` has an eventually constant expansion. -/
def EventuallyConstant {R ι : Type} [CommRing R] (p : ℕ) (B : ι → R) (x : R) : Prop :=
  ∃ s, IsExpansion p B x s ∧ ∃ N, ∀ n ≥ N, s n = s N

theorem main : ∀ (p : ℕ), p.Prime → ∀ (R ι : Type) [CommRing R] (B : ι → R),
    (∀ x : R, (p : R) * x = 0 → x = 0) → (∀ x : R, (∀ n : ℕ, (p : R) ^ n ∣ x) → x = 0) → IsBasisModP p B →
    (0 ∈ Digits p B ∧ ∀ x : R, ∃! s, s ∈ Digits p B ∧ (p : R) ∣ x - s) ∧
    (∀ x : R, ∃! s, IsExpansion p B x s) ∧
    (∀ x : R, EventuallyConstant p B x ↔ ((p : R) - 1) * x ∈ Submodule.span ℤ (Set.range B)) ∧
    (∀ a ∈ Digits p B, ∀ b ∈ Digits p B, EventuallyConstant p B (a + b)) ∧
    ((∀ a ∈ Digits p B, ∀ b ∈ Digits p B, EventuallyConstant p B (a * b)) ↔
      ∀ i j, ((p : R) - 1) * (B i * B j) ∈ Submodule.span ℤ (Set.range B)) := by sorry

end OMA.S_mo_238078_c2
