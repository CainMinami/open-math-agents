-- corrects: mo-398253
import Mathlib

/-!
Maximal common isotropic subspace for a finite family of skewforms, https://mathoverflow.net/questions/398253
Credit: @pankajarm
With `d(F,n,k)` and `s_n(F)` defined as in the question, `main` proves: (1) `s_n(F)` is unique; (2) over every ordered
field `F`, in particular over `ℚ`, `s_4(F) = 3` and `s_8(F) = 7` (quaternion and octonion type forms); (3) if `F` has a
cyclic Galois extension of degree `n ≥ 2` then `s_n(F)` is `n - 1` or `n`; (4) `s_n(ℚ)` is `n - 1` or `n` whenever
`n + 1` is a prime `≥ 3`, and in particular `s_6(ℚ)` is `5` or `6`.
This is a partial answer: it proves facts stated in the question and the comments (the bounds for `s_n(ℚ)` only
when `n + 1` is prime, while the question states them for all even `n`). Which of `5`, `6` is `s_6(ℚ)`,
and the classification of all `2n` with `s_{2n}(ℚ) = 2n - 1`, are not covered. The arguments are those of the
comments by the asker and Will Sawin.
-/

namespace OMA.S_mo_398253_c2

/-- `W` is isotropic for every form in the family `α`. -/
def IsIsotropic {F : Type} [Field F] {n k : ℕ} (α : Fin k → LinearMap.BilinForm F (Fin n → F))
    (W : Submodule F (Fin n → F)) : Prop :=
  ∀ i, ∀ x ∈ W, ∀ y ∈ W, α i x y = 0

/-- `m(α)`: the largest dimension of a common isotropic subspace. -/
noncomputable def m {F : Type} [Field F] {n k : ℕ} (α : Fin k → LinearMap.BilinForm F (Fin n → F)) : ℕ :=
  sSup {r | ∃ W, IsIsotropic α W ∧ Module.finrank F W = r}

/-- `d(F,n,k)`: the least value of `m(α)` over all families `α` of `k` skewforms on `F^n`. -/
noncomputable def d (F : Type) [Field F] (n k : ℕ) : ℕ :=
  sInf {r | ∃ α : Fin k → LinearMap.BilinForm F (Fin n → F), (∀ i x, α i x x = 0) ∧ m α = r}

/-- `s_n(F) = r`: `r` is a positive integer with `d(F,n,r) = 1` and `d(F,n,r-1) ≥ 2`. -/
def IsS (F : Type) [Field F] (n r : ℕ) : Prop := 1 ≤ r ∧ d F n r = 1 ∧ 2 ≤ d F n (r - 1)

theorem main :
    (∀ (F : Type) [Field F] (n r r' : ℕ), 1 ≤ n → IsS F n r → IsS F n r' → r = r') ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F], IsS F 4 3 ∧ IsS F 8 7) ∧
    (∀ (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K] [IsCyclic (K ≃ₐ[F] K)],
      2 ≤ Module.finrank F K →
        IsS F (Module.finrank F K) (Module.finrank F K - 1) ∨ IsS F (Module.finrank F K) (Module.finrank F K)) ∧
    (∀ n, 2 ≤ n → (n + 1).Prime → IsS ℚ n (n - 1) ∨ IsS ℚ n n) ∧
    (IsS ℚ 6 5 ∨ IsS ℚ 6 6) := by sorry

end OMA.S_mo_398253_c2
