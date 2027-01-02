-- corrects: mo-411889
import Mathlib

/-!
# Adjacent-Inversion Straightening Law for Hall–Littlewood Polynomials `R_λ(x; t)` in Arbitrary Rank `n` (MathOverflow 411889)

Source: https://mathoverflow.net/questions/411889
Credit: @yhay81

MathOverflow 411889 asks for the expansion coefficients `A^λ_μ(t)` expressing the Hall–Littlewood
sum
  `R_λ(x; t) = ∑_{w ∈ S_n} w · (x^λ ∏_{i < j} (x_i - t x_j) / (x_i - x_j))`
for a non-dominant weight `λ ∈ ℕ^n` in terms of dominant `R_μ(x; t)`.

The parent statement `mo-411889` hardcoded rank `n = 2`.

This corrected edition states the exact adjacent-inversion straightening law in ARBITRARY rank
`n ≥ 2`: for any field `F`, any pairwise distinct `x : Fin n → F` (`Function.Injective x`),
any `t : F` with `1 + t ≠ 0`, any weight `l : Fin n → ℕ`, and any adjacent indices `k, k + 1 < n`
with `a = l k < l (k + 1) = b`:
  `R x t l = t * R x t (l[k := b, k + 1 := a])`
    `- (1 - t ^ 2) * ∑ j ∈ Finset.range ((b - a) / 2),`
      `t ^ j * (if b - a = 2 * j + 2 then (1 + t)⁻¹ else 1) * R x t (l[k := b - 1 - j, k + 1 := a + 1 + j])`.
Repeated application of this straightening law eliminates every adjacent inversion and expresses
any `R_λ` as a `ℚ(t)`-linear combination of dominant `R_μ`.

Not covered: closed-form non-recursive formulas for `A^λ_μ(t)` when `n ≥ 3`, and the `t = 0`
Borel–Weil–Bott sign formula.
-/

namespace OMA.S_mo_411889_c2

/-- The Hall–Littlewood sum over `S_n` for an arbitrary weight `l : Fin n → ℕ`. -/
noncomputable def R {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (t : F) (l : Fin n → ℕ) : F :=
  ∑ w : Equiv.Perm (Fin n), (∏ i, x (w i) ^ l i) *
    ∏ i : Fin n, ∏ j : Fin n, if i < j then (x (w i) - t * x (w j)) / (x (w i) - x (w j)) else 1

/-- Update positions `k` and `k + 1` of a weight `l : Fin n → ℕ`. -/
def upd2 {n : ℕ} (l : Fin n → ℕ) (k : ℕ) (hk : k + 1 < n) (u v : ℕ) : Fin n → ℕ :=
  Function.update (Function.update l ⟨k, by omega⟩ u) ⟨k + 1, hk⟩ v

theorem main :
    ∀ {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (t : F),
      Function.Injective x → 1 + t ≠ 0 →
      ∀ (l : Fin n → ℕ) (k : ℕ) (hk : k + 1 < n),
        l ⟨k, by omega⟩ < l ⟨k + 1, hk⟩ →
        let a := l ⟨k, by omega⟩
        let b := l ⟨k + 1, hk⟩
        R x t l = t * R x t (upd2 l k hk b a) - (1 - t ^ 2) *
          ∑ j ∈ Finset.range ((b - a) / 2),
            t ^ j * (if b - a = 2 * j + 2 then (1 + t)⁻¹ else 1) *
              R x t (upd2 l k hk (b - 1 - j) (a + 1 + j)) := by
  sorry

end OMA.S_mo_411889_c2
