-- corrects: mo-229030
import Mathlib

/-!
# Faà di Bruno Formula in Composition Form `(*)` for All `n ≥ 1` (MathOverflow 229030)

Source: https://mathoverflow.net/questions/229030
Credit: @zarnab222-dev, @yhay81

MathOverflow 229030 presents the composition form `(*)` of Faà di Bruno's formula for smooth
functions `f, g : ℝ → ℝ` and all `n ≥ 1`:
  `(g ∘ f)^(n)(x) / n! = ∑_{1 ≤ r ≤ n} (g^(r)(f x) / r!) * ∑_{(n_1,...,n_r) ∈ comps n r} ∏_j (f^(n_j)(x) / n_j!)`
where `comps n r` is the set of compositions `(n_1, ..., n_r)` of `n` into `r` positive integer
parts.

The parent statement `mo-229030` hardcoded `n ∈ Finset.Icc 1 3` (`n = 1, 2, 3` only).

This corrected edition states formula `(*)` universally for ALL `n : ℕ` with `1 ≤ n`, all smooth
(`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) functions `f, g : ℝ → ℝ`, and all `x : ℝ`.

Not covered: the partition-multiplicity form `(**)` and Gevrey-class algebra closure.
-/

namespace OMA.S_mo_229030_c2

/-- The compositions of `n` into `r` positive parts. -/
def comps (n r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ => Finset.Icc 1 n).filter (fun c => ∑ j, c j = n)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ f g : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ∀ x : ℝ,
      iteratedDeriv n (g ∘ f) x / (Nat.factorial n : ℝ) =
        ∑ r ∈ Finset.Icc 1 n, iteratedDeriv r g (f x) / (Nat.factorial r : ℝ) *
          ∑ c ∈ comps n r, ∏ j, iteratedDeriv (c j) f x / (Nat.factorial (c j) : ℝ) := by
  sorry

end OMA.S_mo_229030_c2
