-- corrects: mo-337443-c2
import Mathlib

/-!
Surjective maps between power series rings (https://mathoverflow.net/questions/337443).

Given a complete Noetherian local ring `A` and a surjective `A`-algebra homomorphism
`f : A[[x_1, ..., x_n]] →ₐ[A] A[[t_1, ..., t_m]]`, we ask whether there exists a new system of
coordinates `y_1, ..., y_n` of `A[[x_1, ..., x_n]]` over `A` (modelled as `y_i = e (X i)` for an
`A`-algebra automorphism `e` of `A[[x_1, ..., x_n]]`) such that `f (y_i) = t_i` for `i < m` and
`f (y_i) = 0` for `i ≥ m`.

This edition corrects `mo-337443-c2`, which only established the failure of the claim when `f` is a
bare ring homomorphism (`n = 1`, `m = 0`) and the special case `n = m` for `A`-algebra
homomorphisms, leaving the general case of surjective `A`-algebra homomorphisms with arbitrary
`n` and `m` (in particular `n > m`) unresolved. Here `main` states the full theorem for all
`n, m : ℕ` (including that surjectivity forces `m ≤ n`).
-/

namespace OMA.S_mo_337443_c3

/-- Every surjective `A`-algebra homomorphism `A[[x_1, ..., x_n]] →ₐ[A] A[[t_1, ..., t_m]]` over a
complete Noetherian local ring `A` forces `m ≤ n` and admits an `A`-algebra automorphism `e` of
`A[[x_1, ..., x_n]]` mapping the first `m` variables to lifts of `t_1, ..., t_m` and the remaining
`n - m` variables into `ker f`. -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (n m : ℕ)
      (f : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin m) A),
      Function.Surjective f →
      m ≤ n ∧
      ∃ e : MvPowerSeries (Fin n) A ≃ₐ[A] MvPowerSeries (Fin n) A,
        ∀ i : Fin n, f (e (MvPowerSeries.X i)) =
          if h : i.val < m then MvPowerSeries.X ⟨i.val, h⟩ else 0 := by
  sorry

end OMA.S_mo_337443_c3
