-- corrects: mo-337443
import Mathlib

/-!
Surjective maps between power series rings, https://mathoverflow.net/questions/337443
Credit: @pankajarm
A change of coordinates of `A[[x_1, ..., x_n]]` is modelled as an `A`-algebra automorphism `e`, with `y_i = e x_i`.
`main` proves: (1) for surjective ring homomorphisms that need not be `A`-linear the answer is no, already for `n = 1`,
`m = 0`: there are a complete noetherian local ring `A` (the proof uses `A = ℚ[ε]`, `ε^2 = 0`) and a surjective ring
homomorphism `f : A[[x]] → A` such that no coordinate `y` has `f y = 0`. (2) For a surjective `A`-algebra homomorphism and
`n = m` the answer is yes over every noetherian commutative ring: `f` is then an automorphism, coordinates with
`f y_i = t_i` exist, and each `y_i` is the only element sent to `t_i`.
This is a partial answer: it confirms that `A`-linearity, asked about in the comment of YCor, is needed; the case of
`A`-algebra homomorphisms with `n > m`, for which Wille Liu sketches an argument in the comments, is not covered.
-/

namespace OMA.S_mo_337443_c2

theorem main :
    (∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (_ : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
      (f : MvPowerSeries (Fin 1) A →+* MvPowerSeries (Fin 0) A), Function.Surjective f ∧
      ¬ ∃ e : MvPowerSeries (Fin 1) A ≃ₐ[A] MvPowerSeries (Fin 1) A, f (e (MvPowerSeries.X 0)) = 0) ∧
    (∀ (A : Type) [CommRing A] [IsNoetherianRing A] (n : ℕ)
      (f : MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin n) A), Function.Surjective f →
      ∃ e : MvPowerSeries (Fin n) A ≃ₐ[A] MvPowerSeries (Fin n) A,
        ∀ i, f (e (MvPowerSeries.X i)) = MvPowerSeries.X i ∧
          ∀ y, f y = MvPowerSeries.X i → y = e (MvPowerSeries.X i)) := by sorry

end OMA.S_mo_337443_c2
