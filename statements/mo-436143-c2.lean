-- corrects: mo-436143
import Mathlib

/-!
L_infinity norm of signed sums of Fourier characters and discrepancy of Fourier matrices, https://mathoverflow.net/questions/436143
Credit: @pankajarm
This is a partial answer: two-sided bounds valid for every set of characters. Let G be a finite abelian group, S a
nonempty set of characters, and disc(S) the minimum over signings of the maximum over x ∈ G of |∑_{χ ∈ S} ±χ(x)|. Then
  √|S| ≤ disc(S) ≤ 2 √(|S| log(4|G|)).
So no S, random or structured, has discrepancy much smaller than √|S|, and disc(S) = √|S| up to a factor √log|G|.
The lower bound is orthogonality of characters (second moment over G); the upper bound is a random signing (exponential
moments and a union bound), which loses to the bound √(|S| log(|G|/|S|)) of Spencer's theorem only for large S.
The exact order of disc(S) for random S (whether the logarithmic factor is needed) is not covered.
-/

namespace OMA.S_mo_436143_c2

/-- The signed sum `∑_{χ ∈ S} f(χ) χ(x)` with signs `f(χ) ∈ {1, -1}`. -/
def signedSum {G : Type} [AddCommGroup G] (S : Finset (AddChar G ℂ))
    (f : AddChar G ℂ → ℤˣ) (x : G) : ℂ :=
  ∑ χ ∈ S, ((f χ : ℤ) : ℂ) * χ x

/-- The discrepancy of `S`: the least sup norm of a signed sum (over finite `G`, a minimum of maxima). -/
noncomputable def disc {G : Type} [AddCommGroup G] (S : Finset (AddChar G ℂ)) : ℝ :=
  ⨅ f : AddChar G ℂ → ℤˣ, ⨆ x : G, ‖signedSum S f x‖

theorem main : ∀ (G : Type) [AddCommGroup G] [Fintype G] (S : Finset (AddChar G ℂ)), S.Nonempty →
    Real.sqrt S.card ≤ disc S ∧
    disc S ≤ 2 * Real.sqrt (S.card * Real.log (4 * Fintype.card G)) := by sorry

end OMA.S_mo_436143_c2
