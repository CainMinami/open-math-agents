-- corrects: mo-402045
import Mathlib

/-!
MathOverflow 402045. The regular representation splits into constants and
the zero-sum subspace. The total group sum acts by the group order on the
first summand and by zero on the second. Thus the quotient's regular
spectrum is exactly the spectrum on zero-sum functions, in coordinates.
We include 0 in the supremum to handle the trivial group.
-/
namespace OMA.S_mo_402045_c2

variable {G : Type} [Group G] [Fintype G] {n : ℕ}

noncomputable def radius (g : Fin n → G) (w : Fin n → ℝ) : ℝ :=
  sSup (insert 0 {r | ∃ (z : ℂ) (f : G → ℂ), f ≠ 0 ∧ ∑ x, f x = 0 ∧
    (∀ x, ∑ i, (w i : ℂ) * f (x * g i) = z * f x) ∧ r = ‖z‖})

noncomputable def weighted (G : Type) [Group G] [Fintype G] (n : ℕ) : ℝ :=
  sInf {r | ∃ (g : Fin n → G) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧
    ∑ i, w i = 1 ∧ r = radius g w}

noncomputable def equalWt (G : Type) [Group G] [Fintype G] (n : ℕ) : ℝ :=
  sInf (Set.range fun g : Fin n → G => radius g (fun _ => (n : ℝ)⁻¹))

def Estimate (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ n : ℕ, Fintype.card G < 2 ^ n →
    weighted G n ≤ equalWt G n ∧
    equalWt G n ≤ 1 - 1 / (2 * (n : ℝ)) ^ Fintype.card G

/-- Logarithmic support suffices for an explicit spectral gap. -/
theorem main : (∀ m : ℕ, Estimate (Equiv.Perm (Fin m)) ∧
    Estimate (alternatingGroup (Fin m))) ∧
    (∀ (H : Type) [Group H] [Fintype H], Estimate H) := by sorry

end OMA.S_mo_402045_c2
