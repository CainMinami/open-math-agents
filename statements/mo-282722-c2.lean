-- corrects: mo-282722
import Mathlib

/-!
https://mathoverflow.net/questions/282722

We give a structural and quantitative answer. Each distinct relabelling of
the full projective symmetry group costs a factor in the index bound.
We work over Qbar. This captures even complex symmetries since the images
of three distinct algebraic points determine the fractional linear map
over Qbar. All roots of the degree-n homogenization are in the affine chart.
-/

namespace OMA.S_mo_282722_c2
open Polynomial
noncomputable section

abbrev K := AlgebraicClosure ℚ
abbrev P (p : ℚ[X]) := Equiv.Perm (p.rootSet K)

def symmetries (p : ℚ[X]) : Set (P p) :=
  {t | ∃ a b c d : K, a * d ≠ b * c ∧ ∀ x : p.rootSet K,
    c * x.val + d ≠ 0 ∧ (t x).val = (a * x.val + b) / (c * x.val + d)}

def relabel (p : ℚ[X]) (g : P p) : Set (P p) :=
  {t | g⁻¹ * t * g ∈ symmetries p}

instance splitFact (p : ℚ[X]) : Fact ((p.map (algebraMap ℚ K)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

theorem main : ∀ (f : ℤ[X]), 5 ≤ f.natDegree →
    let p := f.map (algebraMap ℤ ℚ)
    p.Separable →
    (∀ σ : p.Gal, relabel p (Gal.galActionHom p K σ) = symmetries p) ∧
    Nat.card (Set.range (relabel p)) * Nat.card p.Gal ≤ Nat.card (P p) := by
  sorry

end
end OMA.S_mo_282722_c2
