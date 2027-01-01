-- corrects: mo-145841
import Mathlib

/-!
# Multifractal Analysis and Dimension Spectrum of Unions
https://mathoverflow.net/questions/145841

In the Birkhoff-average version, even on one compact connected rectangle
with a common continuous map and continuous observables, the numerical
Hausdorff spectrum does not determine the dimension of the positive union.
Both observables attain average one. Empty levels have dimension zero in Mathlib.
-/
namespace OMA.S_mo_145841_c2

open Set Filter Topology

def box : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

def level (T : ℝ × ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) (a : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ box | Tendsto (fun n : ℕ => birkhoffAverage ℝ T f n p) atTop (𝓝 a)}

theorem main : ∃ (T : ℝ × ℝ → ℝ × ℝ) (f g : ℝ × ℝ → ℝ),
    Continuous T ∧ MapsTo T box box ∧ (∃ p ∈ box, T p ≠ p) ∧
    Continuous f ∧ Continuous g ∧
    (level T f 1).Nonempty ∧ (level T g 1).Nonempty ∧
    (∀ a : ℝ, dimH (level T f a) = dimH (level T g a)) ∧
    dimH (⋃ (a : ℝ) (_ : 0 < a), level T f a) = 1 ∧
    dimH (⋃ (a : ℝ) (_ : 0 < a), level T g a) = 0 := by sorry

end OMA.S_mo_145841_c2
