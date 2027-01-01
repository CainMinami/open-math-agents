-- corrects: mo-236562
import Mathlib

/-!
https://mathoverflow.net/questions/236562
Use global base coordinates on the graph. Its induced volume has density
sqrt(1 + ‖∇f‖²). The full graph cannot be normalized in positive dimension.
We also compare two complete planar examples selecting just one global minimum.
A null basin has zero fraction in every window of finite positive volume,
whereas a full basin gives the indeterminate infinity over infinity globally.
-/
namespace OMA.S_mo_236562_c2

open MeasureTheory Filter Topology

noncomputable def graphVol {E : Type} [NormedAddCommGroup E]
    [MeasureSpace E] (g : E → E) (s : Set E) : ENNReal :=
  ∫⁻ x in s, ENNReal.ofReal (Real.sqrt (1 + ‖g x‖ ^ 2))

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def basin (F : ℝ → Plane → Plane) (C : Set Plane) : Set Plane :=
  {x | ∃ c ∈ C, Tendsto (fun t => F t x) atTop (𝓝 c)}

def model (f : Plane → ℝ) (g : Plane → Plane) (F : ℝ → Plane → Plane) : Prop :=
  ContDiff ℝ ⊤ f ∧ (∀ x, 0 < f x ∧ f 0 ≤ f x) ∧
  (∀ x, HasGradientAt f (g x) x) ∧ g 0 = 0 ∧
  (∀ x, F 0 x = x) ∧ (∀ s t x, F (s+t) x = F s (F t x)) ∧
  (∀ t x, HasDerivAt (fun u => F u x) (-g (F t x)) t)

theorem main :
    (∀ (d : ℕ) [NeZero d] (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      graphVol g Set.univ = ⊤) ∧
    (∃ f g F, model f g F ∧ basin F {0} = {x | x 1 = 0} ∧
      graphVol g (basin F {0}) = 0) ∧
    (∃ f g F, model f g F ∧ basin F {0} = Set.univ ∧
      graphVol g (basin F {0}) = ⊤) := by sorry

end OMA.S_mo_236562_c2
