-- corrects: mo-94657
import Mathlib

/-!
Weil Kostant Integrality Result as Stated by Brylinski, https://mathoverflow.net/questions/94657
Credit: @pankajarm
Partial answer, in Čech terms for one fixed cover `U`, with `Z(1) = 2πi ℤ` and locally constant cochains.
(1) The step the asker finds unclear: the class of a 2-cocycle `c` with values in `ℂ` comes from a cocycle with values in
`Z(1)` if and only if `exp c` is a coboundary with values in `ℂ*`. (2) The conclusion, for an open cover of a subset of a
real normed space: let `A i` be 1-forms on `U i` (potentials of the 2-form) and `f i j` functions with
`d(f i j) = A j - A i`. Then the class of `δf` comes from `Z(1)` if and only if there are transition functions `h i j` of a
line bundle with `dlog (h i j) = A j - A i`, that is, for which the `A i` are the local forms of a connection.
The existence of such `A`, `f`, general manifolds, and the passage to sheaf and de Rham cohomology are not covered.
-/

namespace OMA.S_mo_94657_c2
open Topology

/-- `f` is locally constant near every point of `s`. -/
def LocConstOn {M : Type} [TopologicalSpace M] (s : Set M) (f : M → ℂ) : Prop :=
  ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = f x

/-- Čech 2-cocycles of the cover `U` with locally constant complex values. -/
def IsCocycle {M ι : Type} [TopologicalSpace M] (U : ι → Set M) (c : ι → ι → ι → M → ℂ) : Prop :=
  (∀ i j k, LocConstOn (U i ∩ U j ∩ U k) (c i j k)) ∧
  ∀ i j k l, ∀ x ∈ U i ∩ U j ∩ U k ∩ U l, c j k l x - c i k l x + c i j l x - c i j k x = 0

/-- The class of `c` is the image of a class with coefficients in `Z(1) = 2πi ℤ`. -/
def ComesFromZ1 {M ι : Type} [TopologicalSpace M] (U : ι → Set M) (c : ι → ι → ι → M → ℂ) : Prop :=
  ∃ z : ι → ι → ι → M → ℂ, IsCocycle U z ∧
    (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ∃ m : ℤ, z i j k x = m * (2 * Real.pi * Complex.I)) ∧
    ∃ b : ι → ι → M → ℂ, (∀ i j, LocConstOn (U i ∩ U j) (b i j)) ∧
      ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, c i j k x - z i j k x = b j k x - b i k x + b i j x

/-- The image of `c` under `exp` is a coboundary with locally constant values in `ℂ*`. -/
def ExpIsCoboundary {M ι : Type} [TopologicalSpace M] (U : ι → Set M) (c : ι → ι → ι → M → ℂ) : Prop :=
  ∃ g : ι → ι → M → ℂ, (∀ i j, LocConstOn (U i ∩ U j) (g i j)) ∧ (∀ i j, ∀ x ∈ U i ∩ U j, g i j x ≠ 0) ∧
    ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, Complex.exp (c i j k x) = g j k x * (g i k x)⁻¹ * g i j x

theorem main :
    (∀ (M ι : Type) [TopologicalSpace M] (U : ι → Set M) (c : ι → ι → ι → M → ℂ), IsCocycle U c →
      (ComesFromZ1 U c ↔ ExpIsCoboundary U c)) ∧
    (∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : ι → Set E) (_ : ∀ i, IsOpen (U i))
      (A : ι → E → (E →L[ℝ] ℂ)) (f : ι → ι → E → ℂ)
      (_ : ∀ i j, ∀ x ∈ U i ∩ U j, HasFDerivAt (f i j) (A j x - A i x) x),
      ComesFromZ1 U (fun i j k x => f j k x - f i k x + f i j x) ↔
        ∃ h : ι → ι → E → ℂ, (∀ i j, ∀ x ∈ U i ∩ U j, h i j x ≠ 0) ∧
          (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, h i j x * h j k x = h i k x) ∧
          ∀ i j, ∀ x ∈ U i ∩ U j, HasFDerivAt (h i j) (h i j x • (A j x - A i x)) x) := by sorry

end OMA.S_mo_94657_c2
