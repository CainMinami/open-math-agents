-- corrects: mo-438485
import Mathlib

/-!
# A symplectic obstruction to making a Morse function on `ℂP²` height-like
https://mathoverflow.net/questions/438485
Credit: @pankajarm

Partial answer, in the negative direction. Height-like: `h([z]) = g(|z_0|, |z_1|, |z_2|)`, with no
condition on `g` (a larger class than in the question). In the affine chart at a coordinate point
the Fubini-Study form at the origin is, up to a factor, `omega`. Let `Q(x) = Re(x_0² + x_1²)`.
(1) `Q` is real-linearly equivalent to the height-like model `|x_0|² - |x_1|²`, so it is
nondegenerate of index 2, the middle index of a Morse function with three critical points on `ℂP²`.
(2) If `f` has the expansion `c + Q(x) + o(|x|²)` at `[0:0:1]`, then `f ∘ Φ` is not height-like for
any map `Φ` of `ℂP²` that sends a coordinate point to `[0:0:1]` and there is differentiable in the
charts with derivative preserving `omega`, as every symplectomorphism of this kind is. (The critical
points of the question's height-like functions are the coordinate points, so `Φ` must send one of
them to the critical point `[0:0:1]` of `f`.)
Not covered: that a global Morse function with exactly three critical points and this expansion
exists, which a full negative answer needs; other dimensions.
-/

namespace OMA.S_mo_438485_c2

open Filter Topology Asymptotics

abbrev CP2 := Projectivization ℂ (Fin 3 → ℂ)

/-- The affine chart centred at the `i`-th coordinate point: the `i`-th coordinate is `1`. -/
noncomputable def chart (i : Fin 3) (x : Fin 2 → ℂ) : CP2 :=
  Projectivization.mk ℂ (i.insertNth (1 : ℂ) x : Fin 3 → ℂ)
    (by intro h; have h1 := congrFun h i; simp at h1)

def HeightLike (h : CP2 → ℝ) : Prop :=
  ∃ g : (Fin 3 → ℝ) → ℝ, ∀ (z : Fin 3 → ℂ) (hz : z ≠ 0),
    h (Projectivization.mk ℂ z hz) = g (fun j => ‖z j‖)

/-- The standard symplectic form on `ℂ²`. -/
def omega (v w : Fin 2 → ℂ) : ℝ := ∑ j, (starRingEnd ℂ (v j) * w j).im

def Q (x : Fin 2 → ℂ) : ℝ := ∑ j, (x j ^ 2).re

theorem main :
    (∃ L : (Fin 2 → ℂ) ≃ₗ[ℝ] (Fin 2 → ℂ), ∀ x, Q (L x) = ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) ∧
    ∀ (f : CP2 → ℝ) (c : ℝ),
      (fun x => f (chart 2 x) - (c + Q x)) =o[𝓝 0] (fun x => ‖x‖ ^ 2) →
      ∀ (Φ : CP2 → CP2) (i : Fin 3) (F : (Fin 2 → ℂ) → (Fin 2 → ℂ))
        (A : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)),
        (∀ᶠ x in 𝓝 0, Φ (chart i x) = chart 2 (F x)) →
        F 0 = 0 → HasFDerivAt F A 0 → (∀ v w, omega (A v) (A w) = omega v w) →
        ¬ HeightLike (f ∘ Φ) := by sorry

end OMA.S_mo_438485_c2
