-- corrects: mo-510737
import Mathlib

/-!
Can this twisted 2D discrete Fourier convolution be computed efficiently?,
https://mathoverflow.net/questions/510737
Credit: @pankajarm
Arrays are indexed by ZMod n; e(x) = exp(2πi x/n) is `ZMod.stdAddChar`; the twist ω^(ja) is e(c·j·a) with
c a unit of ZMod n (ω = e(c) a primitive n-th root), d = c⁻¹; F is the Fourier transform in the second index.
Proved, for every such ω and Z = twisted c X Y: with the index maps O, L, R below, O(Z) = L(X) · R(Y),
and O, L, R are bijections. So the twisted convolution and n × n complex matrix multiplication reduce to each
other through these maps, as user45564 remarked. Construction only: no operation counts are formalized, and
the running time of matrix multiplication (hence of the question) is not covered.
-/

namespace OMA.S_mo_510737_c2

open scoped BigOperators

/-- Fourier transform `F u r = Σ_j e(j r) u j`. -/
noncomputable def F {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (r : ZMod n) : ℂ :=
  ∑ j, (ZMod.stdAddChar (j * r) : ℂ) * u j

/-- The question's twisted convolution, with twist `e(c j a)`. -/
noncomputable def twisted {n : ℕ} [NeZero n] (c : ZMod n) (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  fun a b => ∑ i, ∑ j, (ZMod.stdAddChar (j * (c * a)) : ℂ) * X i j * Y (a - i) (b - j)

/-- Reindexed transform of the first input. -/
noncomputable def L {n : ℕ} [NeZero n] (d : ZMod n) (X : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ := fun α t => F (X (d * α - t)) α

/-- Reindexed transform of the second input. -/
noncomputable def R {n : ℕ} [NeZero n] (d : ZMod n) (Y : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ := fun t β => F (Y (t - d * β)) β

/-- Reindexed transform of the output. -/
noncomputable def O {n : ℕ} [NeZero n] (d : ZMod n) (Z : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ := fun α β => F (Z (d * (α - β))) β

theorem main : ∀ (n : ℕ) [NeZero n] (c d : ZMod n), c * d = 1 →
    (∀ X Y : Matrix (ZMod n) (ZMod n) ℂ, O d (twisted c X Y) = L d X * R d Y) ∧
    Function.Bijective (O (n := n) d) ∧ Function.Bijective (L (n := n) d) ∧
    Function.Bijective (R (n := n) d) := by sorry

end OMA.S_mo_510737_c2
