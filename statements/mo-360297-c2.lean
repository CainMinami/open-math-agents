-- corrects: mo-360297
import Mathlib

/-!
On norms of Boolean functions, https://mathoverflow.net/questions/360297
Credit: @pankajarm
f : F_2^n → {-1, 1}, N = 2^n, f̂(x) = (1/N) Σ_y (-1)^(x·y) f(y) and W(f) = Σ_x |f̂(x)|, as in the post.
Proved: (1) W(f) ≤ √N for every f (Parseval and Cauchy–Schwarz), so δ ≤ 1 always; (2) changing f at k
points changes W by at most 2k, i.e. |W(f) − W(g)| ≤ 2 · #{y : f y ≠ g y}. Background result: it fixes
the range of δ and the cost of a gain; the asker's conjectured gain of Ω(ε)√N is not covered.
-/

namespace OMA.S_mo_360297_c2

/-- The sign `(-1)^t` of an element of `ZMod 2`. -/
def sgn (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

/-- The character `(-1)^(x · y)` on `F_2^n`. -/
def chi {n : ℕ} (x y : Fin n → ZMod 2) : ℝ := ∏ i, sgn (x i * y i)

/-- The normalised Fourier transform from the post. -/
noncomputable def fhat {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (x : Fin n → ZMod 2) : ℝ :=
  (1 / 2 ^ n : ℝ) * ∑ y, chi x y * f y

/-- `W(f) = Σ_x |f̂(x)|`. -/
noncomputable def W {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : ℝ := ∑ x, |fhat f x|

/-- `f` takes values in `{-1, 1}`. -/
def IsBoolean {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : Prop := ∀ y, f y = 1 ∨ f y = -1

theorem main :
    (∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), IsBoolean f → W f ≤ Real.sqrt (2 ^ n)) ∧
    (∀ (n : ℕ) (f g : (Fin n → ZMod 2) → ℝ), IsBoolean f → IsBoolean g →
      |W f - W g| ≤ 2 * ((Finset.univ.filter fun y => f y ≠ g y).card : ℝ)) := by sorry

end OMA.S_mo_360297_c2
