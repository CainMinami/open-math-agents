-- corrects: mo-473403
import Mathlib

namespace OMA.S_mo_473403_c2

open Filter Real
open scoped Topology
noncomputable section

/-!
Why does hyperbolic geometry occur for Rademacher sums?
https://mathoverflow.net/questions/473403

Use the sign reversal involution on the probability space itself. Its twisted
expectation pairing need not be Lorentzian on all observables. We exhibit a
Lorentzian subspace containing the entire broken geodesic, with an explicit
orthonormal frame made from the successive independent signs. The MGF
parameter is absorbed into the coefficients.
-/

abbrev Cube (N : ℕ) := Fin N → Bool

def signAt {N : ℕ} (i : ℕ) (s : Cube N) : ℝ :=
  if h : i < N then (if s ⟨i,h⟩ then 1 else -1) else 0

def revSigns {N : ℕ} (s : Cube N) : Cube N := fun i => !(s i)

def mean {N : ℕ} (f : Cube N → ℝ) : ℝ :=
  (∑ s, f s) / (2 : ℝ)^N

def B {N : ℕ} (f g : Cube N → ℝ) : ℝ :=
  mean (fun s => f s * g (revSigns s))

def point (a : ℕ → ℝ) (n : ℕ) {N : ℕ} (s : Cube N) : ℝ :=
  exp (∑ i ∈ Finset.range n, a i * signAt i s)

def axis (a : ℕ → ℝ) (i : ℕ) {N : ℕ} (s : Cube N) : ℝ :=
  point a i s * signAt i s

def frame (a : ℕ → ℝ) {N : ℕ} (t : ℝ) (x : Fin N → ℝ) (s : Cube N) : ℝ :=
  t + ∑ i : Fin N, x i * axis a i s

def arc (a : ℕ → ℝ) (i : ℕ) (u : ℝ) {N : ℕ} (s : Cube N) : ℝ :=
  point a i s * exp (u * signAt i s)

def moment (a : ℕ → ℝ) (n : ℕ) : ℝ := mean (N := n) (point a n)

/-- Sign reversal makes the constant and the predictable multiples of the
fresh signs into a Minkowski frame. Exponential tilting by any amount in
the next sign traces a unit-speed hyperboloid geodesic in this frame,
normal to the whole past. Its time projection is ordinary expectation.
The construction works at every finite horizon even without summability. -/
theorem main :
    ∀ a : ℕ → ℝ,
    (∀ N : ℕ,
      (∀ t u : ℝ, ∀ x y : Fin N → ℝ,
        B (frame a t x) (frame a u y) = t*u - ∑ i, x i * y i) ∧
      (∀ n ≤ N, B (N := N) (point a n) (point a n) = 1 ∧
        B (N := N) (point a n) (fun _ => 1) = moment a n ∧ 0 < moment a n) ∧
      (∀ i < N,
        (∀ f : Cube N → ℝ, (∀ s t, (∀ j : Fin N, j.val < i → s j = t j) → f s = f t) →
          B f (axis a i) = 0) ∧
        (∀ u v : ℝ, B (N := N) (arc a i u) (arc a i v) = cosh (u-v)) ∧
        (∀ u : ℝ, ∀ s : Cube N,
          arc a i u s = cosh u * point a i s + sinh u * axis a i s) ∧
        (∀ s : Cube N, point a (i+1) s = arc a i (a i) s))) ∧
    (Summable (fun i => (a i)^2) →
      ∃ r : ℝ, 0 ≤ r ∧ Tendsto (moment a) atTop (𝓝 (cosh r))) := by sorry

end
end OMA.S_mo_473403_c2
