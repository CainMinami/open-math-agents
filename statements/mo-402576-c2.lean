-- corrects: mo-402576
import Mathlib

/-!
The path question in https://mathoverflow.net/questions/402576 asks for a
bound in terms of properties of f and r, without prescribing the invariant.
Here we count pieces of the path on which every projection onto a vector
from the negative set to the positive set moves in a common direction.
This counts ordinary sign changes, ignoring zeros, with no amplitude cutoff.
The condition on every compact interval allows unbounded paths.
-/

namespace OMA.S_mo_402576_c2

open MeasureTheory Set

abbrev Plane := ℝ × ℝ

noncomputable def weight (x t : Plane) : ℝ :=
  Real.exp (-((x.1 - t.1)^2 + (x.2 - t.2)^2))

noncomputable def heat (f : Plane → ℝ) (r : ℝ → Plane) (u : ℝ) : ℝ :=
  ∫ t, f t * weight (r u) t

def forward (f : Plane → ℝ) (x y : Plane) : Prop :=
  ∀ p q : Plane, 0 < f p → f q < 0 →
    0 ≤ (y.1 - x.1) * (p.1 - q.1) + (y.2 - x.2) * (p.2 - q.2)

def pieces (f : Plane → ℝ) (r : ℝ → Plane) : ℕ → ℝ → ℝ → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c ∈ Icc a b,
      ((∀ u ∈ Icc a c, ∀ v ∈ Icc a c, u ≤ v → forward f (r u) (r v)) ∨
       (∀ u ∈ Icc a c, ∀ v ∈ Icc a c, u ≤ v → forward f (r v) (r u))) ∧
      pieces f r k c b

def alternates (g : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ u : ℕ → ℝ, StrictMono u ∧ ∀ i < n, g (u i) * g (u (i+1)) < 0

theorem main :
    ∀ (f : Plane → ℝ) (r : ℝ → Plane) (k : ℕ),
      Continuous r →
      (∀ u, Integrable (fun t => f t * weight (r u) t)) →
      (∀ a b : ℝ, a ≤ b → pieces f r k a b) →
      ∀ n, alternates (heat f r) n → n ≤ k := by sorry

end OMA.S_mo_402576_c2
