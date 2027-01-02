-- corrects: mo-337620
import Mathlib

/-!
Del Pezzo surfaces and Picard--Lefschetz theory, https://mathoverflow.net/questions/337620
Credit: @pankajarm
The Picard lattice of the plane blown up in n points is modelled as pairs (d, a), standing for
d H + sum a_i E_i, with form d d' - sum a_i a_i' and canonical class K = -3 H + sum E_i.
Proved, for every n: if e is a (-1)-class (e.e = -1, e.K = -1), then the map x + (x.e) e is not injective,
and the honest reflection x + 2 (x.e) e does not fix K. If r is a root (r.r = -2, r.K = 0), then x + (x.r) r is an
involution, preserves the form, fixes K and permutes the (-1)-classes. If e, e' are disjoint (-1)-classes, then
e - e' is a root and its map exchanges e and e'.
This is a partial answer: at the level of the lattice, the vanishing cycle has to be a root such as a difference
of two disjoint (-1)-curves, not a (-1)-curve. The existence of Lefschetz pencils with a given root as vanishing
cycle is geometry and is not covered.
-/

namespace OMA.S_mo_337620_c2

abbrev Pic (n : ℕ) := ℤ × (Fin n → ℤ)

/-- The intersection form of the plane blown up in `n` points. -/
def dot {n : ℕ} (x y : Pic n) : ℤ := x.1 * y.1 - ∑ i, x.2 i * y.2 i

/-- The canonical class. -/
def K (n : ℕ) : Pic n := (-3, fun _ => 1)

/-- The Picard--Lefschetz map of the class `d`. -/
def T {n : ℕ} (d x : Pic n) : Pic n := x + dot x d • d

def IsLine {n : ℕ} (e : Pic n) : Prop := dot e e = -1 ∧ dot e (K n) = -1

def IsRoot {n : ℕ} (r : Pic n) : Prop := dot r r = -2 ∧ dot r (K n) = 0

theorem main : ∀ n : ℕ,
    (∀ e : Pic n, IsLine e →
      ¬ Function.Injective (T e) ∧ K n + (2 * dot (K n) e) • e ≠ K n) ∧
    (∀ r : Pic n, IsRoot r →
      Function.Involutive (T r) ∧ (∀ x y, dot (T r x) (T r y) = dot x y) ∧
      T r (K n) = K n ∧ Set.BijOn (T r) {e | IsLine e} {e | IsLine e}) ∧
    (∀ e e' : Pic n, IsLine e → IsLine e' → dot e e' = 0 →
      IsRoot (e - e') ∧ T (e - e') e = e' ∧ T (e - e') e' = e) := by sorry

end OMA.S_mo_337620_c2
