-- corrects: mo-235697
import Mathlib

/-!
https://mathoverflow.net/questions/235697
We use the title's minimum enclosing ball objective and the pruning idea
in the comments. There are n black points and k other colours of n points
each (d = 100, k = 9, n = 50 in the example). Indices allow coincidences.
Compute the best black-centred feasible radius using k*n^2 distances.
Generate products of local lists directly, then score each candidate by
the ordinary minimum enclosing ball subroutine. The count measures calls
to that subroutine. Dense instances can still require exhaustive search.
-/

namespace OMA.S_mo_235697_c2

noncomputable section
open Finset
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d k n : ℕ} [NeZero k] [NeZero n]

def bound (b : Fin n → Point d) (p : Fin k → Fin n → Point d) : ℝ :=
  univ.inf' univ_nonempty fun a =>
    univ.sup' univ_nonempty fun i =>
      univ.inf' univ_nonempty fun j => dist (b a) (p i j)

def nearby (b : Fin n → Point d) (p : Fin k → Fin n → Point d)
    (a : Fin n) (i : Fin k) : Finset (Fin n) :=
  univ.filter fun j => dist (b a) (p i j) ≤ 2 * bound b p

abbrev Pick (k n : ℕ) := Fin n × (Fin k → Fin n)

def candidates (b : Fin n → Point d) (p : Fin k → Fin n → Point d) :
    Finset (Pick k n) :=
  univ.biUnion fun a => (Fintype.piFinset (nearby b p a)).image fun f => (a, f)

def radius (b : Fin n → Point d) (p : Fin k → Fin n → Point d)
    (x : Pick k n) (c : Point d) : ℝ :=
  max (dist (b x.1) c) (univ.sup' univ_nonempty fun i => dist (p i (x.2 i)) c)

def score (b : Fin n → Point d) (p : Fin k → Fin n → Point d)
    (x : Pick k n) : ℝ := ⨅ c, radius b p x c

theorem main : ∀ (b : Fin n → Point d) (p : Fin k → Fin n → Point d),
    (∀ x, ∃ c, radius b p x c = score b p x) ∧
    (candidates b p).Nonempty ∧
    (∀ x ∈ candidates b p, (∀ y ∈ candidates b p, score b p x ≤ score b p y) →
      ∃ c, ∀ y z, radius b p x c ≤ radius b p y z) ∧
    (candidates b p).card ≤ ∑ a, ∏ i, (nearby b p a i).card ∧
    (∀ m : ℕ, (∀ a i, (nearby b p a i).card ≤ m) →
      (candidates b p).card ≤ n * m ^ k ∧
      (m < n → (candidates b p).card < n ^ (k + 1))) := by sorry

end
end OMA.S_mo_235697_c2
