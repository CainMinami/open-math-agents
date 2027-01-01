-- corrects: mo-343379
import Mathlib

/-!
Uniform bounded-indegree mappings, https://mathoverflow.net/questions/343379

Weak components identify the endpoints of every arrow and take equivalence
closure. For their number C and maximum size L we bound E[2^C], E[C]
and the lower tail of L, uniformly in the positive indegree bound.
Taking t twice the rounded-up binary logarithm gives a failure probability
at most 1/(n+1) for t L ≥ n.
-/

namespace OMA.S_mo_343379_c2
open Finset
noncomputable section
open Filter

def maps (n m : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter fun f => ∀ y, (univ.filter fun x => f x = y).card ≤ m

def components {n : ℕ} (f : Fin n → Fin n) : Setoid (Fin n) :=
  Relation.EqvGen.setoid (fun x y => f x = y)

open Classical in
def countC {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  Fintype.card (Quotient (components f))

open Classical in
def largest {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  univ.sup fun q : Quotient (components f) =>
    (univ.filter fun x => Quotient.mk (components f) x = q).card

def mean (n m : ℕ) (X : (Fin n → Fin n) → ℝ) : ℝ :=
  (∑ f ∈ maps n m, X f) / (maps n m).card

theorem main : (∀ n m : ℕ, 1 ≤ m →
    (maps n m).Nonempty ∧
    mean n m (fun f => (2 : ℝ) ^ countC f) ≤ (n : ℝ) + 1 ∧
    mean n m (fun f => countC f) ≤ (Nat.clog 2 (n+1) : ℝ) + 1 ∧
    ∀ t : ℕ, mean n m (fun f => if t * largest f < n then 1 else 0) ≤
      ((n : ℝ) + 1) / 2 ^ t) ∧
    ∀ m : ℕ → ℕ, (∀ n, 1 ≤ m n) →
      Tendsto (fun n => mean n (m n) (fun f =>
        if (2 * Nat.clog 2 (n+1)) * largest f < n then 1 else 0))
        atTop (nhds 0) := by sorry

end
end OMA.S_mo_343379_c2
