-- corrects: mo-178694
import Mathlib

/-!
# Mean minimum occupancy at refill epochs

Source: https://mathoverflow.net/questions/178694
Credit: @davidNbreslauer

There are N+1 urns of capacity C and B≤NC balls. A state records the urn sizes
without labels. At the start of an epoch the urn of minimum size x receives balls
until it has size C. The B−C balls remaining in the other urns form a uniformly
chosen subset of their original B−x balls. Sampling from all balls and ignoring
draws already inside the recipient gives the same law at the refill epochs. Equal
minima give the same transition law after forgetting urn labels.

The observable is the minimum after a refill, when the new recipient is selected.
For C≤B and C>0, its steady-state mean is the expectation under the unique
stationary probability. For the epoch kernel K and all-ones matrix J,
the stationary row is the all-ones row times (I - K + J)⁻¹. Thus the answer
is a finite expression in N, C and B. If B < C a refill cannot finish.
-/

namespace OMA.S_mo_178694_c2.UrnMix

open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def step (K : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ := ∑ y, K x y*f y

def prob (v : V → ℝ) : Prop := (∀x,0≤v x) ∧ ∑x,v x = 1

def stationary (K : V → V → ℝ) (v : V → ℝ) : Prop :=
  prob v ∧ ∀ y, ∑x,v x*K x y = v y

def power (K : V → V → ℝ) (n : ℕ) (x y : V) : ℝ :=
  (step K)^[n] (fun z => if z=y then 1 else 0) x

end OMA.S_mo_178694_c2.UrnMix

namespace OMA.S_mo_178694_c2

open Multiset
open scoped BigOperators

/-- All unlabeled configurations of a specified number of capacity-C urns. -/
def configurations : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, _ => {0}
  | n+1, C => (Finset.range (C+1)).biUnion (fun a => (configurations n C).image (a ::ₘ ·))

def states (N C B : ℕ) : Finset (Multiset ℕ) :=
  (configurations (N+1) C).filter (fun s => s.sum=B)

abbrev State (N C B : ℕ) := ↥(states N C B)

/-- Count labeled choices of surviving donor balls. For a donor of size a,
keeping j of its balls contributes exactly a.choose j choices. The resulting
urn sizes are observed without labels. -/
def ways : List ℕ → Multiset ℕ → ℕ
  | [], k => if k=0 then 1 else 0
  | a::as_, k => ∑ j ∈ Finset.range (a+1),
      if j∈k then a.choose j * ways as_ (k.erase j) else 0

def donors (s : Multiset ℕ) : List ℕ := (s.sort (· ≤ ·)).tail

def minimum (s : Multiset ℕ) : ℕ := (s.sort (· ≤ ·)).headD 0

/-- The recipient contributes a full urn. The other urns contain precisely B−C
survivors. Each set of survivors is equally likely under sampling without replacement. -/
def weight {N C B : ℕ} (s t : State N C B) : ℕ :=
  if C ∈ t.val then ways (donors s.val) (t.val.erase C) else 0

def total {N C B : ℕ} (s : State N C B) : ℕ := ∑ t : State N C B, weight s t

/-- One epoch, with probabilities obtained by counting equiprobable labeled survivor sets. -/
noncomputable def kernel {N C B : ℕ} (s t : State N C B) : ℝ := (weight s t : ℝ) / total s

/-- The full urns, one urn holding the remainder, and the remaining empty urns. -/
def packed (N C B : ℕ) : Multiset ℕ :=
  replicate (B/C) C + (B%C ::ₘ replicate (N-B/C) 0)

/-- Minimum fraction of mass at the common packed state after one block of epochs. -/
noncomputable def blockMass (C B : ℕ) : ℝ := ((1 : ℝ)/(2:ℝ)^B)^(B/C+1)


noncomputable def systemMatrix (N C B : ℕ) : Matrix (State N C B) (State N C B) ℝ :=
  1 - Matrix.of kernel + Matrix.of (fun _ _ => (1 : ℝ))

noncomputable def meanFormula (N C B : ℕ) : ℝ :=
  ∑ t : State N C B, (∑ s, (systemMatrix N C B)⁻¹ s t) * minimum t.val

theorem main :
    (∀ (N C B : ℕ), B < C → ∀ s t : State N C B, kernel s t = 0) ∧
    ∀ (N C B : ℕ), 0 < C → C ≤ B → B ≤ N*C →
      (∀ s : State N C B, total s = (B-minimum s.val).choose (B-C) ∧ UrnMix.prob (kernel s)) ∧
      (∃ a : State N C B, a.val = packed N C B ∧
        ∀ s, blockMass C B ≤ UrnMix.power kernel (B/C+1) s a) ∧
      ∃ p : State N C B → ℝ, UrnMix.stationary kernel p ∧
        (∀ q, UrnMix.stationary kernel q → q=p) ∧
        (∀ (s : State N C B) (t r : ℕ),
          |(UrnMix.step kernel)^[(B/C+1)*t+r] (fun z => (minimum z.val : ℝ)) s -
            ∑ z, p z * minimum z.val| ≤ (1-blockMass C B)^t*C) ∧
        (∀ s : State N C B, Filter.Tendsto
          (fun j : ℕ => (UrnMix.step kernel)^[j] (fun z => (minimum z.val : ℝ)) s)
          Filter.atTop (nhds (∑ z, p z * minimum z.val))) ∧
        (systemMatrix N C B).det ≠ 0 ∧
        (∀ t, p t = ∑ s, (systemMatrix N C B)⁻¹ s t) ∧
        (∑ z, p z * minimum z.val) = meanFormula N C B := by
  sorry

end OMA.S_mo_178694_c2
