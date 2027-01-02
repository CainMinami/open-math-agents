-- corrects: mo-257043
import Mathlib

/-!
# Las Vegas verification for many right hand sides with a fixed matrix

https://mathoverflow.net/questions/257043

Use the questioner's rank and LP computations as the cost unit. A call checks
full column rank on the support (trivial restricted kernel), then, if full,
tests whether the LP can improve on zero. This also handles unbounded LPs.

Sample each query independently with probability 1/(k+2). Evaluate the sample
once, propagate positive answers to smaller supports and negative answers to
larger supports, and evaluate only the undecided queries in round two. The
second component counts calls in the two filters. Propagation by scanning the
two sample lists needs at most q times the sample size in support comparisons.

The result gives correctness for every seed, a worst-case cap, the exact mean
call count and a strict saving whenever one query can settle a different one.
The sets D used in the cost formula are for analysis only. The final bound
also charges one unit per support comparison in a full scan and C per call.
For example, if at least half the queries have another covering query and
C exceeds 4q, this total is strictly lower in expectation than q direct calls.
These are operation counts, with no uniform wall-clock claim. The finite
algorithm run takes support masks and a rank/LP oracle as inputs.
-/

namespace OMA.S_mo_257043_c2

open Finset
variable {m n q k : ℕ}

noncomputable def supp (x : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

def UniqueNN (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) → A.mulVec z = y → z = x

open scoped Classical in
noncomputable def check (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (x : Fin n → ℝ) : Bool :=
  decide (∀ v : Fin n → ℝ, A.mulVec v = 0 → (∀ i, x i = 0 → v i = 0) → v = 0) &&
  decide (∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) → A.mulVec z = y →
    (∑ i ∈ univ.filter (fun i => x i = 0), z i) ≤ 0)

abbrev Coins (q k : ℕ) := Fin q → Fin (k + 2)

def sampleSet (s : Coins q k) : Finset (Fin q) := univ.filter fun j => s j = 0

def run (S : Fin q → Finset (Fin n)) (test : Fin q → Bool)
    (s : Coins q k) : Finset (Fin q) × ℕ :=
  let P := sampleSet s
  let yes := P.filter (fun j => test j = true)
  let no := P \ yes
  let good := univ.filter fun i => ∃ j ∈ yes, S i ⊆ S j
  let bad := univ.filter fun i => ∃ j ∈ no, S j ⊆ S i
  let rest := univ \ (good ∪ bad)
  (good ∪ rest.filter (fun j => test j = true), P.card + rest.card)

noncomputable def D (X : Fin q → Fin n → ℝ) (test : Fin q → Bool)
    (i : Fin q) : Finset (Fin q) :=
  univ.filter fun j =>
    (test j = true ∧ supp (X i) ⊆ supp (X j)) ∨
    (test j = false ∧ supp (X j) ⊆ supp (X i))

noncomputable def meanCalls (X : Fin q → Fin n → ℝ) (test : Fin q → Bool) (k : ℕ) : ℚ :=
  (∑ s : Coins q k, ((run (supp ∘ X) test s).2 : ℚ)) / Fintype.card (Coins q k)

noncomputable def reusable (X : Fin q → Fin n → ℝ) (test : Fin q → Bool) : ℕ :=
  (univ.filter fun i => 1 < (D X test i).card).card

noncomputable def meanWork (X : Fin q → Fin n → ℝ) (test : Fin q → Bool)
    (k : ℕ) (C : ℚ) : ℚ :=
  (∑ s : Coins q k, (C * (run (supp ∘ X) test s).2 + (q : ℚ) * (sampleSet s).card)) /
    Fintype.card (Coins q k)

theorem main : ∀ (m n q k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (Y : Fin q → Fin m → ℝ) (X : Fin q → Fin n → ℝ),
    m < n → (∀ r i, 0 ≤ A r i) → (∀ j r, 0 ≤ Y j r) →
    (∀ j i, 0 ≤ X j i) → (∀ j, A.mulVec (X j) = Y j) →
    let test := fun j => check A (Y j) (X j)
    (∀ s : Coins q k, (∀ i, i ∈ (run (supp ∘ X) test s).1 ↔ UniqueNN A (Y i) (X i)) ∧
      (run (supp ∘ X) test s).2 ≤ q) ∧
    meanCalls X test k = (q : ℚ) / (k + 2 : ℚ) +
      ∑ i, (((k : ℚ) + 1) / (k + 2 : ℚ)) ^ (D X test i).card ∧
    ((∃ i j, j ≠ i ∧ j ∈ D X test i) → meanCalls X test k < q) ∧
    (∀ C : ℚ, 0 < C → 2 * (q : ℚ)^2 < C * reusable X test →
      meanWork X test k C < C * q) := by sorry

end OMA.S_mo_257043_c2
