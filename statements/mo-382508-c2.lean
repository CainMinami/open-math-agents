-- corrects: mo-382508
import Mathlib

/-!
https://mathoverflow.net/questions/382508

Each trial reads one fair bit per unordered pair of distinct labelled vertices.
The sampler returns the first passing graph or reports exhaustion of its budget.
The counts below refer to equally likely tapes, including unused bits. They
specify exact conditional uniformity and the tail of the waiting time.
No bound on the expected number of trials independent of the constraints is assumed.
-/
namespace OMA.S_mo_382508_c2

abbrev Graph (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2} → Bool

variable {n : ℕ}

def edge (g : Graph n) (i j : Fin n) : Bool :=
  if h : i < j then g ⟨(i,j), h⟩ else
  if h : j < i then g ⟨(j,i), h⟩ else false

def graph (g : Graph n) : SimpleGraph (Fin n) where
  Adj i j := edge g i j = true
  symm := ⟨by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [edge, h, not_lt_of_ge h.le]
    · subst j
      exact id
    · simp [edge, h, not_lt_of_ge h.le]⟩
  loopless := ⟨by intro i; simp [edge]⟩

instance (g : Graph n) : DecidableRel (graph g).Adj :=
  fun i j => inferInstanceAs (Decidable (edge g i j = true))

def Valid (l u d : ℕ) (g : Graph n) : Prop :=
  (∀ i, l ≤ (graph g).degree i ∧ (graph g).degree i ≤ u) ∧
  ∀ i j, ∃ p : (graph g).Walk i j, p.length < d

/-- Grow the set of vertices that can reach j in fewer than d steps. -/
def ball (g : Graph n) (j : Fin n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | r + 1 =>
    let prev := ball g j r
    Finset.univ.filter fun i => i = j ∨ ∃ v ∈ prev, edge g i v = true

def passes (l u d : ℕ) (g : Graph n) : Bool :=
  decide (0 < d) && decide ((∀ i, l ≤ (graph g).degree i ∧ (graph g).degree i ≤ u) ∧
    ∀ j i, i ∈ ball g j d)

def sample (l u d : ℕ) : (k : ℕ) → (Fin k → Graph n) → Option (Graph n)
  | 0, _ => none
  | k + 1, t => if passes l u d (t 0) then some (t 0)
      else sample l u d k (fun i => t i.succ)

noncomputable def count (n l u d k : ℕ) (x : Option (Graph n)) : ℕ :=
  Fintype.card {t : Fin k → Graph n // sample l u d k t = x}

noncomputable def failure (n l u d k : ℕ) : ℝ :=
  (count n l u d k none : ℝ) / Fintype.card (Fin k → Graph n)

theorem main : ∀ n > 0, ∀ l u d : ℕ,
    (∀ k, ∀ t : Fin k → Graph n, ∀ g, sample l u d k t = some g → Valid l u d g) ∧
    (∀ k > 0, ∀ g : Graph n, 0 < count n l u d k (some g) ↔ Valid l u d g) ∧
    (∀ k, ∀ a b : Graph n, Valid l u d a → Valid l u d b →
      count n l u d k (some a) = count n l u d k (some b)) ∧
    (∀ k, failure n l u d k = failure n l u d 1 ^ k) ∧
    ((∃ g : Graph n, Valid l u d g) →
      Filter.Tendsto (failure n l u d) Filter.atTop (nhds 0)) := by sorry

end OMA.S_mo_382508_c2
