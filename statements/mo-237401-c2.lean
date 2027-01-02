-- corrects: mo-237401
import Mathlib

/-!
https://mathoverflow.net/questions/237401

We count simple labelled graphs with two fixed colour classes. Planarity uses
Wagner's forbidden-minor definition, with connectivity tested by cuts.
Each unoriented four-cycle is represented once by its two unordered pairs.
The formula is a finite sieve, with no efficiency or asymptotic claim.
-/
namespace OMA.S_mo_237401_c2
open Finset
open scoped NNReal

abbrev V (n : ℕ) := Fin n ⊕ Fin n
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
abbrev Rect (n : ℕ) := Finset (Fin n) × Finset (Fin n)
variable {n : ℕ}

def adj (E : Edges n) : V n → V n → Prop
  | .inl i, .inr j => (i,j) ∈ E
  | .inr j, .inl i => (i,j) ∈ E
  | _, _ => False

def branch (E : Edges n) (B : Finset (V n)) : Prop :=
  B.Nonempty ∧ ∀ A : Finset (V n), A ⊂ B → A.Nonempty →
    ∃ x ∈ A, ∃ y ∈ B \ A, adj E x y

def minorModel (E : Edges n) (m : ℕ) (R : Fin m → Fin m → Prop) : Prop :=
  ∃ B : Fin m → Finset (V n), (∀ i, branch E (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, R i j → ∃ x ∈ B i, ∃ y ∈ B j, adj E x y

def planar (E : Edges n) : Prop :=
  ¬ minorModel E 5 (· ≠ ·) ∧
  ¬ minorModel E 6 (fun i j => i.val < 3 ∧ 3 ≤ j.val)

open Classical in
noncomputable def maxDegree (E : Edges n) : ℕ :=
  univ.sup fun x : V n => (univ.filter (adj E x)).card

open Classical in
noncomputable def graphs (n k : ℕ) (exactDeg : Bool) : Finset (Edges n) :=
  univ.filter fun E => planar E ∧
    (if exactDeg then maxDegree E = k else maxDegree E ≤ k)

def rectangles (n : ℕ) : Finset (Rect n) :=
  (univ.powersetCard 2) ×ˢ (univ.powersetCard 2)

def cycles (E : Edges n) : Finset (Rect n) :=
  (rectangles n).filter fun r => r.1 ×ˢ r.2 ⊆ E

/-- Number of completions of prescribed edges, independent of cycle statistics. -/
noncomputable def extensions (G : Finset (Edges n)) (T : Finset (Rect n)) : ℕ :=
  (G.filter fun E => ∀ r ∈ T, r.1 ×ˢ r.2 ⊆ E).card

def diff (w : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => w
  | j+1 => fun i => diff w j (i+1) - diff w j i

noncomputable def sieve (G : Finset (Edges n)) (w : ℕ → ℤ) : ℤ :=
  ∑ T ∈ (rectangles n).powerset, diff w T.card 0 * extensions G T

/-- All histogram entries and the cumulative count for any nonnegative threshold
function on positive reals, by the same finite-difference inversion. -/
theorem main : ∀ (n k : ℕ) (hn : 0 < n) (exactDeg : Bool)
    (f : {x : ℝ // 0 < x} → ℝ≥0),
    let G := graphs n k exactDeg
    let b := f ⟨n, by exact_mod_cast hn⟩
    (∀ t : ℕ, ((G.filter fun E => (cycles E).card = t).card : ℤ) =
      sieve G (fun i => if i = t then 1 else 0)) ∧
    ((G.filter fun E => ((cycles E).card : ℝ≥0) ≤ b).card : ℤ) =
      sieve G (fun i => if (i : ℝ≥0) ≤ b then 1 else 0) := by sorry

end OMA.S_mo_237401_c2
