-- corrects: mo-185749
import Mathlib

/-!
MathOverflow 185749, user61075, "clustering in a graph on boolean functions".
https://mathoverflow.net/questions/185749

Count each witness h once, regardless of how many coordinate sets witness its
dependence. Loops count once. A zero denominator gives no defined proportion.
-/
namespace OMA.S_mo_185749_c2
open Finset
open scoped Classical
noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Vertex (n : ℕ) := Cube n → Cube n

def operators (n k : ℕ) : Finset (Vertex n) :=
  univ.filter fun h => ∃ T : Finset (Fin n), T.card = k ∧
    ∀ x y : Cube n, (∀ i ∈ T, x i = y i) → h x = h y

variable {n : ℕ}

/-- The edge (g,h) runs from h ∘ g to g. -/
def clustered (k : ℕ) (b : ℝ) (s : Finset (Vertex n)) : Prop :=
  let edges := (univ : Finset (Vertex n)) ×ˢ operators n k
  let inside := (edges.filter fun e => e.2 ∘ e.1 ∈ s ∧ e.1 ∈ s).card
  let incident := (edges.filter fun e => e.2 ∘ e.1 ∈ s ∨ e.1 ∈ s).card
  0 < incident ∧ b ≤ (inside : ℝ) / incident

def core (n k : ℕ) : Finset (Vertex n) :=
  univ.filter fun f => (univ.image f).card ≤ 2 ^ k

/-- Number of edges to g from the selected core vertices. -/
def hits (k : ℕ) (c : Finset (Vertex n)) (g : Vertex n) : ℕ :=
  ((operators n k).filter fun h => h ∘ g ∈ c).card

/-- State tracks size, internal edges and incident edges. Including g adds
only the incident edges whose sources were not already selected. -/
def tally (a : ℕ) (b : ℝ) (k : ℕ) (c : Finset (Vertex n)) :
    List (Vertex n) → ℕ → ℕ → ℕ → ℕ
  | [], r, i, d => if r = a ∧ 0 < d ∧ b ≤ (i : ℝ) / d then 1 else 0
  | g :: gs, r, i, d =>
    tally a b k c gs r i d +
    tally a b k c gs (r + 1) (i + hits k c g)
      (d + ((operators n k).card - hits k c g))

/-- Enumerate only core choices explicitly. For each choice c the remaining
vertices can be processed by a table indexed by three bounded natural numbers. -/
theorem main : ∀ (n k a : ℕ) (b : ℝ),
    ((univ.powersetCard a).filter (clustered (n := n) k b)).card =
    ∑ c ∈ (core n k).powerset,
      tally a b k c (core n k)ᶜ.toList c.card (∑ g ∈ c, hits k c g)
        ((∑ g, hits k c g) + ∑ g ∈ c, ((operators n k).card - hits k c g)) := by
  sorry

end
end OMA.S_mo_185749_c2
