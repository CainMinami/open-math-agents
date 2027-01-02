-- corrects: mo-439867
import Mathlib

/-!
Does this "join-like complex" of K_5 and K_3 embed in ℝ^4?, https://mathoverflow.net/questions/439867
Credit: @pankajarm
Background result on the vertex sets of the 2-cells; embeddability is not covered.
Vertices: `some (inl c)` for c in K_3, `some (inr a)` for a in K_n, and `none` for the cone apex.
The 4-gon cells abcd, abdc (ab in K_n, cd in K_3) have vertex set {a, b, c, d}; a cone cell over the
edge ab of K_n has {apex, a, b}; the cell filling K_3 has the three K_3 vertices.
Proved: (1) any two 4-gon cells or the K_3 cell share a vertex (the question's remark, all n);
(2) any two cells among 4-gon and cone cells share a vertex iff n ≤ 3; (3) for n ≥ 2 some cone cell
misses the K_3 cell. So for the coned complexes asked about (n ≥ 5) the remark fails.
-/

namespace OMA.S_mo_439867_c2

/-- Vertices of the coned complex. -/
abbrev V (n : ℕ) := Option (Fin 3 ⊕ Fin n)

/-- Vertex sets of the 4-gon cells. -/
def quad (n : ℕ) : Set (Finset (V n)) :=
  {s | ∃ a b : Fin n, a ≠ b ∧ ∃ c d : Fin 3, c ≠ d ∧
    s = {some (Sum.inr a), some (Sum.inr b), some (Sum.inl c), some (Sum.inl d)}}

/-- Vertex sets of the cone cells over the edges of `K_n`. -/
def cone (n : ℕ) : Set (Finset (V n)) :=
  {s | ∃ a b : Fin n, a ≠ b ∧ s = {none, some (Sum.inr a), some (Sum.inr b)}}

/-- Vertex set of the 2-cell filling `K_3`. -/
def top (n : ℕ) : Finset (V n) := {some (Sum.inl 0), some (Sum.inl 1), some (Sum.inl 2)}

theorem main :
    (∀ n : ℕ, ∀ s ∈ quad n ∪ {top n}, ∀ t ∈ quad n ∪ {top n}, ¬ Disjoint s t) ∧
    (∀ n : ℕ, (∀ s ∈ quad n ∪ cone n, ∀ t ∈ quad n ∪ cone n, ¬ Disjoint s t) ↔ n ≤ 3) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ s ∈ cone n, Disjoint s (top n)) := by sorry

end OMA.S_mo_439867_c2
