-- corrects: mo-497283
import Mathlib

/-!
https://mathoverflow.net/questions/497283

A deletion algorithm for all finite boards, hence also rectangles with
aligned rectangular holes. B stays fixed throughout the recursion.
Only the available squares S shrink. Each legal subset contributes one
monomial, so the coefficient of X^k counts placements of k rooks.
-/
namespace OMA.S_mo_497283_c2
open Finset Polynomial

abbrev Cell := ℕ × ℕ
abbrev Board := Finset Cell

def attacks (B : Board) (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ ∀ j ∈ Icc (min p.2 q.2) (max p.2 q.2), (p.1, j) ∈ B) ∨
  (p.2 = q.2 ∧ ∀ i ∈ Icc (min p.1 q.1) (max p.1 q.1), (i, p.2) ∈ B)

instance (B : Board) (p q : Cell) : Decidable (attacks B p q) := by
  unfold attacks
  infer_instance

def legal (B s : Board) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ attacks B p q

instance (B s : Board) : Decidable (legal B s) := by
  unfold legal
  infer_instance

def placements (B S : Board) : Finset Board :=
  S.powerset.filter (legal B)

noncomputable def rook (B S : Board) : ℕ[X] :=
  ∑ s ∈ placements B S, X ^ s.card

def remaining (B S : Board) (p : Cell) : Board :=
  S.filter fun q => ¬ attacks B p q ∧ ¬ attacks B q p

/-- Start with S = B. Either omit p or place a rook on p and
remove all squares it attacks. Both recursive calls have fewer candidates. -/
theorem main : ∀ B : Board, rook B ∅ = 1 ∧
    ∀ S : Board, S ⊆ B → ∀ p ∈ S,
      rook B S = rook B (S.erase p) +
        X * rook B (remaining B (S.erase p) p) := by sorry

end OMA.S_mo_497283_c2
