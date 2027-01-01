-- corrects: mo-41573
import Mathlib

/-!
# Two proofs of nonmeagreness of the real line
https://mathoverflow.net/questions/41573

Take U n to be the complement of the closure of the nth nowhere dense set
in a proposed cover. Each part independently supplies a point outside the cover.

1. Iterate interval refinement and take the supremum of the left endpoints.
2. Order all finite-stage intervals by refinement. Every maximal chain reaches
   arbitrarily high stages and compactness supplies a common point.

The second argument avoids recursively selecting intervals. Maximality still
uses choice and does not imply first-order definability of the chain.
-/

namespace OMA.S_mo_41573_c2
open Set

structure Stage (U : ℕ → Set ℝ) where
  level : ℕ
  left : ℝ
  right : ℝ
  proper : left < right
  inside : ∀ k < level, Icc left right ⊆ U k

def RefinesAfter {U : ℕ → Set ℝ} (p q : Stage U) : Prop :=
  p.level < q.level ∧ Icc q.left q.right ⊆ Icc p.left p.right

def Ladder {U : ℕ → Set ℝ} (f : ℕ → Stage U) : Prop :=
  (∀ n, (f n).level = n) ∧ Antitone (fun n => Icc (f n).left (f n).right)

theorem main : ∀ U : ℕ → Set ℝ, (∀ k, IsOpen (U k)) → (∀ k, Dense (U k)) →
    ((∃ f : ℕ → Stage U, Ladder f) ∧
      ∀ f : ℕ → Stage U, Ladder f →
        sSup (range fun n => (f n).left) ∈ ⋂ k, U k) ∧
    ((∃ C : Set (Stage U), IsMaxChain RefinesAfter C) ∧
      ∀ C : Set (Stage U), IsMaxChain RefinesAfter C →
        (∀ k : ℕ, ∃ p ∈ C, k < p.level) ∧
        ∃ x ∈ ⋂ k, U k, ∀ p ∈ C, x ∈ Icc p.left p.right) := by sorry

end OMA.S_mo_41573_c2
