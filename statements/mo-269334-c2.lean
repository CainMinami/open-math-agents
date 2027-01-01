-- corrects: mo-269334
import Mathlib

/-!
# Minimum biclique completion
https://mathoverflow.net/questions/269334

Use only rectangles spanned by subsets of original edges. Starting with
the empty graph, update a table of distinct edge sets by adjoining one
such rectangle. The empty rectangle permits unused steps. Each layer
has at most 2^(m*n) states independently of N. Read off the least cost
among states containing E, with infinity for infeasibility.
-/

namespace OMA.S_mo_269334_c2

open Finset
variable {m n : ℕ}

def blocks (E : Finset (Fin m × Fin n)) :=
  E.powerset.image fun S => S.image Prod.fst ×ˢ S.image Prod.snd

def layer (E : Finset (Fin m × Fin n)) : ℕ → Finset (Finset (Fin m × Fin n))
  | 0 => {∅}
  | i+1 => (layer E i).biUnion fun F => (blocks E).image fun R => F ∪ R

def cost (E : Finset (Fin m × Fin n)) (N : ℕ) : WithTop ℕ :=
  ((layer E N).filter fun F => E ⊆ F).inf fun F => ((F \ E).card : WithTop ℕ)

theorem main : ∀ (m n N : ℕ) (E : Finset (Fin m × Fin n)) (k : ℕ),
    cost E N ≤ (k : WithTop ℕ) ↔
      ∃ (F : Finset (Fin m × Fin n))
        (C : Finset (Finset (Fin m) × Finset (Fin n))),
        E ⊆ F ∧ (F \ E).card ≤ k ∧ C.card ≤ N ∧
          F = C.biUnion fun p => p.1 ×ˢ p.2 := by
  sorry

end OMA.S_mo_269334_c2
