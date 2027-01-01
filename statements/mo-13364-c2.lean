-- corrects: mo-13364
import Mathlib

/-!
Consensus clustering using set union, https://mathoverflow.net/questions/13364
Credit: @pankajarm
A partition of `X` into parts labelled by `L` is a map `P : X → L` (part `a` is `P⁻¹(a)`), and the cost of
permutations `π, σ` is `∑ₐ |P⁻¹(a) ∪ Q⁻¹(π a) ∪ R⁻¹(σ a)|`. Proves the asker's bound for three partitions
with all parts of size 2 and no two parts of different partitions equal: every cost is `≥ 3p + 1`, `p = |L| ≥ 1`;
and Gerhard Paseman's example `12|34, 23|14, 13|24` (`p = 2`) meets the hypotheses with cost exactly `7 = 3p + 1`.
This is a partial answer: the complexity questions (polynomial time or NP-hard, `k ≥ 4`) are not covered.
-/

namespace OMA.S_mo_13364_c2

open Finset

def part {X L : Type} [Fintype X] [DecidableEq L] (f : X → L) (a : L) : Finset X :=
  univ.filter (fun x => f x = a)

def cost {X L : Type} [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L]
    (P Q R : X → L) (π σ : Equiv.Perm L) : ℕ :=
  ∑ a, (part P a ∪ part Q (π a) ∪ part R (σ a)).card

theorem main :
    (∀ {X L : Type} [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L] [Nonempty L]
      (P Q R : X → L),
      (∀ a, (part P a).card = 2) → (∀ a, (part Q a).card = 2) → (∀ a, (part R a).card = 2) →
      (∀ a b, part P a ≠ part Q b) → (∀ a b, part P a ≠ part R b) → (∀ a b, part Q a ≠ part R b) →
      ∀ π σ : Equiv.Perm L, 3 * Fintype.card L + 1 ≤ cost P Q R π σ) ∧
    (let P : Fin 4 → Fin 2 := ![0, 0, 1, 1]
     let Q : Fin 4 → Fin 2 := ![1, 0, 0, 1]
     let R : Fin 4 → Fin 2 := ![0, 1, 0, 1]
     (∀ a, (part P a).card = 2) ∧ (∀ a, (part Q a).card = 2) ∧ (∀ a, (part R a).card = 2) ∧
     (∀ a b, part P a ≠ part Q b) ∧ (∀ a b, part P a ≠ part R b) ∧ (∀ a b, part Q a ≠ part R b) ∧
     ∃ π σ : Equiv.Perm (Fin 2), cost P Q R π σ = 7) := by sorry

end OMA.S_mo_13364_c2
