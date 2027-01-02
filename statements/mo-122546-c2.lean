-- corrects: mo-122546
import Mathlib

/-!
# What survives a change of acceptance condition?
https://mathoverflow.net/questions/122546 (yhay81)

For a pair of machines, a shared Büchi word gives arbitrarily long accepted
prefixes of that very word in each finite language (possibly at different times).
Conversely, separation of the two sets of prefix limits guarantees Büchi
disjointness. This is the weakest sufficient condition on the finite languages
alone: the powerset machines attain both upper bounds simultaneously.

There is also a limit on what “preserved” can mean. Any binary language test
whose truth agrees in both readings on every pair must be constant on realizable
pairs. One can retain any finite language while killing all Büchi runs that
visit final states infinitely often.
-/

namespace OMA.S_mo_122546_c2

def omegaLang {α σ : Type} (M : NFA α σ) : Set (ℕ → α) :=
  {w | ∃ r : ℕ → σ, r 0 ∈ M.start ∧ (∀ n, r (n+1) ∈ M.step (r n) (w n)) ∧
    ∀ N, ∃ n ≥ N, r n ∈ M.accept}

def prefixWord {α : Type} (w : ℕ → α) (n : ℕ) : List α :=
  (List.range n).map w

def limits {α : Type} (L : Language α) : Set (ℕ → α) :=
  {w | ∀ N, ∃ n ≥ N, prefixWord w n ∈ L}

theorem main :
    ∀ (α : Type) [Finite α] (σ τ : Type) [Finite σ] [Finite τ]
      (A : NFA α σ) (B : NFA α τ),
    (omegaLang A ∩ omegaLang B ⊆ limits A.accepts ∩ limits B.accepts) ∧
    (Disjoint (limits A.accepts) (limits B.accepts) ↔
      ∀ (ρ υ : Type) [Finite ρ] [Finite υ] (C : NFA α ρ) (D : NFA α υ),
        C.accepts = A.accepts → D.accepts = B.accepts →
        Disjoint (omegaLang C) (omegaLang D)) ∧
    (∀ (P : Language α → Language α → Prop)
       (Q : Set (ℕ → α) → Set (ℕ → α) → Prop),
      (∀ (ρ υ : Type) [Finite ρ] [Finite υ] (C : NFA α ρ) (D : NFA α υ),
        P C.accepts D.accepts ↔ Q (omegaLang C) (omegaLang D)) →
      (P A.accepts B.accepts ↔ Q ∅ ∅)) := by
  sorry

end OMA.S_mo_122546_c2
