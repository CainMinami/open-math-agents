-- corrects: mo-66353
import Mathlib

/-!
On generators of the Picard group of a projective smooth surface over a finite field,
https://mathoverflow.net/questions/66353
Credit: @pankajarm
Background result: the group-theoretic part of the question on generators. The parent only
restated that Pic(X) is finitely generated; here generators are written down and made very ample.
`G` stands for Pic(X), `V` for the set of very ample classes, `h` for one of them, `cl` for the map
to NS with finite kernel Pic⁰(X)(k). The one geometric input is the fact quoted in Torsten
Ekedahl's comment, taken as a hypothesis: every class becomes very ample after adding a large
multiple of `h`. `main` proves: every class is a difference of two very ample ones; if the classes
of g₁, ..., g_d generate the image of `cl`, then for all large n the very ample classes h, t + n h
(t in the kernel) and g_i + n h generate `G`; and if `G` is not cyclic, no single class
(one linear system) generates it. Schemes are not modelled, and how to find the g_i or a bound
for n on a given surface is not covered.
-/

namespace OMA.S_mo_66353_c2

/-- `h`, the translates `t + n h` of the kernel of `cl`, and the translates `g i + n h`. -/
def gens {G N : Type} [AddCommGroup G] [AddCommGroup N] (cl : G →+ N) (h : G) {d : ℕ}
    (g : Fin d → G) (n : ℕ) : Set G :=
  {h} ∪ {x | ∃ t ∈ cl.ker, x = t + n • h} ∪ {x | ∃ i, x = g i + n • h}

theorem main : ∀ (G N : Type) [AddCommGroup G] [AddCommGroup N] (V : Set G) (h : G)
    (cl : G →+ N), h ∈ V → (∀ L : G, ∃ m : ℕ, ∀ n ≥ m, L + n • h ∈ V) → Finite cl.ker →
    (∀ L : G, ∃ a ∈ V, ∃ b ∈ V, L = a - b) ∧
    (∀ (d : ℕ) (g : Fin d → G),
      AddSubgroup.closure (Set.range fun i => cl (g i)) = cl.range →
      ∃ m : ℕ, ∀ n ≥ m, gens cl h g n ⊆ V ∧ (gens cl h g n).Finite ∧
        AddSubgroup.closure (gens cl h g n) = ⊤) ∧
    (¬ IsAddCyclic G → ∀ L : G, AddSubgroup.closure {L} ≠ ⊤) := by sorry

end OMA.S_mo_66353_c2
