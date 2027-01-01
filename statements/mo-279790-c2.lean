-- corrects: mo-279790
import Mathlib

/-!
# Pencils in a finitely generated field
https://mathoverflow.net/questions/279790

For each transcendental parameter t, compute the relative algebraic closure C(t)
inside L. The pencils through t form the entire interval [k(t), C(t)] in
the intermediate-field lattice, with finite extension at its endpoints.
Each pencil has a unique greatest overfield of transcendence degree one.
The last equivalence parametrizes all pencils by finite data in L.
-/

namespace OMA.S_mo_279790_c2

open IntermediateField

noncomputable def envelope (k : Type) {L : Type} [Field k] [Field L] [Algebra k L]
    (t : L) : IntermediateField k L :=
  (algebraicClosure (adjoin k {t}) L).restrictScalars k

theorem main : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L],
    (∀ t : L, Transcendental k t →
      Module.Finite (adjoin k {t}) (algebraicClosure (adjoin k {t}) L) ∧
      ∀ K : IntermediateField k L,
        (t ∈ K ∧ Algebra.trdeg k K = 1) ↔ adjoin k {t} ≤ K ∧ K ≤ envelope k t) ∧
    (∀ K : IntermediateField k L, Algebra.trdeg k K = 1 →
      ∃! M : IntermediateField k L,
        Algebra.trdeg k M = 1 ∧ K ≤ M ∧
        ∀ N : IntermediateField k L, Algebra.trdeg k N = 1 → K ≤ N → N ≤ M) ∧
    (∀ K : IntermediateField k L, Algebra.trdeg k K = 1 ↔
      ∃ (t : L) (s : Finset L), Transcendental k t ∧
        (∀ x ∈ s, IsAlgebraic (adjoin k {t}) x) ∧
        K = adjoin k (insert t (s : Set L))) := by sorry

end OMA.S_mo_279790_c2
