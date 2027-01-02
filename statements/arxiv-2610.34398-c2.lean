-- corrects: arxiv-2610.34398
import Mathlib

/-!
Lifting τ-exceptional sequences (Aslak B. Buan, Eric J. Hanson, Bethany R. Marsh), https://arxiv.org/abs/2610.34398
Credit: @pankajarm
This is a partial answer to item 1, for the first stage of the lifting (single τ-rigid modules, not longer
sequences). Let `A` be a finite-dimensional algebra over a field `k` with a nilpotent ideal of codimension one, the
kernel of `ε : A → k` (so `A` is local), and let `B` be any finite-dimensional algebra, for example a path algebra `kQ`;
then `Λ = A ⊗ B` is the algebra of representations of `Q` over `A`, and `Λ/I = B` for `I = ker ε ⊗ B`.
Theorem: `L ↦ L/IL` is a bijection between isomorphism classes of finitely generated τ-rigid modules over `Λ` and over
`B`. So every τ-rigid `B`-module has exactly one τ-rigid lift `L` with `L/IL` isomorphic to it.
"τ-rigid" is stated as `Ext¹(M, Gen M) = 0`, which is equivalent by a theorem of Auslander and Smalø.
Sequences of length two or more, the comparison with the recursive map of the paper, and item 2 (Nakayama algebras)
stay open here.
-/

open scoped TensorProduct

namespace OMA.S_arxiv_2610_34398_c2

/-- `M` is τ-rigid, in the form `Ext¹(M, Gen M) = 0`: every surjection onto `M` whose kernel is a quotient of some `M ^ n`
splits. -/
def TauRigid (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module R E] (n : ℕ) (q : E →ₗ[R] M) (p : (Fin n → M) →ₗ[R] E),
    Function.Surjective q → LinearMap.range p = LinearMap.ker q →
      ∃ s : M →ₗ[R] E, q ∘ₗ s = LinearMap.id

/-- `M` is the reduction `L/IL` of `L`, where `I` is the kernel of `π : R → B`. -/
def IsReduction {R B : Type} [Ring R] [Ring B] (π : R →+* B) (L M : Type) [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module B M] : Prop :=
  ∃ r : L →ₛₗ[π] M, Function.Surjective r ∧
    ∀ x, r x = 0 ↔ x ∈ RingHom.ker π • (⊤ : Submodule R L)

/-- The map `A ⊗ B → B`, `a ⊗ b ↦ ε(a) b`. -/
noncomputable def red {k A : Type} (B : Type) [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (ε : A →ₐ[k] k) : A ⊗[k] B →+* B :=
  ((Algebra.TensorProduct.lid k B).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k B))).toRingHom

theorem main :
    ∀ (k A B : Type) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
      [Ring B] [Algebra k B] [Module.Finite k B] (ε : A →ₐ[k] k),
      IsNilpotent (RingHom.ker ε) →
      -- the reduction of a τ-rigid module exists and is τ-rigid
      (∀ (L : Type) [AddCommGroup L] [Module (A ⊗[k] B) L], Module.Finite (A ⊗[k] B) L →
        TauRigid (A ⊗[k] B) L →
        ∃ (M : Type) (_ : AddCommGroup M) (_ : Module B M),
          Module.Finite B M ∧ TauRigid B M ∧ IsReduction (red B ε) L M) ∧
      -- the reduction is unique up to isomorphism
      (∀ (L M M' : Type) [AddCommGroup L] [Module (A ⊗[k] B) L] [AddCommGroup M] [Module B M]
        [AddCommGroup M'] [Module B M'],
        IsReduction (red B ε) L M → IsReduction (red B ε) L M' → Nonempty (M ≃ₗ[B] M')) ∧
      -- every τ-rigid module over `B` lifts
      (∀ (M : Type) [AddCommGroup M] [Module B M], Module.Finite B M → TauRigid B M →
        ∃ (L : Type) (_ : AddCommGroup L) (_ : Module (A ⊗[k] B) L),
          Module.Finite (A ⊗[k] B) L ∧ TauRigid (A ⊗[k] B) L ∧ IsReduction (red B ε) L M) ∧
      -- the lift is unique up to isomorphism
      (∀ (L L' M : Type) [AddCommGroup L] [Module (A ⊗[k] B) L] [AddCommGroup L']
        [Module (A ⊗[k] B) L'] [AddCommGroup M] [Module B M],
        Module.Finite (A ⊗[k] B) L → Module.Finite (A ⊗[k] B) L' →
        TauRigid (A ⊗[k] B) L → TauRigid (A ⊗[k] B) L' →
        IsReduction (red B ε) L M → IsReduction (red B ε) L' M →
        Nonempty (L ≃ₗ[A ⊗[k] B] L')) := by sorry

end OMA.S_arxiv_2610_34398_c2
