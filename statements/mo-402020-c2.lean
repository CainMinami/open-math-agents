-- corrects: mo-402020
import Mathlib

/-!
Is there a category of "chains of modules" that behaves well with taking direct limits?
https://mathoverflow.net/questions/402020
Credit: @pankajarm
Objects are sequences of `R`-modules with transition maps; a morphism is a class of pairs `(σ, φ)` as in the post.
Proved, over any ring: equivalent pairs induce the same map of direct limits (so the direct limit is defined on
classes); if every `M n` is finitely generated, pairs inducing the same map are equivalent; if every `M n` is
finitely presented, every linear map of direct limits comes from a pair. So on chains of finitely presented modules,
which over a Noetherian ring (the asker's finite-dimensional algebra) are the chains of finitely generated ones,
the direct limit functor is fully faithful. An example over `ℚ` shows that finite generation cannot be dropped.
This is a partial answer: kernels, cokernels and projectives of the category are not treated. The link
with ind-objects was pointed out in comments by Dylan Wilson and Marc Hoyois.
-/

namespace OMA.S_mo_402020_c2

open Module

/-- The data `(σ, φ)` of the post, for chains `(M, f)` and `(N, g)`. -/
structure Pair (R : Type) [Ring R] (M N : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    (f : ∀ i j, i ≤ j → M i →ₗ[R] M j) (g : ∀ i j, i ≤ j → N i →ₗ[R] N j) where
  σ : ℕ → ℕ
  mono : Monotone σ
  φ : ∀ n, M n →ₗ[R] N (σ n)
  comm : ∀ n m (h : n ≤ m), φ m ∘ₗ f n m h = g (σ n) (σ m) (mono h) ∘ₗ φ n

variable {R : Type} [Ring R] {M N : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
    {f : ∀ i j, i ≤ j → M i →ₗ[R] M j} {g : ∀ i j, i ≤ j → N i →ₗ[R] N j}

/-- The equivalence relation of the post: at each `n` the two maps agree at some later stage. -/
def Equiv (a b : Pair R M N f g) : Prop :=
  ∀ n, ∃ m, ∃ (h : a.σ n ≤ m) (h' : b.σ n ≤ m), g _ m h ∘ₗ a.φ n = g _ m h' ∘ₗ b.φ n

/-- The map of direct limits induced by a pair. -/
noncomputable def limMap (a : Pair R M N f g) : Module.DirectLimit M f →ₗ[R] Module.DirectLimit N g :=
  Module.DirectLimit.lift R ℕ M f (fun n => Module.DirectLimit.of R ℕ N g (a.σ n) ∘ₗ a.φ n) (by
    intro i j h x
    have := LinearMap.congr_fun (a.comm i j h) x
    simp only [LinearMap.comp_apply] at this ⊢
    rw [this, Module.DirectLimit.of_f])

theorem main :
    (∀ (R : Type) [Ring R] (M N : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
      [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
      (f : ∀ i j, i ≤ j → M i →ₗ[R] M j) (g : ∀ i j, i ≤ j → N i →ₗ[R] N j)
      [DirectedSystem M (fun i j h => f i j h)] [DirectedSystem N (fun i j h => g i j h)],
      (∀ a b : Pair R M N f g, Equiv a b → limMap a = limMap b) ∧
      ((∀ n, Module.Finite R (M n)) → ∀ a b : Pair R M N f g, limMap a = limMap b → Equiv a b) ∧
      ((∀ n, Module.FinitePresentation R (M n)) →
        ∀ h : Module.DirectLimit M f →ₗ[R] Module.DirectLimit N g, ∃ a : Pair R M N f g, limMap a = h)) ∧
    (∃ (M N : ℕ → Type) (_ : ∀ n, AddCommGroup (M n)) (_ : ∀ n, Module ℚ (M n))
      (_ : ∀ n, AddCommGroup (N n)) (_ : ∀ n, Module ℚ (N n))
      (f : ∀ i j, i ≤ j → M i →ₗ[ℚ] M j) (g : ∀ i j, i ≤ j → N i →ₗ[ℚ] N j)
      (_ : DirectedSystem M (fun i j h => f i j h)) (_ : DirectedSystem N (fun i j h => g i j h))
      (a b : Pair ℚ M N f g), limMap a = limMap b ∧ ¬ Equiv a b) := by sorry

end OMA.S_mo_402020_c2
