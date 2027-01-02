-- corrects: mo-100223
import Mathlib

/-!
Loop space: various manifold structure, https://mathoverflow.net/questions/100223
Credit: @pankajarm
`main` treats `V = C^∞(S^1, ℝ)` (smooth 1-periodic functions), the model vector space of the smooth loop space in the
case `M = ℝ`. (1) No norm on `V` is both complete and such that every evaluation `f ↦ f t` is continuous. So `V` carries
no Banach or Hilbert space structure whose topology is at least as fine as pointwise convergence; nothing is assumed
about the Fréchet topology. (2) A pre-Hilbert structure does exist: the Sobolev form `∫ f g + f' g'` is an inner product
on `V`, its evaluations are continuous with `f(t)^2 ≤ 2 ⟨f, f⟩`, and by (1) it is not complete.
This is a partial answer, at the level of the linear model and for `M = ℝ` only: manifold structures on `C^∞(S^1, M)`
for a general Riemannian manifold `M` are not formalised. It agrees with the comment of Andrew Stacey that smooth loops
are only a dense, incomplete part of the Hilbert manifolds of loops.
-/

namespace OMA.S_mo_100223_c2

open scoped ContDiff

/-- Smooth 1-periodic real functions, i.e. `C^∞(S^1, ℝ)`. -/
def V : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Function.Periodic f 1}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, fun x => by simp only [Pi.smul_apply, hf.2 x]⟩

/-- Every Cauchy sequence for the seminorm `N` converges for `N`. -/
def SeqComplete {E : Type} [AddCommGroup E] [Module ℝ E] (N : Seminorm ℝ E) : Prop :=
  ∀ u : ℕ → E, (∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K, N (u i - u j) < ε) →
    ∃ f, ∀ ε > 0, ∃ K, ∀ i ≥ K, N (u i - f) < ε

theorem main :
    (¬ ∃ N : Seminorm ℝ V, (∀ f, N f = 0 → f = 0) ∧ SeqComplete N ∧
      ∀ t : ℝ, ∃ C : ℝ, ∀ f : V, |f.1 t| ≤ C * N f) ∧
    (∃ B : InnerProductSpace.Core ℝ V,
      (∀ f g : V, B.inner f g = ∫ t in (0 : ℝ)..1, (f.1 t * g.1 t + deriv f.1 t * deriv g.1 t)) ∧
      ∀ (f : V) (t : ℝ), f.1 t ^ 2 ≤ 2 * B.inner f f) := by sorry

end OMA.S_mo_100223_c2
