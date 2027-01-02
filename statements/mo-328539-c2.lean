-- corrects: mo-328539
import Mathlib

/-!
Splitting of chains of loop space, https://mathoverflow.net/questions/328539
Credit: @pankajarm

Let `LM = C(S¹, M)`, with `M` embedded as constant loops and `ev` the evaluation at the base point. For the integral singular
chains of `LM`, in every degree `n`, and every topological space `M`, we prove:
(1) the chains `A n` of constant loops and the kernel `K n` of `ev` are both preserved by the boundary, and the chain
group is the direct sum `A n ⊕ K n`; so the splitting holds on chains as a direct sum of two subcomplexes;
(2) the chains `B n` spanned by the remaining simplices (those not inside `M`) are also a complement of `A n`, but they form
a subcomplex if and only if every path in `M` is constant. So this second splitting fails as soon as `M` has a non-constant path.
Partial answer: only singular chains are treated. A splitting for a cell structure on `LM` given by a Morse function is
left open here. That a retraction suffices for the splitting is Sebastian Goette's comment.
-/

namespace OMA.S_mo_328539_c2

/-- Singular `n`-simplices of `X`. -/
abbrev Sing (n : ℕ) (X : Type) [TopologicalSpace X] : Type := C(stdSimplex ℝ (Fin (n + 1)), X)

/-- The `i`-th face of a singular simplex. -/
noncomputable def face {X : Type} [TopologicalSpace X] {n : ℕ} (σ : Sing (n + 1) X) (i : Fin (n + 2)) : Sing n X :=
  σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

/-- The singular boundary `∂σ = ∑ᵢ (-1)^i (i-th face of σ)`, extended linearly to integral chains. -/
noncomputable def bd (X : Type) [TopologicalSpace X] (n : ℕ) : (Sing (n + 1) X →₀ ℤ) →ₗ[ℤ] (Sing n X →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun σ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (face σ i) 1

/-- The map on singular `n`-chains induced by a continuous map. -/
noncomputable def push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (Sing n X →₀ ℤ) →ₗ[ℤ] (Sing n Y →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ fun σ => f.comp σ

/-- The inclusion of `M` into the free loop space as constant loops. -/
noncomputable def inc (M : Type) [TopologicalSpace M] : C(M, C(Circle, M)) := ⟨fun x => ContinuousMap.const Circle x, by fun_prop⟩

/-- Evaluation of a loop at the base point `1`. -/
noncomputable def ev (M : Type) [TopologicalSpace M] : C(C(Circle, M), M) := ⟨fun γ => γ 1, by fun_prop⟩

/-- Chains of constant loops. -/
noncomputable def A (M : Type) [TopologicalSpace M] (n : ℕ) : Submodule ℤ (Sing n C(Circle, M) →₀ ℤ) :=
  LinearMap.range (push (inc M) n)

/-- Chains killed by evaluation at the base point. -/
noncomputable def K (M : Type) [TopologicalSpace M] (n : ℕ) : Submodule ℤ (Sing n C(Circle, M) →₀ ℤ) :=
  LinearMap.ker (push (ev M) n)

/-- Chains spanned by the simplices of `LM` that do not lie inside `M`. -/
noncomputable def B (M : Type) [TopologicalSpace M] (n : ℕ) : Submodule ℤ (Sing n C(Circle, M) →₀ ℤ) :=
  Submodule.span ℤ {c | ∃ σ : Sing n C(Circle, M), ¬ Set.range σ ⊆ Set.range (inc M) ∧ c = Finsupp.single σ 1}

theorem main : ∀ (M : Type) [TopologicalSpace M],
    (∀ n, IsCompl (A M n) (K M n) ∧
      (A M (n + 1)).map (bd C(Circle, M) n) ≤ A M n ∧ (K M (n + 1)).map (bd C(Circle, M) n) ≤ K M n) ∧
    (∀ n, IsCompl (A M n) (B M n)) ∧
    ((∀ n, (B M (n + 1)).map (bd C(Circle, M) n) ≤ B M n) ↔
      ∀ (p : C(unitInterval, M)) (s t : unitInterval), p s = p t) := by sorry

end OMA.S_mo_328539_c2
