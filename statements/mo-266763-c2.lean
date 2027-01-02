-- corrects: mo-266763
import Mathlib
namespace OMA.S_mo_266763_c2
open scoped Manifold ContDiff Topology
abbrev Grass (k : Type) [Field k] (m : ℕ) := ExteriorAlgebra k (Fin m → k)

variable {k V B : Type} [RCLike k] [NormedAddCommGroup V] [NormedSpace k V]
  [TopologicalSpace B] [ChartedSpace V B] {m : ℕ}

/-! 在分裂超空间上，以所有线性泛函检验有限维 Grassmann 值函数的光滑性。
开集上的截面用全域函数表示，只比较开集内的值。 -/
def SmoothField (V : Type) [NormedAddCommGroup V] [NormedSpace k V] [ChartedSpace V B]
    (U : Set B) (f : B → Grass k m) : Prop :=
  ∀ L : Grass k m →ₗ[k] k, ∀ x ∈ U, ContMDiffAt 𝓘(k,V) 𝓘(k,k) ∞ (L ∘ f) x

theorem main : ∀ (k V B : Type) [RCLike k] [NormedAddCommGroup V] [NormedSpace k V]
    [FiniteDimensional k V] [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(k,V) ∞ B]
    (m : ℕ),
    (∀ (ι : Type) [Fintype ι] (b : Module.Basis ι k (Grass k m))
      (U : Set B) (_ : IsOpen U) (f : B → Grass k m),
      SmoothField V U f ↔ ∃! a : ι → B → k,
        (∀ i, ∀ x ∈ U, ContMDiffAt 𝓘(k,V) 𝓘(k,k) ∞ (a i) x) ∧
        ∀ x, ∑ i, a i x • b i = f x) ∧
    (∀ (ι : Type) (U : ι → Set B), (∀ i, IsOpen (U i)) →
      ∀ f : ι → B → Grass k m, (∀ i, SmoothField V (U i) (f i)) →
      (∀ i j, Set.EqOn (f i) (f j) (U i ∩ U j)) →
      ∃ g : B → Grass k m, SmoothField V (⋃ i, U i) g ∧
        (∀ i, Set.EqOn g (f i) (U i)) ∧
        ∀ h : B → Grass k m, (∀ i, Set.EqOn h (f i) (U i)) →
          Set.EqOn h g (⋃ i, U i)) ∧
    (∀ x : B, Function.Bijective
      (fun f : {f : B → Grass k m // SmoothField V Set.univ f} => f.val x) ↔
      ∀ f : B → Grass k m, SmoothField V Set.univ f → ∀ y, f y = f x) ∧
    (Subsingleton B → ∀ x : B, Function.Bijective
      (fun f : {f : B → Grass k m // SmoothField V Set.univ f} => f.val x)) := by sorry
end OMA.S_mo_266763_c2
