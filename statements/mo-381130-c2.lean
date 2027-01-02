-- corrects: mo-381130
import Mathlib

/-!
# 固定流形与 Lie 群的正则商
https://mathoverflow.net/questions/381130

用 M 上不变光滑实函数的 ℝ-代数同构类组织所有正则光滑商。商投影是满射浸没（surjective submersion），
纤维恰为轨道。两个底空间及其维数可以独立变化。分类对象是商的微分同胚类，
不要求微分同胚提升为作用的共轭。结论也适用于非紧连通群的自由主作用。
-/

namespace OMA.S_mo_381130_c2

open scoped Manifold ContDiff

noncomputable def invariants {G M : Type} [Monoid G]
    [TopologicalSpace M] (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] (a : MulAction G M) :
    Subalgebra ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ where
  carrier := {f | ∀ g x, f (a.smul g x) = f x}
  algebraMap_mem' _ _ _ := rfl
  add_mem' {_f _h} hf hh g x := congrArg₂ (· + ·) (hf g x) (hh g x)
  mul_mem' {_f _h} hf hh g x := congrArg₂ (· * ·) (hf g x) (hh g x)

structure Regular {G M B : Type} [Monoid G] [TopologicalSpace M] [TopologicalSpace B]
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M] [ChartedSpace F B]
    (a : MulAction G M) (p : M → B) : Prop where
  onto : Function.Surjective p
  submersion : Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p
  orbits : ∀ x y, p x = p y ↔ ∃ g, a.smul g x = y

theorem main :
    ∀ (G M L E : Type) [Group G] [TopologicalSpace G] [T2Space G] [ConnectedSpace G]
      [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
      [ChartedSpace L G] [LieGroup 𝓘(ℝ, L) ∞ G]
      [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ParacompactSpace M]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (a b : MulAction G M),
    ContMDiff (𝓘(ℝ, L).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : G × M => a.smul z.1 z.2) →
    ContMDiff (𝓘(ℝ, L).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : G × M => b.smul z.1 z.2) →
    ∀ (B C : Type) (m n : ℕ) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
      [ChartedSpace (Fin m → ℝ) B] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ B]
      [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
      [ChartedSpace (Fin n → ℝ) C] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ C]
      (p : M → B) (q : M → C),
    Regular E (Fin m → ℝ) a p → Regular E (Fin n → ℝ) b q →
    (Nonempty (Diffeomorph 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) B C ∞) ↔
      Nonempty (invariants E a ≃ₐ[ℝ] invariants E b)) ∧
    ∀ e : invariants E a ≃ₐ[ℝ] invariants E b,
      ∃! d : Diffeomorph 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) B C ∞,
        ∀ (f : invariants E a) (x y : M), d (p x) = q y → (e f).val y = f.val x := by sorry

end OMA.S_mo_381130_c2
