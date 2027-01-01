-- corrects: mo-384126
import Mathlib

/-!
MathOverflow 384126. 在 G 上取相容的左不变完备黎曼距离，使用其
proper 和测地性质。对称空间 G/K 上基点的轨道映射是 proper 的
（投影的纤维为紧子群的陪集）。下述形式也适用于其他具有这些性质的
实 Lie 群作用，无须使用秩或曲率。Γ 为离散子群，商空间紧性按
C 在轨道商 X/Γ 中的像表述。结论对每个有限对称生成集成立。
-/
namespace OMA.S_mo_384126_c2
open scoped Manifold ContDiff

/-- 集合中任意两点之间都有包含在集合中的单位速测地段。 -/
def Segments {Y : Type} [MetricSpace Y] (D : Set Y) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∃ f : ℝ → Y, f 0 = x ∧ f (dist x y) = y ∧
    (∀ t ∈ Set.Icc 0 (dist x y), f t ∈ D) ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y),
      dist (f s) (f t) = |s - t|

def words {H : Type} [Group H] (S : Set H) (g : H) : Set ℕ :=
  {n | ∃ l : List H, (∀ a ∈ l, a ∈ S) ∧ l.prod = g ∧ l.length = n}

def Generators {H : Type} [Group H] (S : Set H) : Prop :=
  S.Finite ∧ (∀ a ∈ S, a⁻¹ ∈ S) ∧ ∀ g : H, (words S g).Nonempty

noncomputable def wordDist {H : Type} [Group H] (S : Set H) (a b : H) : ℝ :=
  (sInf (words S (a⁻¹ * b)) : ℕ)

theorem main :
    ∀ {E G X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [ProperSpace G] [IsIsometricSMul G G]
      [MetricSpace X] [ProperSpace X] [MulAction G X] [ContinuousSMul G X]
      [IsIsometricSMul G X] (Γ : Subgroup G) [DiscreteTopology Γ]
      (C : Set X) (o : X),
      Segments (Set.univ : Set G) →
      IsProperMap (fun g : G => g • o) →
      o ∈ C → Segments C → (∀ γ : Γ, ∀ x ∈ C, (γ : G) • x ∈ C) →
      IsCompact (Quotient.mk (MulAction.orbitRel Γ X) '' C) →
      (∃ S : Set Γ, Generators S) ∧
      ∀ S : Set Γ, Generators S → ∃ L : ℝ, 1 ≤ L ∧ ∀ a b : Γ,
        wordDist S a b / L - 1 ≤ dist (a : G) (b : G) ∧
        dist (a : G) (b : G) ≤ L * wordDist S a b + 1 := by sorry

end OMA.S_mo_384126_c2
