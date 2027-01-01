-- corrects: mo-164333
import Mathlib

/-!
# 自由 pro-p 群中连续自同构的可能阶

https://mathoverflow.net/questions/164333

给出仅依赖 d、n、p 的充要条件。固定一个有限 p 群 P 检测所有较小正幂，
对每个有限 p 群 Q 分别在有限函数群中检验。两组坐标函数必须由成对的
投影生成，即在 P 和 Q 上使用同一组群字。无需事先选取相容的群字。
-/

namespace OMA.S_mo_164333_c2

structure TestGroup (p : ℕ) where
  carrier : Type
  grp : Group carrier
  fin : Finite carrier
  isp : @IsPGroup p carrier grp

instance {p : ℕ} (P : TestGroup p) : Group P.carrier := P.grp
instance {p : ℕ} (P : TestGroup p) : Finite P.carrier := P.fin
instance {p : ℕ} (P : TestGroup p) : TopologicalSpace P.carrier := ⊥
instance {p : ℕ} (P : TestGroup p) : DiscreteTopology P.carrier := ⟨rfl⟩

/-- 对紧 Hausdorff 拓扑群，有限 p 群的连续表示分离点刻画 pro-p 性质。 -/
def SeparatedByP (p : ℕ) (F : Type) [Group F] [TopologicalSpace F] : Prop :=
  ∀ x y : F, x ≠ y → ∃ P : TestGroup p, ∃ f : F →* P.carrier, Continuous f ∧ f x ≠ f y

/-- b 拓扑生成 F，且对任意 pro-p 群具有自由基的泛性质。 -/
def FreeBasis (p : ℕ) {d : ℕ} {F : Type} [Group F] [TopologicalSpace F]
    (b : Fin d → F) : Prop :=
  SeparatedByP p F ∧ DenseRange (FreeGroup.lift b) ∧
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G], SeparatedByP p G → ∀ v : Fin d → G,
      ∃! f : F →* G, Continuous f ∧ ∀ i, f (b i) = v i

/-- 在两个有限函数群的直积中，由对应的坐标投影生成的子群。 -/
def projections (d : ℕ) (A B : Type) [Group A] [Group B] :
    Subgroup (((Fin d → A) → A) × ((Fin d → B) → B)) :=
  Subgroup.closure (Set.range fun i : Fin d => (fun x => x i, fun y => y i))

def finiteCriterion (d n p : ℕ) : Prop :=
  ∃ P : TestGroup p, ∀ Q : TestGroup p,
    ∃ (s : (Fin d → P.carrier) → (Fin d → P.carrier))
      (t : (Fin d → Q.carrier) → (Fin d → Q.carrier)),
      (∀ i, (fun x => s x i, fun y => t y i) ∈ projections d P.carrier Q.carrier) ∧
      s^[n] = id ∧ t^[n] = id ∧ ∀ m : ℕ, m < n → 0 < m → s^[m] ≠ id

theorem main :
    ∀ (d n p : ℕ), p.Prime → 0 < n →
    ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
      [CompactSpace F] [T2Space F] (b : Fin d → F), FreeBasis p b →
      ((∃ f : MulAut F, Continuous f ∧ Continuous f.symm ∧ orderOf f = n) ↔
        finiteCriterion d n p) := by
  sorry

end OMA.S_mo_164333_c2
