-- corrects: mo-242004
import Mathlib

/-!
MathOverflow 242004，含原帖的 g = 2 例子。
用紧连通复曲线上全纯一形式空间的维数定义亏格。
H 是曲面与微分的同构类集合。赋予粗模空间的 Zariski 拓扑，
局部闭层的代数维数取其闭包的 Krull 维数。
假设标准的零因子定理（含同构不变性）、不可约性、局部闭性和题给的层维数。
零截面同底空间，维数为 3g - 3，单独用 none 表示，不计入原帖的求和。
不预设环境维数或任何一层的开性。
-/

namespace OMA.S_mo_242004_c2

open scoped Manifold ContDiff ENat
open Set

structure Surface where
  X : Type
  [top : TopologicalSpace X]
  [haus : T2Space X]
  [compact : CompactSpace X]
  [connected : ConnectedSpace X]
  [charts : ChartedSpace ℂ X]
  [complexStructure : IsManifold 𝓘(ℂ, ℂ) ∞ X]

instance (C : Surface) : TopologicalSpace C.X := C.top
instance (C : Surface) : ChartedSpace ℂ C.X := C.charts

/- w y 存储在 y 的首选坐标下的系数。换到 x 的坐标时乘上过渡映射的导数。 -/
noncomputable def coeff (C : Surface) (w : C.X → ℂ) (x : C.X) : ℂ → ℂ := fun z =>
  let y := (chartAt ℂ x).symm z
  w y * deriv (fun t => chartAt ℂ y ((chartAt ℂ x).symm t)) z

noncomputable def forms (C : Surface) : Submodule ℂ (C.X → ℂ) where
  carrier := {w | ∀ x, AnalyticOnNhd ℂ (coeff C w x) (chartAt ℂ x).target}
  zero_mem' := by
    intro x
    rw [show coeff C 0 x = fun _ => 0 by funext z; simp [coeff]]
    exact analyticOnNhd_const
  add_mem' := by
    intro w v hw hv x
    rw [show coeff C (w + v) x = coeff C w x + coeff C v x by
      funext z; simp [coeff, add_mul]]
    exact (hw x).add (hv x)
  smul_mem' := by
    intro c w hw x
    rw [show coeff C (c • w) x = c • coeff C w x by
      funext z; simp [coeff, mul_assoc]]
    exact (hw x).const_smul

structure Differential (g : ℕ) where
  C : Surface
  genus : Nonempty (Module.Basis (Fin g) ℂ (forms C))
  w : forms C

def Isom {g : ℕ} (P Q : Differential g) : Prop :=
  ∃ e : P.C.X ≃ Q.C.X,
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e ∧
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm ∧
    ∀ x, P.w.val x = Q.w.val (e x) *
      deriv (fun z => chartAt ℂ (e x) (e ((chartAt ℂ x).symm z))) (chartAt ℂ x x)

def H (g : ℕ) := Quot (@Isom g)

def point {g : ℕ} (P : Differential g) : H g := Quot.mk _ P

abbrev Profile (g : ℕ) := Option (Nat.Partition (2*g-2))

noncomputable def zeroOrder {g : ℕ} (P : Differential g) (x : P.C.X) : ℕ :=
  analyticOrderNatAt (coeff P.C P.w.val x) (chartAt ℂ x x)

def HasProfile {g : ℕ} (P : Differential g) : Profile g → Prop
  | none => P.w = 0
  | some p => P.w ≠ 0 ∧ ∃ Z : Finset P.C.X,
      (∀ x, x ∈ Z ↔ P.w.val x = 0) ∧ Z.val.map (zeroOrder P) = p.parts

def stratum (g : ℕ) (i : Profile g) : Set (H g) :=
  {q | ∃ P : Differential g, point P = q ∧ HasProfile P i}

def principal (g : ℕ) : Nat.Partition (2*g-2) where
  parts := Multiset.replicate (2*g-2) 1
  parts_pos := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact Nat.zero_lt_one
  parts_sum := by simp

noncomputable def dim {g : ℕ} [TopologicalSpace (H g)] (S : Set (H g)) : WithBot ℕ∞ :=
  topologicalKrullDim (closure S : Set (H g))

theorem main : ∀ (g : ℕ), 2 ≤ g →
    ∀ [TopologicalSpace (H g)] [IrreducibleSpace (H g)],
    ∀ profile : H g → Profile g,
    (∀ P : Differential g, HasProfile P (profile (point P))) →
    (∀ i, IsLocallyClosed (stratum g i)) →
    dim (stratum g none) = ↑(3*g-3 : ℕ) →
    (∀ p : Nat.Partition (2*g-2), dim (stratum g (some p)) = ↑(2*g+p.parts.card-1 : ℕ)) →
    (∀ i, stratum g i = {q | profile q = i}) ∧
    (∀ i, IsOpen (stratum g i) ↔ i = some (principal g)) ∧
    Dense (stratum g (some (principal g))) ∧
    dim (stratum g (some (principal g))) = dim (Set.univ : Set (H g)) ∧
    dim (Set.univ : Set (H g)) = ↑(4*g-3 : ℕ) ∧
    (∀ i, i ≠ some (principal g) → dim (stratum g i) < dim (Set.univ : Set (H g))) ∧
    dim (Set.univ : Set (H g)) <
      ∑ p : Nat.Partition (2*g-2), dim (stratum g (some p)) := by sorry

end OMA.S_mo_242004_c2
