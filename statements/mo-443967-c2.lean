-- corrects: mo-443967
import Mathlib

/-!
https://mathoverflow.net/questions/443967

用剩余映射 ε 指定剩余域，用单射 ι 标识 G 与 1 + J。
在该分裂局部代数中，双模的 socle 正是左右都被 J 零化的元素组成的空间。

采用诱导表示的内部直和刻画。W 是限制到 H 后的子表示，所有平移张成 V，
且按左陪集各取一个平移得到独立族。要求 H 为真子群。
因此从诱导表示到 V 的自然映射 g ⊗ w ↦ ρ(g)w 是同构。
G 为有限群，任一非零向量的有限轨道张成不可约表示，故可取 V 有限维。
-/

namespace OMA.S_mo_443967_c2

theorem main : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [Ring R] [Finite R] [IsLocalRing R]
    [Algebra (ZMod p) R] (ε : R →ₐ[ZMod p] ZMod p)
    (hε : ∀ x, x ∈ Ring.jacobson R ↔ ε x = 0)
    (z : R) (hz : z ≠ 0)
    (hsoc : ∀ x : R, (∀ a ∈ Ring.jacobson R, a * x = 0 ∧ x * a = 0) ↔
      ∃ c : ZMod p, x = c • z)
    (G : Type) [Group G] (ι : G →* R) (hinj : Function.Injective ι)
    (hG : ∀ x, (∃ g, ι g = 1 + x) ↔ x ∈ Ring.jacobson R)
    (u : G) (hu : ι u = 1 + z) (hc : u ∈ commutator G)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hirr : Representation.IsIrreducible ρ) (hρ : ρ u ≠ 1),
    ∃ (S : Subring R) (H : Subgroup G), H < ⊤ ∧
      (∀ g : G, g ∈ H ↔ ι g - 1 ∈ Ring.jacobson R ∧ ι g - 1 ∈ S) ∧
      ∃ W : Subrepresentation (ρ.comp H.subtype),
        W.toSubmodule ≠ ⊥ ∧
        (⨆ g : G, W.toSubmodule.map (ρ g)) = ⊤ ∧
        iSupIndep (fun q : G ⧸ H => W.toSubmodule.map (ρ q.out)) := by sorry

end OMA.S_mo_443967_c2
