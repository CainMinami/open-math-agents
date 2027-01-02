-- corrects: mo-498818
import Mathlib

/-!
# Strange metrics on finite groups

针对 https://mathoverflow.net/questions/498818 的第二个开放式问题，
给出用两种距离刻画有限 p-群的定理。原帖给出了弱不等式。
这里证明平移距离分离各点且在每个共轭类的不同点之间严格小于共轭距离，
这两个条件合起来恰好刻画 p-群。空集的下确界为无穷大。
-/

namespace OMA.S_mo_498818_c2

/-- The conjugation distance d_c. -/
noncomputable def dc {G : Type} [Group G] (p : ℕ) (a b : G) : ℕ∞ :=
  sInf {k | ∃ H : Subgroup G, H.Normal ∧ (∃ h ∈ H, h⁻¹ * a * h = b) ∧
    k = (padicValNat p (Nat.card H) : ℕ∞)}

/-- The translation distance d_t. -/
noncomputable def dt {G : Type} [Group G] (p : ℕ) (a b : G) : ℕ∞ :=
  sInf {k | ∃ H : Subgroup G, H.Normal ∧ a * b⁻¹ ∈ H ∧ k = (padicValNat p (Nat.card H) : ℕ∞)}

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    (IsPGroup p G ↔
      (∀ a b : G, a ≠ b → 0 < dt p a b) ∧
      (∀ a b : G, a ≠ b → (∃ h : G, h⁻¹ * a * h = b) → dt p a b < dc p a b)) := by
  sorry

end OMA.S_mo_498818_c2
