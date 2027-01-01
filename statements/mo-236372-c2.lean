-- corrects: mo-236372
import Mathlib

/-!
原题 https://mathoverflow.net/questions/236372 询问这类群的结构。
超可解性用全群正规子群构成的有限上升列表示，逐层在商群中要求像为循环群。
允许重复项，故有限列可在到达全群后保持常值。
-/

namespace OMA.S_mo_236372_c2

def Supersolvable (G : Type) [Group G] : Prop :=
  ∃ (H : ℕ → Subgroup G) (hn : ∀ i, (H i).Normal),
    H 0 = ⊥ ∧ Monotone H ∧ (∃ n, H n = ⊤) ∧
    ∀ i, letI := hn i
         IsCyclic ((H (i + 1)).map (QuotientGroup.mk' (H i)))

theorem main : ∀ (G : Type) [Group G] [Finite G] (a b : G) (k : ℕ),
    Supersolvable G → 2 < 2 ^ k → orderOf a = 2 → orderOf b = 2 ^ k →
    Subgroup.closure ({a, b} : Set G) = ⊤ →
    Group.IsNilpotent (commutator G) ∧
    Nat.card (Abelianization G) ∣ 2 ^ (k + 1) ∧
    (∀ x : Abelianization G, x ^ (2 ^ k) = 1) ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ P : Sylow p G,
      (P : Subgroup G) ≤ commutator G ∧ (P : Subgroup G).Normal := by sorry

end OMA.S_mo_236372_c2
