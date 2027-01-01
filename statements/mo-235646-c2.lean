-- corrects: mo-235646
import Mathlib

/-!
原题 https://mathoverflow.net/questions/235646 询问商群自同构提升问题的研究范围。
这里给出一般扩张的截面判据，并对阿贝尔核的分裂扩张给出只涉及作用的判据。
阿贝尔扩张的相关文献见 Passi, Singh, Yadav, Automorphisms of abelian group
extensions, https://arxiv.org/abs/0911.4250 。
-/

namespace OMA.S_mo_235646_c2

variable {G : Type} [Group G] (N : Subgroup G) [N.Characteristic]

def Lifts (φ : (G ⧸ N) ≃* (G ⧸ N)) : Prop :=
  ∃ F : G ≃* G, ∀ x, QuotientGroup.mk' N (F x) = φ (QuotientGroup.mk' N x)

/-- 两组代表元诱导的共轭作用由 β 交织。 -/
def Compatible (s t : (G ⧸ N) → G) (β : N ≃* N) : Prop :=
  ∀ q (n m : N), s q * n.val = m.val * s q →
    t q * (β n).val = (β m).val * t q

/-- 两组代表元的乘法因子由同一个 β 对应。 -/
def SameFactors (s t : (G ⧸ N) → G) (β : N ≃* N) : Prop :=
  ∀ q r (n : N), s q * s r = n.val * s (q * r) →
    t q * t r = (β n).val * t (q * r)

theorem main :
    ∀ (H : Type) [Group H] [Finite H] (K : Subgroup H) [K.Characteristic]
      (φ : (H ⧸ K) ≃* (H ⧸ K)) (s : (H ⧸ K) → H),
      (∀ q, QuotientGroup.mk' K (s q) = q) →
      (Lifts K φ ↔ ∃ (β : K ≃* K) (t : (H ⧸ K) → H),
        (∀ q, QuotientGroup.mk' K (t q) = φ q) ∧
        Compatible K s t β ∧ SameFactors K s t β) ∧
      ((∀ a b : K, a * b = b * a) → (∀ q r, s (q * r) = s q * s r) →
        (Lifts K φ ↔ ∃ β : K ≃* K, Compatible K s (s ∘ φ) β)) := by
  sorry

end OMA.S_mo_235646_c2
