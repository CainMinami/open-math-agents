-- corrects: arxiv-1809.07191
import Mathlib

/-!
# Cancellation of torsion summands, and its failure for free groups of infinite rank

Source: https://arxiv.org/abs/1809.07191 (Characterizations of Cancellable Groups)
Credit: @pankajarm, and the source authors Matthew Harrison-Trainor and Meng-Che Ho

An abelian group A is cancellable when A ⊕ G ≅ A ⊕ H implies G ≅ H. The paper asks for the exact
complexity (conjectured Π¹₂ m-complete) of the cancellation property for countable abelian groups.
This is a background result, not the complexity question: (1) every torsion-free A cancels against
torsion groups, i.e. A ⊕ G ≅ A ⊕ H with G, H torsion implies G ≅ H; (2) the free abelian group of
countable rank ℕ →₀ ℤ is not cancellable, since its sum with ℤ is isomorphic to its sum with 0.
The Π¹₂ upper bound and Π¹₂ hardness are not covered.
-/

namespace OMA.S_arxiv_1809_07191_c2

/-- No nonzero element of finite order. -/
def TorsionFree (A : Type) [AddCommGroup A] : Prop :=
  ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0

/-- Every element has finite order. -/
def IsTorsion (G : Type) [AddCommGroup G] : Prop :=
  ∀ g : G, ∃ n : ℕ, n ≠ 0 ∧ n • g = 0

theorem main :
    (∀ (A G H : Type) [AddCommGroup A] [AddCommGroup G] [AddCommGroup H],
        TorsionFree A → IsTorsion G → IsTorsion H →
        Nonempty ((A × G) ≃+ (A × H)) → Nonempty (G ≃+ H)) ∧
      Nonempty (((ℕ →₀ ℤ) × ℤ) ≃+ ((ℕ →₀ ℤ) × PUnit)) ∧
      IsEmpty (ℤ ≃+ PUnit) := by
  sorry

end OMA.S_arxiv_1809_07191_c2
