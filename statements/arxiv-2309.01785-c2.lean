-- corrects: arxiv-2309.01785
import Mathlib

/-!
Products of involutions in symplectic groups over general fields (I), https://arxiv.org/abs/2309.01785
(Clément de Seguins Pazzis)
Question: over an infinite field of characteristic not 2, every element of `Sp(s)`, `s` of dimension `n > 2`, is a
product of four involutions if `4 ∣ n`, and of five involutions otherwise. "Whether the second part of the result is
optimal remains an open question."
Partial answer: a lower bound in the open case, dimension `n = 2 (2k + 1)`, i.e. `n ≡ 2 mod 4`.
1. Over any field of characteristic not 2, if the quadratic form `x ↦ s(x, g x)` of a matrix `g` has no nonzero
   isotropic vector, then `g` is not a product of three involutions of the symplectic group.
2. Over every ordered field (e.g. ℚ or ℝ), the standard matrix `J` is an element of the symplectic group that is not a
   product of three involutions. So there the number 5 of the paper cannot be lowered below 4.
Still open, and not settled here: whether 5 can be replaced by 4.
Modelling: `Sp(s)` is Mathlib's `Matrix.symplecticGroup (Fin (2k+1)) K`, with `s(x, y) = xᵀ J y`. An involution is an
element with `a * a = 1`; the identity is allowed, so products of fewer than three involutions are excluded too.
The parent stated the auxiliary Lemma 7.3 of the paper instead of this question.
We did not check whether this case is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2309_01785_c2

open Matrix

/-- `g` is a product of three involutions of the symplectic group `Sp_{2m}(K)`. -/
def IsProdThreeInvolutions {K : Type} [Field K] {m : ℕ} (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) : Prop :=
  ∃ a ∈ symplecticGroup (Fin m) K, ∃ b ∈ symplecticGroup (Fin m) K, ∃ c ∈ symplecticGroup (Fin m) K,
    a * a = 1 ∧ b * b = 1 ∧ c * c = 1 ∧ g = a * b * c

theorem main :
    (∀ (K : Type) [Field K] (k : ℕ) (g : Matrix (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) K),
      (2 : K) ≠ 0 →
      (∀ x : Fin (2 * k + 1) ⊕ Fin (2 * k + 1) → K, x ≠ 0 → x ⬝ᵥ (J (Fin (2 * k + 1)) K *ᵥ (g *ᵥ x)) ≠ 0) →
      ¬ IsProdThreeInvolutions g) ∧
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (k : ℕ),
      J (Fin (2 * k + 1)) K ∈ symplecticGroup (Fin (2 * k + 1)) K ∧
      ¬ IsProdThreeInvolutions (J (Fin (2 * k + 1)) K)) := by sorry

end OMA.S_arxiv_2309_01785_c2
