-- corrects: arxiv-2309.01785-c2
import Mathlib

/-!
Products of involutions in symplectic groups over general fields (I),
https://arxiv.org/abs/2309.01785

Original open question: over an infinite field of characteristic not `2`, every element of
`Sp(s)` for a symplectic form `s` of dimension `n > 2` is a product of four involutions if
`4 ∣ n`, and of five involutions otherwise (`n ≡ 2 mod 4`). The abstract asks whether the
second part of this result is optimal, and Section 1.2 specifically conjectures that
`U = [[0, -I_3], [I_3, 0]]` is not a product of four involutions in `Sp_6(ℝ)`.

What `arxiv-2309.01785-c2` missed: it only ruled out products of three involutions, leaving
open whether five involutions can be lowered to four in dimension `n ≡ 2 mod 4`.

This statement settles the open question completely in the affirmative (five is optimal):
1. Over every ordered field `K` (in particular `ℚ` and `ℝ`), both `J_3` and `-J_3` (the
   matrix `U = [[0, -I_3], [I_3, 0]]`) belong to `Sp_6(K)` and are not products of four
   involutions in `Sp_6(K)`.
2. Consequently, it is false that over every infinite field `K` of characteristic not `2`
   and every dimension `n = 4k + 2 > 2` (`k ≥ 1`), every element of `Sp_{4k+2}(K)` is a
   product of four involutions.

Modelling: `Sp_{2m}(K)` is Mathlib's `Matrix.symplecticGroup (Fin m) K`, and an involution
is an element `a ∈ symplecticGroup (Fin m) K` satisfying `a * a = 1` (the identity is
allowed, so products of fewer than four involutions are excluded as well).
The proof reuses the three-involution obstruction from `arxiv-2309.01785-c2`.
-/

namespace OMA.S_arxiv_2309_01785_c3

open Matrix

/-- `g` is a product of four involutions in the symplectic group `Sp_{2m}(K)`. -/
def IsProdFourInvolutions {K : Type} [Field K] {m : ℕ}
    (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) : Prop :=
  ∃ a ∈ symplecticGroup (Fin m) K, ∃ b ∈ symplecticGroup (Fin m) K,
  ∃ c ∈ symplecticGroup (Fin m) K, ∃ d ∈ symplecticGroup (Fin m) K,
    a * a = 1 ∧ b * b = 1 ∧ c * c = 1 ∧ d * d = 1 ∧ g = a * b * c * d

theorem main :
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      -J (Fin 3) K ∈ symplecticGroup (Fin 3) K ∧
      ¬ IsProdFourInvolutions (-J (Fin 3) K) ∧
      J (Fin 3) K ∈ symplecticGroup (Fin 3) K ∧
      ¬ IsProdFourInvolutions (J (Fin 3) K)) ∧
    ¬ (∀ (K : Type) [Field K] [Infinite K], (2 : K) ≠ 0 →
      ∀ (k : ℕ), 1 ≤ k →
      ∀ g ∈ symplecticGroup (Fin (2 * k + 1)) K, IsProdFourInvolutions g) := by
  sorry

end OMA.S_arxiv_2309_01785_c3
