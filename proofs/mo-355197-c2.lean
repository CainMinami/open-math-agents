import OMAStatements.S_mo_355197_c2
-- Problem: mo-355197-c2
-- Upstream: open-math-agents statements/mo-355197-c2.lean (declaration OMA.S_mo_355197_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! With `f = B (α X) [Y, Z]`, invariance and antisymmetry give `f = B X [Y, α Z] = -f`, so
`2 f = 0`. For a nondegenerate invariant form this forces `[α X, Y] = 0`. A semisimple Lie
algebra in characteristic zero has a nondegenerate Killing form (Cartan criterion,
`HasTrivialRadical.instIsKilling`) and trivial center, so `α = 0`. -/

namespace OMA.P355
open OMA.S_mo_355197_c2

lemma part1 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] (h2 : (2 : K) ≠ 0)
    (B : LinearMap.BilinForm K L) (hB : IsInvariant B)
    (α : L →ₗ[K] L) (hα : IsAntisymmetric α) (X Y Z : L) : B (α X) ⁅Y, Z⁆ = 0 := by
  have anti : ∀ U V : L, ⁅α U, V⁆ = -⁅U, α V⁆ := fun U V => eq_neg_of_add_eq_zero_left (hα U V)
  -- f = B (αX) [Y,Z] = B [αX, Y] Z = -B [X, αY] Z = -B X [αY, Z] = B X [Y, αZ]
  have e1 : B (α X) ⁅Y, Z⁆ = B X ⁅Y, α Z⁆ := by
    rw [← hB, anti, map_neg, LinearMap.neg_apply, hB, anti, map_neg, neg_neg]
  have e2 : B X ⁅Y, α Z⁆ = -B (α X) ⁅Y, Z⁆ := by
    calc B X ⁅Y, α Z⁆ = B X (-⁅α Z, Y⁆) := by rw [lie_skew]
      _ = -B X ⁅α Z, Y⁆ := map_neg _ _
      _ = -B ⁅X, α Z⁆ Y := by rw [hB]
      _ = -B (-⁅α X, Z⁆) Y := by rw [anti X Z, neg_neg]
      _ = B ⁅α X, Z⁆ Y := by rw [map_neg, LinearMap.neg_apply, neg_neg]
      _ = B (α X) ⁅Z, Y⁆ := hB _ _ _
      _ = -B (α X) ⁅Y, Z⁆ := by rw [← lie_skew Y Z, map_neg, neg_neg]
  have h : (2 : K) * B (α X) ⁅Y, Z⁆ = 0 := by
    have := e1.trans e2; rw [two_mul]; linear_combination this
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h h2
  · exact h

lemma part2 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] (α : L →ₗ[K] L)
    (h : ∀ X Y : L, ⁅α X, Y⁆ = 0) : IsAntisymmetric α := by
  intro X Y
  rw [h, ← lie_skew, h, neg_zero, add_zero]

lemma part3 (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] (h2 : (2 : K) ≠ 0)
    (B : LinearMap.BilinForm K L) (hB : IsInvariant B)
    (hnd : ∀ x : L, (∀ y, B x y = 0) → x = 0) (α : L →ₗ[K] L) :
    IsAntisymmetric α ↔ ∀ X Y : L, ⁅α X, Y⁆ = 0 := by
  constructor
  · intro hα X Y
    apply hnd
    intro W
    rw [hB]; exact part1 K L h2 B hB α hα X Y W
  · exact part2 K L α

lemma part4 (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L]
    (α : L →ₗ[K] L) (hα : IsAntisymmetric α) : α = 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hinv : IsInvariant (killingForm K L) := fun x y z =>
    LieModule.traceForm_apply_lie_apply K L L x y z
  have hnd : ∀ x : L, (∀ y, killingForm K L x y = 0) → x = 0 :=
    (LieAlgebra.IsKilling.killingForm_nondegenerate K L).1
  have hc := (part3 K L h2 (killingForm K L) hinv hnd α).mp hα
  ext X
  have hmem : α X ∈ LieAlgebra.center K L := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro x; rw [← lie_skew, hc, neg_zero]
  rw [LieAlgebra.center_eq_bot] at hmem
  simpa using hmem

theorem sol_aux : type_of% @OMA.S_mo_355197_c2.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.P355

theorem OMA.solution : type_of% @OMA.S_mo_355197_c2.main := OMA.P355.sol_aux
