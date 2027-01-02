import OMAStatements.S_oeis_a356731_c2

open OMA.S_oeis_a356731_c2

namespace MordellCounterexample

/-- 在 2 处，x = 4X，y = 8Y + 4 给出 Y² + Y = X³ − 1。 -/
theorem atTwo : tateModel (-48) 2 = (⟨0, 0, 1, 0, -1⟩, 1) := by
  apply Prod.ext
  · apply WeierstrassCurve.ext <;> decide +kernel
  · decide +kernel

/-- 在 3 处，常数项仅含一个因子 3，为 II 型。 -/
theorem atThree : tateModel (-48) 3 = (mordell (-48), 1) := by
  apply Prod.ext
  · apply WeierstrassCurve.ext <;> decide +kernel
  · decide +kernel

theorem value : a 48 = 243 := by
  have hΔ : (mordell (-48)).Δ.natAbs = 995328 := by decide +kernel
  have primes : Nat.primeFactors 995328 = {2, 3} := by decide +kernel
  have h₂ : localExponent (-48) 2 = 0 := by
    unfold localExponent
    rw [atTwo]
    decide +kernel
  have h₃ : localExponent (-48) 3 = 5 := by
    unfold localExponent
    rw [atThree]
    decide +kernel
  change OMA.S_oeis_a356731_c2.conductor (-48) = 243
  unfold OMA.S_oeis_a356731_c2.conductor
  rw [hΔ, primes, Finset.prod_insert (by decide), Finset.prod_singleton, h₂, h₃]
  norm_num

end MordellCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356731_c2.main) := by
  intro h
  have hd := (h 48 (by decide)).2.1
  rw [MordellCounterexample.value] at hd
  exact (by decide : ¬ (36 ∣ 243 : Prop)) hd
