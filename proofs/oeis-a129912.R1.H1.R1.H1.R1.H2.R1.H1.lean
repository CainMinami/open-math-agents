import OMAReductions.R_oeis_a129912_R1_H1_R1_H1_R1_H2_R1

/-! A common witness 360 = 2 · 6 · 30 for all surviving primes. -/
open OMA.S_oeis_a129912

section
local instance (priority := 2000) (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem remaining : ∀ i : Fin 300,
    let p := 301 + i.val
    p % 6 = 1 → p.Prime → ¬ (p-2).Prime → ¬ (p-6).Prime →
    ¬ (p-12).Prime → ¬ (p-30).Prime → ((p : ℤ)-360).natAbs.Prime := by
  decide +kernel
end

theorem OMA.solution : OMA.R_oeis_a129912_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p hl hu hp _ hr h
  refine ⟨360, ⟨{1,2,3}, ?_⟩, Or.inr ⟨((p:ℤ)-360).natAbs, ?_, by omega, rfl⟩⟩
  · norm_num [OMA.S_oeis_a129912.primorial, Finset.prod_range_succ,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  · have hh := remaining ⟨p-301, by omega⟩
    dsimp only at hh
    rw [show 301 + (p-301) = p by omega] at hh
    exact hh hr hp (h 2 (by simp)) (h 6 (by simp)) (h 12 (by simp)) (h 30 (by simp))


