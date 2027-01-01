import OMAReductions.R_mo_416945_R1

-- Step mo-416945.R1.H1: hypothesis H1 of reduction mo-416945.R1
-- Credit: @thatoneguy006
-- H1 := ∀ (p : ℕ) [Fact p.Prime] (α : ℤ_[p]), p % 2 = 0 → (∃ k : ℕ, 0 < k ∧ α ^ k = 1) →     α ≠ 1 → α ≠ -1 → ∀ b : ℕ, b < p →       Filter.Tendsto         (fun N : ℕ => (((Finset.range N).filter fun n => digit p α n = b).card : ℝ) / N)         Filter.atTop (nhds (1 / p))

theorem OMA.solution : OMA.R_mo_416945_R1.H1 := by
  have bits : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  intro p hp α he hu hpos hneg
  have prime : p.Prime := hp.out
  have hp2 : p = 2 := by
    have := prime.eq_two_or_odd
    omega
  subst p
  -- Squaring reduces even exponents. Reduction modulo four rules out
  -- the extra possibility of a square root of minus one.
  have roots : ∀ k : ℕ, 0 < k → ∀ y : ℤ_[2], y ^ k = 1 → y = 1 ∨ y = -1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk y hy
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hsq : (y ^ 2) ^ m = 1 := by
          rw [← pow_mul, two_mul, ← hm, hy]
        rcases ih m (by omega) (by omega) (y ^ 2) hsq with h | h
        · have hz : (y - 1) * (y + 1) = 0 := by
            calc
              _ = y ^ 2 - 1 := by ring
              _ = 0 := by rw [h, sub_self]
          rcases mul_eq_zero.mp hz with h' | h'
          · exact Or.inl (sub_eq_zero.mp h')
          · exact Or.inr (eq_neg_of_add_eq_zero_left h')
        · have noRoot : ∀ z : ZMod (2 ^ 2), z ^ 2 ≠ -1 := by decide
          apply False.elim
          apply noRoot (PadicInt.toZModPow 2 y)
          rw [← map_pow, h, map_neg, map_one]
      -- In odd degree the geometric sum reduces to an odd number of ones.
      · left
        have hone : PadicInt.toZMod y = 1 := by
          rcases bits (PadicInt.toZMod y) with z | o
          · have e := congrArg (PadicInt.toZMod (p := 2)) hy
            rw [map_pow, z, zero_pow hk.ne', map_one] at e
            exact (zero_ne_one e).elim
          · exact o
        have hz : (∑ i ∈ Finset.range k, y ^ i) * (y - 1) = 0 := by
          rw [geom_sum_mul, hy, sub_self]
        rcases mul_eq_zero.mp hz with z | z
        · have e := congrArg (PadicInt.toZMod (p := 2)) z
          have h0 : (k : ZMod 2) = 0 := by
            simpa [map_sum, hone] using e
          have hd := (ZMod.natCast_eq_zero_iff k 2).mp h0
          omega
        · exact sub_eq_zero.mp z
  obtain ⟨k, hk, hα⟩ := hu
  exact ((roots k hk α hα).elim hpos hneg).elim
