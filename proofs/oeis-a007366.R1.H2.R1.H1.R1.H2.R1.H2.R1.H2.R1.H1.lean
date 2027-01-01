import OMAReductions.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a007366.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007366.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k x : ℕ, 1200 < k → k ≤ 2400 → 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →     25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →     {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

private theorem square_factor {p x : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ x) :
    p * (p - 1) ∣ x.totient := by
  have hd := Nat.totient_dvd_of_dvd h
  rw [Nat.totient_prime_pow hp (by decide)] at hd
  simpa using hd

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k x hk hu _ _ _ _ h25 _ h529 _ hset
  have hx : x.totient = k := by
    change x ∈ {m : ℕ | m.totient = k}
    rw [hset]
    exact Set.mem_insert _ _
  have h5 : 20 ∣ x.totient := square_factor (by decide : Nat.Prime 5) h25
  have h23 : 506 ∣ x.totient := square_factor (by decide : Nat.Prime 23) h529
  have hd := Nat.lcm_dvd h5 h23
  rw [hx, show Nat.lcm 20 506 = 5060 by decide] at hd
  have hk0 : 0 < k := Nat.lt_trans (by decide : 0 < 1200) hk
  exact (by decide : ¬ 5060 ≤ 2400) ((Nat.le_of_dvd hk0 hd).trans hu)
