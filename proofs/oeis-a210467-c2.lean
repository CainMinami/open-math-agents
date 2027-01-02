import OMAStatements.S_oeis_a210467_c2
import Mathlib.Tactic

open OMA.S_oeis_a210467_c2

private theorem primeTwo : prime 2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨d, hd⟩ h
  change d ∣ 2 at h
  change d = 1
  interval_cases d <;> norm_num at *

private theorem primeThree : prime 3 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨d, hd⟩ h
  change d ∣ 3 at h
  change d = 1
  interval_cases d <;> norm_num at *

private theorem primeFive : prime 5 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨d, hd⟩ h
  change d ∣ 5 at h
  change d = 1
  interval_cases d <;> norm_num at *

private theorem primeEleven : prime 11 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨d, hd⟩ h
  change d ∣ 11 at h
  change d = 1
  interval_cases d <;> norm_num at *

private theorem notPrimeEight : ¬ prime 8 := by
  intro h
  have htwo := h.2 (⟨2, by decide⟩ : Fin 8) (by decide)
  exact (by decide : (2 : Nat) ≠ 1) htwo

private theorem notPrimeFourteen : ¬ prime 14 := by
  intro h
  have htwo := h.2 (⟨2, by decide⟩ : Fin 14) (by decide)
  exact (by decide : (2 : Nat) ≠ 1) htwo

private theorem noBetween (r : Nat) (hlo : 2 < r) (hhi : r < 5) : ¬ p32 r := by
  interval_cases r <;> norm_num [p32]

private theorem twoLeast {n : Nat} (h : works n 2) : least n 2 := by
  refine ⟨h, ?_⟩
  intro r hr
  exact hr.1.1.1

theorem OMA.solution : type_of% @OMA.S_oeis_a210467_c2.main := by
  have htwo : p32 2 := ⟨primeTwo, by decide⟩
  have hfive : p32 5 := ⟨primeFive, by decide⟩
  have hleastTwo : least 2 2 := by
    apply twoLeast
    refine ⟨htwo, 5, by decide, hfive, noBetween, 5, by decide, by decide, hfive, ?_⟩
    intro y hlo hhi hy
    change 4 < y at hlo
    change y < 10 at hhi
    interval_cases y <;> norm_num [p32, notPrimeEight] at *
  have hleastThree : least 3 2 := by
    apply twoLeast
    refine ⟨htwo, 5, by decide, hfive, noBetween, 11, by decide, by decide,
      ⟨primeEleven, by decide⟩, ?_⟩
    intro y hlo hhi hy
    change 6 < y at hlo
    change y < 15 at hhi
    interval_cases y <;> norm_num [p32, notPrimeEight, notPrimeFourteen] at *
  have hnext : nextPrime 2 3 := by
    refine ⟨by decide, primeThree, ?_⟩
    intro r hr _
    omega
  refine ⟨hleastTwo, hleastThree, hnext, ?_⟩
  intro h
  rcases h 2 2 3 (by decide) hleastTwo hnext with hgap | hgap <;> norm_num at hgap
