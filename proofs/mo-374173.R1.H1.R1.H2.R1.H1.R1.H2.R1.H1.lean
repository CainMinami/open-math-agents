import OMAReductions.R_mo_374173_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open Finset

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_374173_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hset1 hset2 hprod hfive
  interval_cases k
  · use 19, 11
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 19 306 = 2 := by decide
    have hd0 : 306 % 19 = 2 := by decide
    have hd1 : 306 / 19 % 19 = 16 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 19 306), (f i).choose (306 / 19 ^ i % 19)) = (f 0).choose 2 * (f 1).choose 16 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 2
    · have hz : (f 0).choose 2 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 16
    · have hz : (f 1).choose 16 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 17, ∀ a1 : Fin 3, ((2 + a0.1).choose 2 * (16 + a1.1).choose a1.1) % 19 ≠ 11 := by decide
    have ia0 : f 0 - 2 < 17 := by have hfu := hf 0; omega
    have e0 : f 0 = 2 + (f 0 - 2) := by omega
    have ia1 : f 1 - 16 < 3 := by have hfu := hf 1; omega
    have e1 : f 1 = 16 + (f 1 - 16) := by omega
    have hne := hdec ⟨f 0 - 2, ia0⟩ ⟨f 1 - 16, ia1⟩
    have hs1 : (16 + (f 1 - 16)).choose 16 = (16 + (f 1 - 16)).choose (f 1 - 16) := by
      have hk : f 1 - 16 ≤ 16 + (f 1 - 16) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 16 + (f 1 - 16) - (f 1 - 16) = 16 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · use 19, 5
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 19 307 = 2 := by decide
    have hd0 : 307 % 19 = 3 := by decide
    have hd1 : 307 / 19 % 19 = 16 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 19 307), (f i).choose (307 / 19 ^ i % 19)) = (f 0).choose 3 * (f 1).choose 16 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 3
    · have hz : (f 0).choose 3 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 16
    · have hz : (f 1).choose 16 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 16, ∀ a1 : Fin 3, ((3 + a0.1).choose 3 * (16 + a1.1).choose a1.1) % 19 ≠ 5 := by decide
    have ia0 : f 0 - 3 < 16 := by have hfu := hf 0; omega
    have e0 : f 0 = 3 + (f 0 - 3) := by omega
    have ia1 : f 1 - 16 < 3 := by have hfu := hf 1; omega
    have e1 : f 1 = 16 + (f 1 - 16) := by omega
    have hne := hdec ⟨f 0 - 3, ia0⟩ ⟨f 1 - 16, ia1⟩
    have hs1 : (16 + (f 1 - 16)).choose 16 = (16 + (f 1 - 16)).choose (f 1 - 16) := by
      have hk : f 1 - 16 ≤ 16 + (f 1 - 16) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 16 + (f 1 - 16) - (f 1 - 16) = 16 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 7 (by decide) (by decide)) (by decide : 7 < (∏ i ∈ Finset.range (1 + Nat.log 7 308), if 308 / 7 ^ i % 7 = 0 then 1 else 7 - 308 / 7 ^ i % 7) + 2 → False)
  · exact absurd (hprod 31 (by decide) (by decide)) (by decide : 31 < (∏ i ∈ Finset.range (1 + Nat.log 31 309), if 309 / 31 ^ i % 31 = 0 then 1 else 31 - 309 / 31 ^ i % 31) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 310), 310 / 5 ^ i % 5 = 1)
  · use 19, 9
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 19 311 = 2 := by decide
    have hd0 : 311 % 19 = 7 := by decide
    have hd1 : 311 / 19 % 19 = 16 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 19 311), (f i).choose (311 / 19 ^ i % 19)) = (f 0).choose 7 * (f 1).choose 16 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 7
    · have hz : (f 0).choose 7 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 16
    · have hz : (f 1).choose 16 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 12, ∀ a1 : Fin 3, ((7 + a0.1).choose 7 * (16 + a1.1).choose a1.1) % 19 ≠ 9 := by decide
    have ia0 : f 0 - 7 < 12 := by have hfu := hf 0; omega
    have e0 : f 0 = 7 + (f 0 - 7) := by omega
    have ia1 : f 1 - 16 < 3 := by have hfu := hf 1; omega
    have e1 : f 1 = 16 + (f 1 - 16) := by omega
    have hne := hdec ⟨f 0 - 7, ia0⟩ ⟨f 1 - 16, ia1⟩
    have hs1 : (16 + (f 1 - 16)).choose 16 = (16 + (f 1 - 16)).choose (f 1 - 16) := by
      have hk : f 1 - 16 ≤ 16 + (f 1 - 16) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 16 + (f 1 - 16) - (f 1 - 16) = 16 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 312), 312 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 313), 313 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 314), 314 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 315), 315 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 79 (by decide) (by decide)) (by decide : 79 < (∏ i ∈ Finset.range (1 + Nat.log 79 316), if 316 / 79 ^ i % 79 = 0 then 1 else 79 - 316 / 79 ^ i % 79) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 317), 317 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 318), 318 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 319), 319 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 320), 320 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 7 (by decide) (by decide)) (by decide : 7 < (∏ i ∈ Finset.range (1 + Nat.log 7 321), if 321 / 7 ^ i % 7 = 0 then 1 else 7 - 321 / 7 ^ i % 7) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 322), 322 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 323), 323 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 324), 324 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 325), 325 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 109 (by decide) (by decide)) (by decide : 109 < (∏ i ∈ Finset.range (1 + Nat.log 109 326), if 326 / 109 ^ i % 109 = 0 then 1 else 109 - 326 / 109 ^ i % 109) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 327), 327 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 328), 328 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 329), 329 / 5 ^ i % 5 = 1)
  · use 11, 7
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 11 330 = 3 := by decide
    have hd0 : 330 % 11 = 0 := by decide
    have hd1 : 330 / 11 % 11 = 8 := by decide
    have hd2 : 330 / 11 ^ 2 % 11 = 2 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 11 330), (f i).choose (330 / 11 ^ i % 11)) = (f 0).choose 0 * (f 1).choose 8 * (f 2).choose 2 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1, hd2]
    by_cases h1 : f 1 < 8
    · have hz : (f 1).choose 8 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h2 : f 2 < 2
    · have hz : (f 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt h2
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 11, ∀ a1 : Fin 3, ∀ a2 : Fin 9, ((0 + a0.1).choose 0 * (8 + a1.1).choose a1.1 * (2 + a2.1).choose 2) % 11 ≠ 7 := by decide
    have ia0 : f 0 < 11 := hf 0
    have e0 : f 0 = 0 + f 0 := by omega
    have ia1 : f 1 - 8 < 3 := by have hfu := hf 1; omega
    have e1 : f 1 = 8 + (f 1 - 8) := by omega
    have ia2 : f 2 - 2 < 9 := by have hfu := hf 2; omega
    have e2 : f 2 = 2 + (f 2 - 2) := by omega
    have hne := hdec ⟨f 0, ia0⟩ ⟨f 1 - 8, ia1⟩ ⟨f 2 - 2, ia2⟩
    have hs1 : (8 + (f 1 - 8)).choose 8 = (8 + (f 1 - 8)).choose (f 1 - 8) := by
      have hk : f 1 - 8 ≤ 8 + (f 1 - 8) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 8 + (f 1 - 8) - (f 1 - 8) = 8 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, e2, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 83 (by decide) (by decide)) (by decide : 83 < (∏ i ∈ Finset.range (1 + Nat.log 83 331), if 331 / 83 ^ i % 83 = 0 then 1 else 83 - 331 / 83 ^ i % 83) + 2 → False)
  · exact absurd (hprod 37 (by decide) (by decide)) (by decide : 37 < (∏ i ∈ Finset.range (1 + Nat.log 37 332), if 332 / 37 ^ i % 37 = 0 then 1 else 37 - 332 / 37 ^ i % 37) + 2 → False)
  · exact absurd (hprod 37 (by decide) (by decide)) (by decide : 37 < (∏ i ∈ Finset.range (1 + Nat.log 37 333), if 333 / 37 ^ i % 37 = 0 then 1 else 37 - 333 / 37 ^ i % 37) + 2 → False)
  · exact absurd (hprod 7 (by decide) (by decide)) (by decide : 7 < (∏ i ∈ Finset.range (1 + Nat.log 7 334), if 334 / 7 ^ i % 7 = 0 then 1 else 7 - 334 / 7 ^ i % 7) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 335), 335 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 7 (by decide) (by decide)) (by decide : 7 < (∏ i ∈ Finset.range (1 + Nat.log 7 336), if 336 / 7 ^ i % 7 = 0 then 1 else 7 - 336 / 7 ^ i % 7) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 337), 337 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 338), 338 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 339), 339 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 340), 340 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 7 (by decide) (by decide)) (by decide : 7 < (∏ i ∈ Finset.range (1 + Nat.log 7 341), if 341 / 7 ^ i % 7 = 0 then 1 else 7 - 341 / 7 ^ i % 7) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 342), 342 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 343), 343 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 344), 344 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 345), 345 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 19 (by decide) (by decide)) (by decide : 19 < (∏ i ∈ Finset.range (1 + Nat.log 19 346), if 346 / 19 ^ i % 19 = 0 then 1 else 19 - 346 / 19 ^ i % 19) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 347), 347 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 348), 348 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 349), 349 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 350), 350 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 19 (by decide) (by decide)) (by decide : 19 < (∏ i ∈ Finset.range (1 + Nat.log 19 351), if 351 / 19 ^ i % 19 = 0 then 1 else 19 - 351 / 19 ^ i % 19) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 352), 352 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 353), 353 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 354), 354 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 19 (by decide) (by decide)) (by decide : 19 < (∏ i ∈ Finset.range (1 + Nat.log 19 355), if 355 / 19 ^ i % 19 = 0 then 1 else 19 - 355 / 19 ^ i % 19) + 2 → False)
  · exact absurd (hprod 19 (by decide) (by decide)) (by decide : 19 < (∏ i ∈ Finset.range (1 + Nat.log 19 356), if 356 / 19 ^ i % 19 = 0 then 1 else 19 - 356 / 19 ^ i % 19) + 2 → False)
  · exact absurd (hprod 19 (by decide) (by decide)) (by decide : 19 < (∏ i ∈ Finset.range (1 + Nat.log 19 357), if 357 / 19 ^ i % 19 = 0 then 1 else 19 - 357 / 19 ^ i % 19) + 2 → False)
  · exact absurd (hprod 19 (by decide) (by decide)) (by decide : 19 < (∏ i ∈ Finset.range (1 + Nat.log 19 358), if 358 / 19 ^ i % 19 = 0 then 1 else 19 - 358 / 19 ^ i % 19) + 2 → False)
  · exact absurd (hprod 19 (by decide) (by decide)) (by decide : 19 < (∏ i ∈ Finset.range (1 + Nat.log 19 359), if 359 / 19 ^ i % 19 = 0 then 1 else 19 - 359 / 19 ^ i % 19) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 360), 360 / 5 ^ i % 5 = 1)
  · use 11, 2
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 11 361 = 3 := by decide
    have hd0 : 361 % 11 = 9 := by decide
    have hd1 : 361 / 11 % 11 = 10 := by decide
    have hd2 : 361 / 11 ^ 2 % 11 = 2 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 11 361), (f i).choose (361 / 11 ^ i % 11)) = (f 0).choose 9 * (f 1).choose 10 * (f 2).choose 2 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1, hd2]
    by_cases h0 : f 0 < 9
    · have hz : (f 0).choose 9 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 10
    · have hz : (f 1).choose 10 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h2 : f 2 < 2
    · have hz : (f 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt h2
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 2, ∀ a1 : Fin 1, ∀ a2 : Fin 9, ((9 + a0.1).choose a0.1 * (10 + a1.1).choose a1.1 * (2 + a2.1).choose 2) % 11 ≠ 2 := by decide
    have ia0 : f 0 - 9 < 2 := by have hfu := hf 0; omega
    have e0 : f 0 = 9 + (f 0 - 9) := by omega
    have ia1 : f 1 - 10 < 1 := by have hfu := hf 1; omega
    have e1 : f 1 = 10 + (f 1 - 10) := by omega
    have ia2 : f 2 - 2 < 9 := by have hfu := hf 2; omega
    have e2 : f 2 = 2 + (f 2 - 2) := by omega
    have hne := hdec ⟨f 0 - 9, ia0⟩ ⟨f 1 - 10, ia1⟩ ⟨f 2 - 2, ia2⟩
    have hs0 : (9 + (f 0 - 9)).choose 9 = (9 + (f 0 - 9)).choose (f 0 - 9) := by
      have hk : f 0 - 9 ≤ 9 + (f 0 - 9) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 9 + (f 0 - 9) - (f 0 - 9) = 9 := by omega
      rw [← hsym, hn]
    have hs1 : (10 + (f 1 - 10)).choose 10 = (10 + (f 1 - 10)).choose (f 1 - 10) := by
      have hk : f 1 - 10 ≤ 10 + (f 1 - 10) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 10 + (f 1 - 10) - (f 1 - 10) = 10 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, e2, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 362), 362 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 363), 363 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 364), 364 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 365), 365 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 366), if 366 / 23 ^ i % 23 = 0 then 1 else 23 - 366 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 367), 367 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 368), 368 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 369), 369 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 370), 370 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 31 (by decide) (by decide)) (by decide : 31 < (∏ i ∈ Finset.range (1 + Nat.log 31 371), if 371 / 31 ^ i % 31 = 0 then 1 else 31 - 371 / 31 ^ i % 31) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 372), 372 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 373), 373 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 374), 374 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 375), 375 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 376), if 376 / 29 ^ i % 29 = 0 then 1 else 29 - 376 / 29 ^ i % 29) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 377), 377 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 378), 378 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 379), 379 / 5 ^ i % 5 = 1)
  · have hp380 := hprod 127 (by norm_num) (by decide)
    have hlog380 : 1 + Nat.log 127 380 = 2 := by decide
    have hd380a : 380 % 127 = 126 := by decide
    have hd380b : 380 / 127 % 127 = 2 := by decide
    rw [hlog380] at hp380
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd380a, hd380b] at hp380
    simp only [if_neg (by decide : ¬ (126 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0)] at hp380
    exact absurd hp380 (by decide)
  · have hp381 := hprod 127 (by norm_num) (by decide)
    have hlog381 : 1 + Nat.log 127 381 = 2 := by decide
    have hd381a : 381 % 127 = 0 := by decide
    have hd381b : 381 / 127 % 127 = 3 := by decide
    rw [hlog381] at hp381
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd381a, hd381b] at hp381
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (3 : ℕ) = 0)] at hp381
    exact absurd hp381 (by decide)
  · have hp382 := hprod 191 (by norm_num) (by decide)
    have hlog382 : 1 + Nat.log 191 382 = 2 := by decide
    have hd382a : 382 % 191 = 0 := by decide
    have hd382b : 382 / 191 % 191 = 2 := by decide
    rw [hlog382] at hp382
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd382a, hd382b] at hp382
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0)] at hp382
    exact absurd hp382 (by decide)
  · use 23, 5
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 383 = 2 := by decide
    have hd0 : 383 % 23 = 15 := by decide
    have hd1 : 383 / 23 % 23 = 16 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 383), (f i).choose (383 / 23 ^ i % 23)) = (f 0).choose 15 * (f 1).choose 16 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 15
    · have hz : (f 0).choose 15 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 16
    · have hz : (f 1).choose 16 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 8, ∀ a1 : Fin 7, ((15 + a0.1).choose a0.1 * (16 + a1.1).choose a1.1) % 23 ≠ 5 := by decide
    have ia0 : f 0 - 15 < 8 := by have hfu := hf 0; omega
    have e0 : f 0 = 15 + (f 0 - 15) := by omega
    have ia1 : f 1 - 16 < 7 := by have hfu := hf 1; omega
    have e1 : f 1 = 16 + (f 1 - 16) := by omega
    have hne := hdec ⟨f 0 - 15, ia0⟩ ⟨f 1 - 16, ia1⟩
    have hs0 : (15 + (f 0 - 15)).choose 15 = (15 + (f 0 - 15)).choose (f 0 - 15) := by
      have hk : f 0 - 15 ≤ 15 + (f 0 - 15) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 15 + (f 0 - 15) - (f 0 - 15) = 15 := by omega
      rw [← hsym, hn]
    have hs1 : (16 + (f 1 - 16)).choose 16 = (16 + (f 1 - 16)).choose (f 1 - 16) := by
      have hk : f 1 - 16 ≤ 16 + (f 1 - 16) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 16 + (f 1 - 16) - (f 1 - 16) = 16 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · use 23, 4
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 384 = 2 := by decide
    have hd0 : 384 % 23 = 16 := by decide
    have hd1 : 384 / 23 % 23 = 16 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 384), (f i).choose (384 / 23 ^ i % 23)) = (f 0).choose 16 * (f 1).choose 16 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 16
    · have hz : (f 0).choose 16 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 16
    · have hz : (f 1).choose 16 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 7, ∀ a1 : Fin 7, ((16 + a0.1).choose a0.1 * (16 + a1.1).choose a1.1) % 23 ≠ 4 := by decide
    have ia0 : f 0 - 16 < 7 := by have hfu := hf 0; omega
    have e0 : f 0 = 16 + (f 0 - 16) := by omega
    have ia1 : f 1 - 16 < 7 := by have hfu := hf 1; omega
    have e1 : f 1 = 16 + (f 1 - 16) := by omega
    have hne := hdec ⟨f 0 - 16, ia0⟩ ⟨f 1 - 16, ia1⟩
    have hs0 : (16 + (f 0 - 16)).choose 16 = (16 + (f 0 - 16)).choose (f 0 - 16) := by
      have hk : f 0 - 16 ≤ 16 + (f 0 - 16) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 16 + (f 0 - 16) - (f 0 - 16) = 16 := by omega
      rw [← hsym, hn]
    have hs1 : (16 + (f 1 - 16)).choose 16 = (16 + (f 1 - 16)).choose (f 1 - 16) := by
      have hk : f 1 - 16 ≤ 16 + (f 1 - 16) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 16 + (f 1 - 16) - (f 1 - 16) = 16 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 385), 385 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 43 (by decide) (by decide)) (by decide : 43 < (∏ i ∈ Finset.range (1 + Nat.log 43 386), if 386 / 43 ^ i % 43 = 0 then 1 else 43 - 386 / 43 ^ i % 43) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 387), 387 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 388), 388 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 389), 389 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 390), 390 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 391), if 391 / 23 ^ i % 23 = 0 then 1 else 23 - 391 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 392), 392 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 393), 393 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 394), 394 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 395), 395 / 5 ^ i % 5 = 1)
  · use 31, 2
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 31 396 = 2 := by decide
    have hd0 : 396 % 31 = 24 := by decide
    have hd1 : 396 / 31 % 31 = 12 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 31 396), (f i).choose (396 / 31 ^ i % 31)) = (f 0).choose 24 * (f 1).choose 12 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 24
    · have hz : (f 0).choose 24 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 12
    · have hz : (f 1).choose 12 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 7, ∀ a1 : Fin 19, ((24 + a0.1).choose a0.1 * (12 + a1.1).choose 12) % 31 ≠ 2 := by decide
    have ia0 : f 0 - 24 < 7 := by have hfu := hf 0; omega
    have e0 : f 0 = 24 + (f 0 - 24) := by omega
    have ia1 : f 1 - 12 < 19 := by have hfu := hf 1; omega
    have e1 : f 1 = 12 + (f 1 - 12) := by omega
    have hne := hdec ⟨f 0 - 24, ia0⟩ ⟨f 1 - 12, ia1⟩
    have hs0 : (24 + (f 0 - 24)).choose 24 = (24 + (f 0 - 24)).choose (f 0 - 24) := by
      have hk : f 0 - 24 ≤ 24 + (f 0 - 24) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 24 + (f 0 - 24) - (f 0 - 24) = 24 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 397), 397 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 398), 398 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 399), 399 / 5 ^ i % 5 = 1)
  · use 23, 6
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 400 = 2 := by decide
    have hd0 : 400 % 23 = 9 := by decide
    have hd1 : 400 / 23 % 23 = 17 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 400), (f i).choose (400 / 23 ^ i % 23)) = (f 0).choose 9 * (f 1).choose 17 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 9
    · have hz : (f 0).choose 9 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 17
    · have hz : (f 1).choose 17 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 14, ∀ a1 : Fin 6, ((9 + a0.1).choose 9 * (17 + a1.1).choose a1.1) % 23 ≠ 6 := by decide
    have ia0 : f 0 - 9 < 14 := by have hfu := hf 0; omega
    have e0 : f 0 = 9 + (f 0 - 9) := by omega
    have ia1 : f 1 - 17 < 6 := by have hfu := hf 1; omega
    have e1 : f 1 = 17 + (f 1 - 17) := by omega
    have hne := hdec ⟨f 0 - 9, ia0⟩ ⟨f 1 - 17, ia1⟩
    have hs1 : (17 + (f 1 - 17)).choose 17 = (17 + (f 1 - 17)).choose (f 1 - 17) := by
      have hk : f 1 - 17 ≤ 17 + (f 1 - 17) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 17 + (f 1 - 17) - (f 1 - 17) = 17 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 67 (by decide) (by decide)) (by decide : 67 < (∏ i ∈ Finset.range (1 + Nat.log 67 401), if 401 / 67 ^ i % 67 = 0 then 1 else 67 - 401 / 67 ^ i % 67) + 2 → False)
  · exact absurd (hprod 31 (by decide) (by decide)) (by decide : 31 < (∏ i ∈ Finset.range (1 + Nat.log 31 402), if 402 / 31 ^ i % 31 = 0 then 1 else 31 - 402 / 31 ^ i % 31) + 2 → False)
  · exact absurd (hprod 31 (by decide) (by decide)) (by decide : 31 < (∏ i ∈ Finset.range (1 + Nat.log 31 403), if 403 / 31 ^ i % 31 = 0 then 1 else 31 - 403 / 31 ^ i % 31) + 2 → False)
  · exact absurd (hprod 101 (by decide) (by decide)) (by decide : 101 < (∏ i ∈ Finset.range (1 + Nat.log 101 404), if 404 / 101 ^ i % 101 = 0 then 1 else 101 - 404 / 101 ^ i % 101) + 2 → False)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 405), if 405 / 29 ^ i % 29 = 0 then 1 else 29 - 405 / 29 ^ i % 29) + 2 → False)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 406), if 406 / 29 ^ i % 29 = 0 then 1 else 29 - 406 / 29 ^ i % 29) + 2 → False)
  · exact absurd (hprod 37 (by decide) (by decide)) (by decide : 37 < (∏ i ∈ Finset.range (1 + Nat.log 37 407), if 407 / 37 ^ i % 37 = 0 then 1 else 37 - 407 / 37 ^ i % 37) + 2 → False)
  · use 23, 3
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 408 = 2 := by decide
    have hd0 : 408 % 23 = 17 := by decide
    have hd1 : 408 / 23 % 23 = 17 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 408), (f i).choose (408 / 23 ^ i % 23)) = (f 0).choose 17 * (f 1).choose 17 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 17
    · have hz : (f 0).choose 17 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 17
    · have hz : (f 1).choose 17 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 6, ∀ a1 : Fin 6, ((17 + a0.1).choose a0.1 * (17 + a1.1).choose a1.1) % 23 ≠ 3 := by decide
    have ia0 : f 0 - 17 < 6 := by have hfu := hf 0; omega
    have e0 : f 0 = 17 + (f 0 - 17) := by omega
    have ia1 : f 1 - 17 < 6 := by have hfu := hf 1; omega
    have e1 : f 1 = 17 + (f 1 - 17) := by omega
    have hne := hdec ⟨f 0 - 17, ia0⟩ ⟨f 1 - 17, ia1⟩
    have hs0 : (17 + (f 0 - 17)).choose 17 = (17 + (f 0 - 17)).choose (f 0 - 17) := by
      have hk : f 0 - 17 ≤ 17 + (f 0 - 17) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 17 + (f 0 - 17) - (f 0 - 17) = 17 := by omega
      rw [← hsym, hn]
    have hs1 : (17 + (f 1 - 17)).choose 17 = (17 + (f 1 - 17)).choose (f 1 - 17) := by
      have hk : f 1 - 17 ≤ 17 + (f 1 - 17) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 17 + (f 1 - 17) - (f 1 - 17) = 17 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 41 (by decide) (by decide)) (by decide : 41 < (∏ i ∈ Finset.range (1 + Nat.log 41 409), if 409 / 41 ^ i % 41 = 0 then 1 else 41 - 409 / 41 ^ i % 41) + 2 → False)
  · exact absurd (hprod 41 (by decide) (by decide)) (by decide : 41 < (∏ i ∈ Finset.range (1 + Nat.log 41 410), if 410 / 41 ^ i % 41 = 0 then 1 else 41 - 410 / 41 ^ i % 41) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 411), if 411 / 23 ^ i % 23 = 0 then 1 else 23 - 411 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 412), if 412 / 23 ^ i % 23 = 0 then 1 else 23 - 412 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 413), if 413 / 23 ^ i % 23 = 0 then 1 else 23 - 413 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 414), if 414 / 23 ^ i % 23 = 0 then 1 else 23 - 414 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 83 (by decide) (by decide)) (by decide : 83 < (∏ i ∈ Finset.range (1 + Nat.log 83 415), if 415 / 83 ^ i % 83 = 0 then 1 else 83 - 415 / 83 ^ i % 83) + 2 → False)
  · have hp416 := hprod 139 (by norm_num) (by decide)
    have hlog416 : 1 + Nat.log 139 416 = 2 := by decide
    have hd416a : 416 % 139 = 138 := by decide
    have hd416b : 416 / 139 % 139 = 2 := by decide
    rw [hlog416] at hp416
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd416a, hd416b] at hp416
    simp only [if_neg (by decide : ¬ (138 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0)] at hp416
    exact absurd hp416 (by decide)
  · have hp417 := hprod 139 (by norm_num) (by decide)
    have hlog417 : 1 + Nat.log 139 417 = 2 := by decide
    have hd417a : 417 % 139 = 0 := by decide
    have hd417b : 417 / 139 % 139 = 3 := by decide
    rw [hlog417] at hp417
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd417a, hd417b] at hp417
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (3 : ℕ) = 0)] at hp417
    exact absurd hp417 (by decide)
  · use 11, 3
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 11 418 = 3 := by decide
    have hd0 : 418 % 11 = 0 := by decide
    have hd1 : 418 / 11 % 11 = 5 := by decide
    have hd2 : 418 / 11 ^ 2 % 11 = 3 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 11 418), (f i).choose (418 / 11 ^ i % 11)) = (f 0).choose 0 * (f 1).choose 5 * (f 2).choose 3 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1, hd2]
    by_cases h1 : f 1 < 5
    · have hz : (f 1).choose 5 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h2 : f 2 < 3
    · have hz : (f 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt h2
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec0 : ∀ b : Fin 11, ∀ a1 : Fin 6, ∀ a2 : Fin 8, ((0 + b.1).choose 0 * (5 + a1.1).choose 5 * (3 + a2.1).choose 3) % 11 ≠ 3 := by
      set_option maxRecDepth 8192 in decide
    have ia1 : f 1 - 5 < 6 := by have hfu := hf 1; omega
    have e1 : f 1 = 5 + (f 1 - 5) := by omega
    have ia2 : f 2 - 3 < 8 := by have hfu := hf 2; omega
    have e2 : f 2 = 3 + (f 2 - 3) := by omega
    have eA : f 0 = 0 + (f 0 - 0) := by omega
    have ib : f 0 - 0 < 11 := by have hfu := hf 0; omega
    have hne := hdec0 ⟨f 0 - 0, ib⟩ ⟨f 1 - 5, ia1⟩ ⟨f 2 - 3, ia2⟩
    rw [hprodEq, e1, e2, eA]
    simpa [Nat.ModEq] using hne
  · use 23, 5
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 419 = 2 := by decide
    have hd0 : 419 % 23 = 5 := by decide
    have hd1 : 419 / 23 % 23 = 18 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 419), (f i).choose (419 / 23 ^ i % 23)) = (f 0).choose 5 * (f 1).choose 18 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 5
    · have hz : (f 0).choose 5 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 18
    · have hz : (f 1).choose 18 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 18, ∀ a1 : Fin 5, ((5 + a0.1).choose 5 * (18 + a1.1).choose a1.1) % 23 ≠ 5 := by decide
    have ia0 : f 0 - 5 < 18 := by have hfu := hf 0; omega
    have e0 : f 0 = 5 + (f 0 - 5) := by omega
    have ia1 : f 1 - 18 < 5 := by have hfu := hf 1; omega
    have e1 : f 1 = 18 + (f 1 - 18) := by omega
    have hne := hdec ⟨f 0 - 5, ia0⟩ ⟨f 1 - 18, ia1⟩
    have hs1 : (18 + (f 1 - 18)).choose 18 = (18 + (f 1 - 18)).choose (f 1 - 18) := by
      have hk : f 1 - 18 ≤ 18 + (f 1 - 18) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 18 + (f 1 - 18) - (f 1 - 18) = 18 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · use 23, 8
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 420 = 2 := by decide
    have hd0 : 420 % 23 = 6 := by decide
    have hd1 : 420 / 23 % 23 = 18 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 420), (f i).choose (420 / 23 ^ i % 23)) = (f 0).choose 6 * (f 1).choose 18 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 6
    · have hz : (f 0).choose 6 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 18
    · have hz : (f 1).choose 18 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 17, ∀ a1 : Fin 5, ((6 + a0.1).choose 6 * (18 + a1.1).choose a1.1) % 23 ≠ 8 := by decide
    have ia0 : f 0 - 6 < 17 := by have hfu := hf 0; omega
    have e0 : f 0 = 6 + (f 0 - 6) := by omega
    have ia1 : f 1 - 18 < 5 := by have hfu := hf 1; omega
    have e1 : f 1 = 18 + (f 1 - 18) := by omega
    have hne := hdec ⟨f 0 - 6, ia0⟩ ⟨f 1 - 18, ia1⟩
    have hs1 : (18 + (f 1 - 18)).choose 18 = (18 + (f 1 - 18)).choose (f 1 - 18) := by
      have hk : f 1 - 18 ≤ 18 + (f 1 - 18) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 18 + (f 1 - 18) - (f 1 - 18) = 18 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · use 23, 11
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 421 = 2 := by decide
    have hd0 : 421 % 23 = 7 := by decide
    have hd1 : 421 / 23 % 23 = 18 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 421), (f i).choose (421 / 23 ^ i % 23)) = (f 0).choose 7 * (f 1).choose 18 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 7
    · have hz : (f 0).choose 7 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 18
    · have hz : (f 1).choose 18 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 16, ∀ a1 : Fin 5, ((7 + a0.1).choose 7 * (18 + a1.1).choose a1.1) % 23 ≠ 11 := by decide
    have ia0 : f 0 - 7 < 16 := by have hfu := hf 0; omega
    have e0 : f 0 = 7 + (f 0 - 7) := by omega
    have ia1 : f 1 - 18 < 5 := by have hfu := hf 1; omega
    have e1 : f 1 = 18 + (f 1 - 18) := by omega
    have hne := hdec ⟨f 0 - 7, ia0⟩ ⟨f 1 - 18, ia1⟩
    have hs1 : (18 + (f 1 - 18)).choose 18 = (18 + (f 1 - 18)).choose (f 1 - 18) := by
      have hk : f 1 - 18 ≤ 18 + (f 1 - 18) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 18 + (f 1 - 18) - (f 1 - 18) = 18 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 47 (by decide) (by decide)) (by decide : 47 < (∏ i ∈ Finset.range (1 + Nat.log 47 422), if 422 / 47 ^ i % 47 = 0 then 1 else 47 - 422 / 47 ^ i % 47) + 2 → False)
  · exact absurd (hprod 47 (by decide) (by decide)) (by decide : 47 < (∏ i ∈ Finset.range (1 + Nat.log 47 423), if 423 / 47 ^ i % 47 = 0 then 1 else 47 - 423 / 47 ^ i % 47) + 2 → False)
  · exact absurd (hprod 53 (by decide) (by decide)) (by decide : 53 < (∏ i ∈ Finset.range (1 + Nat.log 53 424), if 424 / 53 ^ i % 53 = 0 then 1 else 53 - 424 / 53 ^ i % 53) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 425), 425 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 61 (by decide) (by decide)) (by decide : 61 < (∏ i ∈ Finset.range (1 + Nat.log 61 426), if 426 / 61 ^ i % 61 = 0 then 1 else 61 - 426 / 61 ^ i % 61) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 427), 427 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 428), 428 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 429), 429 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 43 (by decide) (by decide)) (by decide : 43 < (∏ i ∈ Finset.range (1 + Nat.log 43 430), if 430 / 43 ^ i % 43 = 0 then 1 else 43 - 430 / 43 ^ i % 43) + 2 → False)
  · use 23, 2
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 431 = 2 := by decide
    have hd0 : 431 % 23 = 17 := by decide
    have hd1 : 431 / 23 % 23 = 18 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 431), (f i).choose (431 / 23 ^ i % 23)) = (f 0).choose 17 * (f 1).choose 18 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 17
    · have hz : (f 0).choose 17 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 18
    · have hz : (f 1).choose 18 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 6, ∀ a1 : Fin 5, ((17 + a0.1).choose a0.1 * (18 + a1.1).choose a1.1) % 23 ≠ 2 := by decide
    have ia0 : f 0 - 17 < 6 := by have hfu := hf 0; omega
    have e0 : f 0 = 17 + (f 0 - 17) := by omega
    have ia1 : f 1 - 18 < 5 := by have hfu := hf 1; omega
    have e1 : f 1 = 18 + (f 1 - 18) := by omega
    have hne := hdec ⟨f 0 - 17, ia0⟩ ⟨f 1 - 18, ia1⟩
    have hs0 : (17 + (f 0 - 17)).choose 17 = (17 + (f 0 - 17)).choose (f 0 - 17) := by
      have hk : f 0 - 17 ≤ 17 + (f 0 - 17) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 17 + (f 0 - 17) - (f 0 - 17) = 17 := by omega
      rw [← hsym, hn]
    have hs1 : (18 + (f 1 - 18)).choose 18 = (18 + (f 1 - 18)).choose (f 1 - 18) := by
      have hk : f 1 - 18 ≤ 18 + (f 1 - 18) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 18 + (f 1 - 18) - (f 1 - 18) = 18 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · use 23, 2
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 432 = 2 := by decide
    have hd0 : 432 % 23 = 18 := by decide
    have hd1 : 432 / 23 % 23 = 18 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 432), (f i).choose (432 / 23 ^ i % 23)) = (f 0).choose 18 * (f 1).choose 18 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 18
    · have hz : (f 0).choose 18 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 18
    · have hz : (f 1).choose 18 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 5, ∀ a1 : Fin 5, ((18 + a0.1).choose a0.1 * (18 + a1.1).choose a1.1) % 23 ≠ 2 := by decide
    have ia0 : f 0 - 18 < 5 := by have hfu := hf 0; omega
    have e0 : f 0 = 18 + (f 0 - 18) := by omega
    have ia1 : f 1 - 18 < 5 := by have hfu := hf 1; omega
    have e1 : f 1 = 18 + (f 1 - 18) := by omega
    have hne := hdec ⟨f 0 - 18, ia0⟩ ⟨f 1 - 18, ia1⟩
    have hs0 : (18 + (f 0 - 18)).choose 18 = (18 + (f 0 - 18)).choose (f 0 - 18) := by
      have hk : f 0 - 18 ≤ 18 + (f 0 - 18) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 18 + (f 0 - 18) - (f 0 - 18) = 18 := by omega
      rw [← hsym, hn]
    have hs1 : (18 + (f 1 - 18)).choose 18 = (18 + (f 1 - 18)).choose (f 1 - 18) := by
      have hk : f 1 - 18 ≤ 18 + (f 1 - 18) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 18 + (f 1 - 18) - (f 1 - 18) = 18 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 433), if 433 / 23 ^ i % 23 = 0 then 1 else 23 - 433 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 434), if 434 / 23 ^ i % 23 = 0 then 1 else 23 - 434 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 435), 435 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 436), if 436 / 23 ^ i % 23 = 0 then 1 else 23 - 436 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 437), 437 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 438), 438 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 439), 439 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 440), 440 / 5 ^ i % 5 = 1)
  · use 23, 4
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 23 441 = 2 := by decide
    have hd0 : 441 % 23 = 4 := by decide
    have hd1 : 441 / 23 % 23 = 19 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 23 441), (f i).choose (441 / 23 ^ i % 23)) = (f 0).choose 4 * (f 1).choose 19 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 4
    · have hz : (f 0).choose 4 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 19
    · have hz : (f 1).choose 19 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 19, ∀ a1 : Fin 4, ((4 + a0.1).choose 4 * (19 + a1.1).choose a1.1) % 23 ≠ 4 := by decide
    have ia0 : f 0 - 4 < 19 := by have hfu := hf 0; omega
    have e0 : f 0 = 4 + (f 0 - 4) := by omega
    have ia1 : f 1 - 19 < 4 := by have hfu := hf 1; omega
    have e1 : f 1 = 19 + (f 1 - 19) := by omega
    have hne := hdec ⟨f 0 - 4, ia0⟩ ⟨f 1 - 19, ia1⟩
    have hs1 : (19 + (f 1 - 19)).choose 19 = (19 + (f 1 - 19)).choose (f 1 - 19) := by
      have hk : f 1 - 19 ≤ 19 + (f 1 - 19) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 19 + (f 1 - 19) - (f 1 - 19) = 19 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 442), 442 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 443), 443 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 444), 444 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 445), 445 / 5 ^ i % 5 = 1)
  · have hp446 := hprod 149 (by norm_num) (by decide)
    have hlog446 : 1 + Nat.log 149 446 = 2 := by decide
    have hd446a : 446 % 149 = 148 := by decide
    have hd446b : 446 / 149 % 149 = 2 := by decide
    rw [hlog446] at hp446
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd446a, hd446b] at hp446
    simp only [if_neg (by decide : ¬ (148 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0)] at hp446
    exact absurd hp446 (by decide)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 447), 447 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 448), 448 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 449), 449 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 450), 450 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 41 (by decide) (by decide)) (by decide : 41 < (∏ i ∈ Finset.range (1 + Nat.log 41 451), if 451 / 41 ^ i % 41 = 0 then 1 else 41 - 451 / 41 ^ i % 41) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 452), 452 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 453), 453 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 454), 454 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 455), if 455 / 23 ^ i % 23 = 0 then 1 else 23 - 455 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 456), if 456 / 23 ^ i % 23 = 0 then 1 else 23 - 456 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 457), if 457 / 23 ^ i % 23 = 0 then 1 else 23 - 457 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 458), if 458 / 23 ^ i % 23 = 0 then 1 else 23 - 458 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 459), if 459 / 23 ^ i % 23 = 0 then 1 else 23 - 459 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 460), 460 / 5 ^ i % 5 = 1)
  · use 11, 5
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 11 461 = 3 := by decide
    have hd0 : 461 % 11 = 10 := by decide
    have hd1 : 461 / 11 % 11 = 8 := by decide
    have hd2 : 461 / 11 ^ 2 % 11 = 3 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 11 461), (f i).choose (461 / 11 ^ i % 11)) = (f 0).choose 10 * (f 1).choose 8 * (f 2).choose 3 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1, hd2]
    by_cases h0 : f 0 < 10
    · have hz : (f 0).choose 10 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 8
    · have hz : (f 1).choose 8 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h2 : f 2 < 3
    · have hz : (f 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt h2
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 1, ∀ a1 : Fin 3, ∀ a2 : Fin 8, ((10 + a0.1).choose a0.1 * (8 + a1.1).choose a1.1 * (3 + a2.1).choose 3) % 11 ≠ 5 := by decide
    have ia0 : f 0 - 10 < 1 := by have hfu := hf 0; omega
    have e0 : f 0 = 10 + (f 0 - 10) := by omega
    have ia1 : f 1 - 8 < 3 := by have hfu := hf 1; omega
    have e1 : f 1 = 8 + (f 1 - 8) := by omega
    have ia2 : f 2 - 3 < 8 := by have hfu := hf 2; omega
    have e2 : f 2 = 3 + (f 2 - 3) := by omega
    have hne := hdec ⟨f 0 - 10, ia0⟩ ⟨f 1 - 8, ia1⟩ ⟨f 2 - 3, ia2⟩
    have hs0 : (10 + (f 0 - 10)).choose 10 = (10 + (f 0 - 10)).choose (f 0 - 10) := by
      have hk : f 0 - 10 ≤ 10 + (f 0 - 10) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 10 + (f 0 - 10) - (f 0 - 10) = 10 := by omega
      rw [← hsym, hn]
    have hs1 : (8 + (f 1 - 8)).choose 8 = (8 + (f 1 - 8)).choose (f 1 - 8) := by
      have hk : f 1 - 8 ≤ 8 + (f 1 - 8) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 8 + (f 1 - 8) - (f 1 - 8) = 8 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, e2, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 462), 462 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 463), 463 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 464), 464 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 465), 465 / 5 ^ i % 5 = 1)
  · have hp466 := hprod 233 (by norm_num) (by decide)
    have hlog466 : 1 + Nat.log 233 466 = 2 := by decide
    have hd466a : 466 % 233 = 0 := by decide
    have hd466b : 466 / 233 % 233 = 2 := by decide
    rw [hlog466] at hp466
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd466a, hd466b] at hp466
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0)] at hp466
    exact absurd hp466 (by decide)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 467), 467 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 468), 468 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 469), 469 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 470), 470 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 59 (by decide) (by decide)) (by decide : 59 < (∏ i ∈ Finset.range (1 + Nat.log 59 471), if 471 / 59 ^ i % 59 = 0 then 1 else 59 - 471 / 59 ^ i % 59) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 472), 472 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 473), 473 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 474), 474 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 475), 475 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 476), if 476 / 23 ^ i % 23 = 0 then 1 else 23 - 476 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 477), 477 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 478), 478 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 479), 479 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 480), if 480 / 23 ^ i % 23 = 0 then 1 else 23 - 480 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 481), if 481 / 23 ^ i % 23 = 0 then 1 else 23 - 481 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 482), if 482 / 23 ^ i % 23 = 0 then 1 else 23 - 482 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 11 (by decide) (by decide)) (by decide : 11 < (∏ i ∈ Finset.range (1 + Nat.log 11 483), if 483 / 11 ^ i % 11 = 0 then 1 else 11 - 483 / 11 ^ i % 11) + 2 → False)
  · exact absurd (hprod 11 (by decide) (by decide)) (by decide : 11 < (∏ i ∈ Finset.range (1 + Nat.log 11 484), if 484 / 11 ^ i % 11 = 0 then 1 else 11 - 484 / 11 ^ i % 11) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 485), 485 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 486), if 486 / 3 ^ i % 3 = 0 then 1 else 3 - 486 / 3 ^ i % 3) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 487), 487 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 488), 488 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 489), 489 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 490), 490 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 491), if 491 / 29 ^ i % 29 = 0 then 1 else 29 - 491 / 29 ^ i % 29) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 492), 492 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 493), 493 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 494), 494 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 495), 495 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 496), if 496 / 23 ^ i % 23 = 0 then 1 else 23 - 496 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 497), 497 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 498), 498 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 499), 499 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 500), 500 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 501), if 501 / 23 ^ i % 23 = 0 then 1 else 23 - 501 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 502), 502 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 503), 503 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 504), 504 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 505), if 505 / 23 ^ i % 23 = 0 then 1 else 23 - 505 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 506), if 506 / 3 ^ i % 3 = 0 then 1 else 3 - 506 / 3 ^ i % 3) + 2 → False)
  · exact absurd (hprod 13 (by decide) (by decide)) (by decide : 13 < (∏ i ∈ Finset.range (1 + Nat.log 13 507), if 507 / 13 ^ i % 13 = 0 then 1 else 13 - 507 / 13 ^ i % 13) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 508), if 508 / 23 ^ i % 23 = 0 then 1 else 23 - 508 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 509), if 509 / 23 ^ i % 23 = 0 then 1 else 23 - 509 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 510), 510 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 511), if 511 / 23 ^ i % 23 = 0 then 1 else 23 - 511 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 512), 512 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 513), 513 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 514), 514 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 515), 515 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 516), if 516 / 23 ^ i % 23 = 0 then 1 else 23 - 516 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 517), 517 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 518), 518 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 519), 519 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 520), 520 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 521), if 521 / 23 ^ i % 23 = 0 then 1 else 23 - 521 / 23 ^ i % 23) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 522), 522 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 523), 523 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 524), 524 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 525), if 525 / 23 ^ i % 23 = 0 then 1 else 23 - 525 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 526), if 526 / 23 ^ i % 23 = 0 then 1 else 23 - 526 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 527), if 527 / 23 ^ i % 23 = 0 then 1 else 23 - 527 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 23 (by decide) (by decide)) (by decide : 23 < (∏ i ∈ Finset.range (1 + Nat.log 23 528), if 528 / 23 ^ i % 23 = 0 then 1 else 23 - 528 / 23 ^ i % 23) + 2 → False)
  · exact absurd (hprod 53 (by decide) (by decide)) (by decide : 53 < (∏ i ∈ Finset.range (1 + Nat.log 53 529), if 529 / 53 ^ i % 53 = 0 then 1 else 53 - 529 / 53 ^ i % 53) + 2 → False)
  · exact absurd (hprod 53 (by decide) (by decide)) (by decide : 53 < (∏ i ∈ Finset.range (1 + Nat.log 53 530), if 530 / 53 ^ i % 53 = 0 then 1 else 53 - 530 / 53 ^ i % 53) + 2 → False)
  · exact absurd (hprod 59 (by decide) (by decide)) (by decide : 59 < (∏ i ∈ Finset.range (1 + Nat.log 59 531), if 531 / 59 ^ i % 59 = 0 then 1 else 59 - 531 / 59 ^ i % 59) + 2 → False)
  · exact absurd (hprod 41 (by decide) (by decide)) (by decide : 41 < (∏ i ∈ Finset.range (1 + Nat.log 41 532), if 532 / 41 ^ i % 41 = 0 then 1 else 41 - 532 / 41 ^ i % 41) + 2 → False)
  · exact absurd (hprod 41 (by decide) (by decide)) (by decide : 41 < (∏ i ∈ Finset.range (1 + Nat.log 41 533), if 533 / 41 ^ i % 41 = 0 then 1 else 41 - 533 / 41 ^ i % 41) + 2 → False)
  · exact absurd (hprod 89 (by decide) (by decide)) (by decide : 89 < (∏ i ∈ Finset.range (1 + Nat.log 89 534), if 534 / 89 ^ i % 89 = 0 then 1 else 89 - 534 / 89 ^ i % 89) + 2 → False)
  · exact absurd (hprod 67 (by decide) (by decide)) (by decide : 67 < (∏ i ∈ Finset.range (1 + Nat.log 67 535), if 535 / 67 ^ i % 67 = 0 then 1 else 67 - 535 / 67 ^ i % 67) + 2 → False)
  · exact absurd (hprod 67 (by decide) (by decide)) (by decide : 67 < (∏ i ∈ Finset.range (1 + Nat.log 67 536), if 536 / 67 ^ i % 67 = 0 then 1 else 67 - 536 / 67 ^ i % 67) + 2 → False)
  · have hp537 := hprod 179 (by norm_num) (by decide)
    have hlog537 : 1 + Nat.log 179 537 = 2 := by decide
    have hd537a : 537 % 179 = 0 := by decide
    have hd537b : 537 / 179 % 179 = 3 := by decide
    rw [hlog537] at hp537
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd537a, hd537b] at hp537
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (3 : ℕ) = 0)] at hp537
    exact absurd hp537 (by decide)
  · have hp538 := hprod 269 (by norm_num) (by decide)
    have hlog538 : 1 + Nat.log 269 538 = 2 := by decide
    have hd538a : 538 % 269 = 0 := by decide
    have hd538b : 538 / 269 % 269 = 2 := by decide
    rw [hlog538] at hp538
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd538a, hd538b] at hp538
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0)] at hp538
    exact absurd hp538 (by decide)
  · use 109, 28
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 109 539 = 2 := by decide
    have hd0 : 539 % 109 = 103 := by decide
    have hd1 : 539 / 109 % 109 = 4 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 109 539), (f i).choose (539 / 109 ^ i % 109)) = (f 0).choose 103 * (f 1).choose 4 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 103
    · have hz : (f 0).choose 103 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 4
    · have hz : (f 1).choose 4 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec0 : ∀ a0 : Fin 6, ∀ b : Fin 35, ((103 + a0.1).choose a0.1 * (4 + b.1).choose 4) % 109 ≠ 28 := by
      set_option maxRecDepth 8192 in decide
    have hdec1 : ∀ a0 : Fin 6, ∀ b : Fin 35, ((103 + a0.1).choose a0.1 * (39 + b.1).choose 4) % 109 ≠ 28 := by
      set_option maxRecDepth 8192 in decide
    have hdec2 : ∀ a0 : Fin 6, ∀ b : Fin 35, ((103 + a0.1).choose a0.1 * (74 + b.1).choose 4) % 109 ≠ 28 := by
      set_option maxRecDepth 8192 in decide
    have ia0 : f 0 - 103 < 6 := by have hfu := hf 0; omega
    have e0 : f 0 = 103 + (f 0 - 103) := by omega
    have eA : f 1 = 4 + (f 1 - 4) := by omega
    have hs0 : (103 + (f 0 - 103)).choose 103 = (103 + (f 0 - 103)).choose (f 0 - 103) := by
      have hk : f 0 - 103 ≤ 103 + (f 0 - 103) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 103 + (f 0 - 103) - (f 0 - 103) = 103 := by omega
      rw [← hsym, hn]
    by_cases c0 : f 1 - 4 < 35
    · have ib : f 1 - 4 < 35 := by omega
      have hne := hdec0 ⟨f 0 - 103, ia0⟩ ⟨f 1 - 4, ib⟩
      rw [hprodEq, e0, eA, hs0]
      simpa [Nat.ModEq] using hne
    by_cases c1 : f 1 - 4 < 70
    · have ib : (f 1 - 4) - 35 < 35 := by omega
      have hne := hdec1 ⟨f 0 - 103, ia0⟩ ⟨(f 1 - 4) - 35, ib⟩
      have es1 : 4 + (f 1 - 4) = 39 + ((f 1 - 4) - 35) := by omega
      rw [hprodEq, e0, eA, hs0, es1]
      simpa [Nat.ModEq] using hne
    have ib : (f 1 - 4) - 70 < 35 := by have hfu := hf 1; omega
    have hne := hdec2 ⟨f 0 - 103, ia0⟩ ⟨(f 1 - 4) - 70, ib⟩
    have es2 : 4 + (f 1 - 4) = 74 + ((f 1 - 4) - 70) := by omega
    rw [hprodEq, e0, eA, hs0, es2]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 540), if 540 / 3 ^ i % 3 = 0 then 1 else 3 - 540 / 3 ^ i % 3) + 2 → False)
  · use 109, 7
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 109 541 = 2 := by decide
    have hd0 : 541 % 109 = 105 := by decide
    have hd1 : 541 / 109 % 109 = 4 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 109 541), (f i).choose (541 / 109 ^ i % 109)) = (f 0).choose 105 * (f 1).choose 4 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 105
    · have hz : (f 0).choose 105 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 4
    · have hz : (f 1).choose 4 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec0 : ∀ a0 : Fin 4, ∀ b : Fin 35, ((105 + a0.1).choose a0.1 * (4 + b.1).choose 4) % 109 ≠ 7 := by
      set_option maxRecDepth 8192 in decide
    have hdec1 : ∀ a0 : Fin 4, ∀ b : Fin 35, ((105 + a0.1).choose a0.1 * (39 + b.1).choose 4) % 109 ≠ 7 := by
      set_option maxRecDepth 8192 in decide
    have hdec2 : ∀ a0 : Fin 4, ∀ b : Fin 35, ((105 + a0.1).choose a0.1 * (74 + b.1).choose 4) % 109 ≠ 7 := by
      set_option maxRecDepth 8192 in decide
    have ia0 : f 0 - 105 < 4 := by have hfu := hf 0; omega
    have e0 : f 0 = 105 + (f 0 - 105) := by omega
    have eA : f 1 = 4 + (f 1 - 4) := by omega
    have hs0 : (105 + (f 0 - 105)).choose 105 = (105 + (f 0 - 105)).choose (f 0 - 105) := by
      have hk : f 0 - 105 ≤ 105 + (f 0 - 105) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 105 + (f 0 - 105) - (f 0 - 105) = 105 := by omega
      rw [← hsym, hn]
    by_cases c0 : f 1 - 4 < 35
    · have ib : f 1 - 4 < 35 := by omega
      have hne := hdec0 ⟨f 0 - 105, ia0⟩ ⟨f 1 - 4, ib⟩
      rw [hprodEq, e0, eA, hs0]
      simpa [Nat.ModEq] using hne
    by_cases c1 : f 1 - 4 < 70
    · have ib : (f 1 - 4) - 35 < 35 := by omega
      have hne := hdec1 ⟨f 0 - 105, ia0⟩ ⟨(f 1 - 4) - 35, ib⟩
      have es1 : 4 + (f 1 - 4) = 39 + ((f 1 - 4) - 35) := by omega
      rw [hprodEq, e0, eA, hs0, es1]
      simpa [Nat.ModEq] using hne
    have ib : (f 1 - 4) - 70 < 35 := by have hfu := hf 1; omega
    have hne := hdec2 ⟨f 0 - 105, ia0⟩ ⟨(f 1 - 4) - 70, ib⟩
    have es2 : 4 + (f 1 - 4) = 74 + ((f 1 - 4) - 70) := by omega
    rw [hprodEq, e0, eA, hs0, es2]
    simpa [Nat.ModEq] using hne
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 542), if 542 / 3 ^ i % 3 = 0 then 1 else 3 - 542 / 3 ^ i % 3) + 2 → False)
  · have hp543 := hprod 181 (by norm_num) (by decide)
    have hlog543 : 1 + Nat.log 181 543 = 2 := by decide
    have hd543a : 543 % 181 = 0 := by decide
    have hd543b : 543 / 181 % 181 = 3 := by decide
    rw [hlog543] at hp543
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd543a, hd543b] at hp543
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (3 : ℕ) = 0)] at hp543
    exact absurd hp543 (by decide)
  · exact absurd (hprod 109 (by decide) (by decide)) (by decide : 109 < (∏ i ∈ Finset.range (1 + Nat.log 109 544), if 544 / 109 ^ i % 109 = 0 then 1 else 109 - 544 / 109 ^ i % 109) + 2 → False)
  · exact absurd (hprod 109 (by decide) (by decide)) (by decide : 109 < (∏ i ∈ Finset.range (1 + Nat.log 109 545), if 545 / 109 ^ i % 109 = 0 then 1 else 109 - 545 / 109 ^ i % 109) + 2 → False)
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 546), if 546 / 3 ^ i % 3 = 0 then 1 else 3 - 546 / 3 ^ i % 3) + 2 → False)
  · have hp547 := hprod 137 (by norm_num) (by decide)
    have hlog547 : 1 + Nat.log 137 547 = 2 := by decide
    have hd547a : 547 % 137 = 136 := by decide
    have hd547b : 547 / 137 % 137 = 3 := by decide
    rw [hlog547] at hp547
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd547a, hd547b] at hp547
    simp only [if_neg (by decide : ¬ (136 : ℕ) = 0), if_neg (by decide : ¬ (3 : ℕ) = 0)] at hp547
    exact absurd hp547 (by decide)
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 548), if 548 / 3 ^ i % 3 = 0 then 1 else 3 - 548 / 3 ^ i % 3) + 2 → False)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 549), if 549 / 29 ^ i % 29 = 0 then 1 else 29 - 549 / 29 ^ i % 29) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 550), 550 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 551), if 551 / 29 ^ i % 29 = 0 then 1 else 29 - 551 / 29 ^ i % 29) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 552), 552 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 553), 553 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 554), 554 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 37 (by decide) (by decide)) (by decide : 37 < (∏ i ∈ Finset.range (1 + Nat.log 37 555), if 555 / 37 ^ i % 37 = 0 then 1 else 37 - 555 / 37 ^ i % 37) + 2 → False)
  · exact absurd (hprod 31 (by decide) (by decide)) (by decide : 31 < (∏ i ∈ Finset.range (1 + Nat.log 31 556), if 556 / 31 ^ i % 31 = 0 then 1 else 31 - 556 / 31 ^ i % 31) + 2 → False)
  · exact absurd (hprod 31 (by decide) (by decide)) (by decide : 31 < (∏ i ∈ Finset.range (1 + Nat.log 31 557), if 557 / 31 ^ i % 31 = 0 then 1 else 31 - 557 / 31 ^ i % 31) + 2 → False)
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 558), if 558 / 3 ^ i % 3 = 0 then 1 else 3 - 558 / 3 ^ i % 3) + 2 → False)
  · exact absurd (hprod 43 (by decide) (by decide)) (by decide : 43 < (∏ i ∈ Finset.range (1 + Nat.log 43 559), if 559 / 43 ^ i % 43 = 0 then 1 else 43 - 559 / 43 ^ i % 43) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 560), 560 / 5 ^ i % 5 = 1)
  · use 47, 7
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 47 561 = 2 := by decide
    have hd0 : 561 % 47 = 44 := by decide
    have hd1 : 561 / 47 % 47 = 11 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 47 561), (f i).choose (561 / 47 ^ i % 47)) = (f 0).choose 44 * (f 1).choose 11 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 44
    · have hz : (f 0).choose 44 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 11
    · have hz : (f 1).choose 11 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 3, ∀ a1 : Fin 36, ((44 + a0.1).choose a0.1 * (11 + a1.1).choose 11) % 47 ≠ 7 := by decide
    have ia0 : f 0 - 44 < 3 := by have hfu := hf 0; omega
    have e0 : f 0 = 44 + (f 0 - 44) := by omega
    have ia1 : f 1 - 11 < 36 := by have hfu := hf 1; omega
    have e1 : f 1 = 11 + (f 1 - 11) := by omega
    have hne := hdec ⟨f 0 - 44, ia0⟩ ⟨f 1 - 11, ia1⟩
    have hs0 : (44 + (f 0 - 44)).choose 44 = (44 + (f 0 - 44)).choose (f 0 - 44) := by
      have hk : f 0 - 44 ≤ 44 + (f 0 - 44) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 44 + (f 0 - 44) - (f 0 - 44) = 44 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 562), 562 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 563), 563 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 564), 564 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 565), 565 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 3 (by decide) (by decide)) (by decide : 3 < (∏ i ∈ Finset.range (1 + Nat.log 3 566), if 566 / 3 ^ i % 3 = 0 then 1 else 3 - 566 / 3 ^ i % 3) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 567), 567 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 568), 568 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 569), 569 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 570), 570 / 5 ^ i % 5 = 1)
  · use 29, 13
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 29 571 = 2 := by decide
    have hd0 : 571 % 29 = 20 := by decide
    have hd1 : 571 / 29 % 29 = 19 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 29 571), (f i).choose (571 / 29 ^ i % 29)) = (f 0).choose 20 * (f 1).choose 19 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 20
    · have hz : (f 0).choose 20 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 19
    · have hz : (f 1).choose 19 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 9, ∀ a1 : Fin 10, ((20 + a0.1).choose a0.1 * (19 + a1.1).choose a1.1) % 29 ≠ 13 := by decide
    have ia0 : f 0 - 20 < 9 := by have hfu := hf 0; omega
    have e0 : f 0 = 20 + (f 0 - 20) := by omega
    have ia1 : f 1 - 19 < 10 := by have hfu := hf 1; omega
    have e1 : f 1 = 19 + (f 1 - 19) := by omega
    have hne := hdec ⟨f 0 - 20, ia0⟩ ⟨f 1 - 19, ia1⟩
    have hs0 : (20 + (f 0 - 20)).choose 20 = (20 + (f 0 - 20)).choose (f 0 - 20) := by
      have hk : f 0 - 20 ≤ 20 + (f 0 - 20) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 20 + (f 0 - 20) - (f 0 - 20) = 20 := by omega
      rw [← hsym, hn]
    have hs1 : (19 + (f 1 - 19)).choose 19 = (19 + (f 1 - 19)).choose (f 1 - 19) := by
      have hk : f 1 - 19 ≤ 19 + (f 1 - 19) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 19 + (f 1 - 19) - (f 1 - 19) = 19 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 572), 572 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 573), 573 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 574), 574 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 575), 575 / 5 ^ i % 5 = 1)
  · use 29, 4
    constructor
    · decide
    constructor
    · decide
    constructor
    · decide
    intro f hf
    have hlog : 1 + Nat.log 29 576 = 2 := by decide
    have hd0 : 576 % 29 = 25 := by decide
    have hd1 : 576 / 29 % 29 = 19 := by decide
    have hprodEq : (∏ i ∈ Finset.range (1 + Nat.log 29 576), (f i).choose (576 / 29 ^ i % 29)) = (f 0).choose 25 * (f 1).choose 19 := by
      rw [hlog]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd0, hd1]
    by_cases h0 : f 0 < 25
    · have hz : (f 0).choose 25 = 0 := Nat.choose_eq_zero_of_lt h0
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    by_cases h1 : f 1 < 19
    · have hz : (f 1).choose 19 = 0 := Nat.choose_eq_zero_of_lt h1
      rw [hprodEq, hz]
      simp only [Nat.mul_zero, Nat.zero_mul]
      decide
    have hdec : ∀ a0 : Fin 4, ∀ a1 : Fin 10, ((25 + a0.1).choose a0.1 * (19 + a1.1).choose a1.1) % 29 ≠ 4 := by decide
    have ia0 : f 0 - 25 < 4 := by have hfu := hf 0; omega
    have e0 : f 0 = 25 + (f 0 - 25) := by omega
    have ia1 : f 1 - 19 < 10 := by have hfu := hf 1; omega
    have e1 : f 1 = 19 + (f 1 - 19) := by omega
    have hne := hdec ⟨f 0 - 25, ia0⟩ ⟨f 1 - 19, ia1⟩
    have hs0 : (25 + (f 0 - 25)).choose 25 = (25 + (f 0 - 25)).choose (f 0 - 25) := by
      have hk : f 0 - 25 ≤ 25 + (f 0 - 25) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 25 + (f 0 - 25) - (f 0 - 25) = 25 := by omega
      rw [← hsym, hn]
    have hs1 : (19 + (f 1 - 19)).choose 19 = (19 + (f 1 - 19)).choose (f 1 - 19) := by
      have hk : f 1 - 19 ≤ 19 + (f 1 - 19) := by omega
      have hsym := Nat.choose_symm hk
      have hn : 19 + (f 1 - 19) - (f 1 - 19) = 19 := by omega
      rw [← hsym, hn]
    rw [hprodEq, e0, e1, hs0, hs1]
    simpa [Nat.ModEq] using hne
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 577), 577 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 578), 578 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 579), 579 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 580), if 580 / 29 ^ i % 29 = 0 then 1 else 29 - 580 / 29 ^ i % 29) + 2 → False)
  · exact absurd (hprod 83 (by decide) (by decide)) (by decide : 83 < (∏ i ∈ Finset.range (1 + Nat.log 83 581), if 581 / 83 ^ i % 83 = 0 then 1 else 83 - 581 / 83 ^ i % 83) + 2 → False)
  · exact absurd (hprod 53 (by decide) (by decide)) (by decide : 53 < (∏ i ∈ Finset.range (1 + Nat.log 53 582), if 582 / 53 ^ i % 53 = 0 then 1 else 53 - 582 / 53 ^ i % 53) + 2 → False)
  · exact absurd (hprod 53 (by decide) (by decide)) (by decide : 53 < (∏ i ∈ Finset.range (1 + Nat.log 53 583), if 583 / 53 ^ i % 53 = 0 then 1 else 53 - 583 / 53 ^ i % 53) + 2 → False)
  · exact absurd (hprod 73 (by decide) (by decide)) (by decide : 73 < (∏ i ∈ Finset.range (1 + Nat.log 73 584), if 584 / 73 ^ i % 73 = 0 then 1 else 73 - 584 / 73 ^ i % 73) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 585), 585 / 5 ^ i % 5 = 1)
  · have hp586 := hprod 293 (by norm_num) (by decide)
    have hlog586 : 1 + Nat.log 293 586 = 2 := by decide
    have hd586a : 586 % 293 = 0 := by decide
    have hd586b : 586 / 293 % 293 = 2 := by decide
    rw [hlog586] at hp586
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd586a, hd586b] at hp586
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (2 : ℕ) = 0)] at hp586
    exact absurd hp586 (by decide)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 587), 587 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 588), 588 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 589), 589 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 590), 590 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 37 (by decide) (by decide)) (by decide : 37 < (∏ i ∈ Finset.range (1 + Nat.log 37 591), if 591 / 37 ^ i % 37 = 0 then 1 else 37 - 591 / 37 ^ i % 37) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 592), 592 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 593), 593 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 594), 594 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 595), 595 / 5 ^ i % 5 = 1)
  · have hp596 := hprod 149 (by norm_num) (by decide)
    have hlog596 : 1 + Nat.log 149 596 = 2 := by decide
    have hd596a : 596 % 149 = 0 := by decide
    have hd596b : 596 / 149 % 149 = 4 := by decide
    rw [hlog596] at hp596
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.pow_zero, Nat.pow_one, Nat.div_one, one_mul, hd596a, hd596b] at hp596
    simp only [if_pos (by decide : (0 : ℕ) = 0), if_neg (by decide : ¬ (4 : ℕ) = 0)] at hp596
    exact absurd hp596 (by decide)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 597), 597 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 598), 598 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 599), 599 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 600), 600 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 43 (by decide) (by decide)) (by decide : 43 < (∏ i ∈ Finset.range (1 + Nat.log 43 601), if 601 / 43 ^ i % 43 = 0 then 1 else 43 - 601 / 43 ^ i % 43) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 602), 602 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 603), 603 / 5 ^ i % 5 = 1)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 604), 604 / 5 ^ i % 5 = 1)
  · exact absurd (hprod 11 (by decide) (by decide)) (by decide : 11 < (∏ i ∈ Finset.range (1 + Nat.log 11 605), if 605 / 11 ^ i % 11 = 0 then 1 else 11 - 605 / 11 ^ i % 11) + 2 → False)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 606), if 606 / 29 ^ i % 29 = 0 then 1 else 29 - 606 / 29 ^ i % 29) + 2 → False)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 607), if 607 / 29 ^ i % 29 = 0 then 1 else 29 - 607 / 29 ^ i % 29) + 2 → False)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 608), if 608 / 29 ^ i % 29 = 0 then 1 else 29 - 608 / 29 ^ i % 29) + 2 → False)
  · exact absurd (hprod 29 (by decide) (by decide)) (by decide : 29 < (∏ i ∈ Finset.range (1 + Nat.log 29 609), if 609 / 29 ^ i % 29 = 0 then 1 else 29 - 609 / 29 ^ i % 29) + 2 → False)
  · exact absurd hfive (by decide : ¬ ∃ i ∈ Finset.range (1 + Nat.log 5 610), 610 / 5 ^ i % 5 = 1)
