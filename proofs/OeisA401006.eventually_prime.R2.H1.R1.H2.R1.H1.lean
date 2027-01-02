import OMAReductions.R_OeisA401006_eventually_prime_R2_H1_R1_H2_R1
import Mathlib
open OeisA401006 Function

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_OeisA401006_eventually_prime_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hodd
  interval_cases n
  · refine ⟨0, Or.inr ⟨3, 101, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 303 = 3 * 101)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 61, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 305 = 5 * 61)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 307)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 103, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 309 = 3 * 103)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 311)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 313)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 315 = 457 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 315 = a (315) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 317)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨11, 29, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 319 = 11 * 29)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 107, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 321 = 3 * 107)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨17, 19, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 323 = 17 * 19)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨7, 359, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 325 = 2513 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 325 = a (325) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 109, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 327 = 3 * 109)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 47, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 329 = 7 * 47)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 331)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 333 = 937 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 333 = a (333) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 67, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 335 = 5 * 67)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 337)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 113, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 339 = 3 * 113)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨11, 31, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 341 = 11 * 31)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨7, 71, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 343 = 497 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 343 = a (343) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 345 = 1523 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 345 = a (345) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 347)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 349)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 351 = 2713 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 351 = a (351) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 353)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 71, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 355 = 5 * 71)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨29, 73, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 357 = 2117 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 357 = a (357) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 359)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨19, 19, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 361 = 19 * 19)
  · exact absurd hodd (by decide)
  · refine ⟨5, Or.inl ?_⟩
    have h0 : a 363 = 3311 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h1 : a 3311 = 7743 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h2 : a 7743 = 8789 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h3 : a 8789 = 18747 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h4 : a 18747 = 92083 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[5]) 363 = a (a (a (a (a (363))))) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0, h1, h2, h3, h4]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 73, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 365 = 5 * 73)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 367)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 369 = 941 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 369 = a (369) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 53, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 371 = 7 * 53)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 373)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨5, 151, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 375 = 755 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 375 = a (375) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨13, 29, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 377 = 13 * 29)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 379)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 127, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 381 = 3 * 127)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 383)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 385 = 3511 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 385 = a (385) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨23, 41, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 387 = 943 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 387 = a (387) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 389)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨17, 23, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 391 = 17 * 23)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 131, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 393 = 3 * 131)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 79, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 395 = 5 * 79)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 397)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨13, 163, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 399 = 2119 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 399 = a (399) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 401)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨13, 31, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 403 = 13 * 31)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨5, 163, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 405 = 815 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 405 = a (405) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨11, 37, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 407 = 11 * 37)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 409)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 137, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 411 = 3 * 137)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 59, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 413 = 7 * 59)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 83, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 415 = 5 * 83)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 139, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 417 = 3 * 139)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 419)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 421)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 423 = 947 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 423 = a (423) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨3, 839, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 425 = 2517 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 425 = a (425) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 61, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 427 = 7 * 61)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 429 = 3313 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 429 = a (429) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 431)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 433)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨11, 139, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 435 = 1529 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 435 = a (435) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨19, 23, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 437 = 19 * 23)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 439)
  · exact absurd hodd (by decide)
  · refine ⟨4, Or.inr ⟨311, 547, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 441 = 637 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h1 : a 637 = 4913 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h2 : a 4913 = 28917 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h3 : a 28917 = 170117 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[4]) 441 = a (a (a (a (441)))) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0, h1, h2, h3]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 443)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 89, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 445 = 5 * 89)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 149, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 447 = 3 * 149)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 449)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨11, 41, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 451 = 11 * 41)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 151, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 453 = 3 * 151)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨3, 1171, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 455 = 3513 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 455 = a (455) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 457)
  · exact absurd hodd (by decide)
  · refine ⟨3, Or.inl ?_⟩
    have h0 : a 459 = 2717 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h1 : a 2717 = 14319 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h2 : a 14319 = 33343 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[3]) 459 = a (a (a (459))) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0, h1, h2]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 461)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 463)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 465 = 1531 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 465 = a (465) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 467)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 67, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 469 = 7 * 67)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 157, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 471 = 3 * 157)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨11, 43, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 473 = 11 * 43)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨11, 229, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 475 = 2519 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 475 = a (475) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 477 = 953 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 477 = a (477) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 479)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨13, 37, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 481 = 13 * 37)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨11, 193, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 483 = 2123 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 483 = a (483) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 97, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 485 = 5 * 97)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 487)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 163, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 489 = 3 * 163)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 491)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨17, 29, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 493 = 17 * 29)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨13, 347, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 495 = 4511 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 495 = a (495) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 71, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 497 = 7 * 71)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 499)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 167, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 501 = 3 * 167)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 503)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 101, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 505 = 5 * 101)
  · exact absurd hodd (by decide)
  · refine ⟨2, Or.inr ⟨41, 223, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 507 = 3913 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h1 : a 3913 = 9143 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[2]) 507 = a (a (507)) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0, h1]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 509)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 73, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 511 = 7 * 73)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 513 = 2719 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 513 = a (513) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 103, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 515 = 5 * 103)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨11, 47, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 517 = 11 * 47)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 173, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 519 = 3 * 173)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 521)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 523)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 525 = 757 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 525 = a (525) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨17, 31, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 527 = 17 * 31)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨23, 23, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 529 = 23 * 23)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨7, 137, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 531 = 959 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 531 = a (531) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨13, 41, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 533 = 13 * 41)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 107, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 535 = 5 * 107)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 179, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 537 = 3 * 179)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨3, 1637, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 539 = 4911 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 539 = a (539) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 541)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 181, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 543 = 3 * 181)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 109, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 545 = 5 * 109)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 547)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨31, 31, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 549 = 961 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 549 = a (549) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨19, 29, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 551 = 19 * 29)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 79, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 553 = 7 * 79)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨29, 53, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 555 = 1537 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 555 = a (555) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 557)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨13, 43, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 559 = 13 * 43)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨31, 107, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 561 = 3317 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 561 = a (561) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 563)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨5, 113, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 565 = 5 * 113)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inr ⟨19, 43, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 567 = 817 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 567 = a (567) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 569)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 571)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 191, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 573 = 3 * 191)
  · exact absurd hodd (by decide)
  · refine ⟨3, Or.inr ⟨3, 6781, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    have h0 : a 575 = 2523 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h1 : a 2523 = 8729 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have h2 : a 8729 = 20343 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[3]) 575 = a (a (a (575))) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0, h1, h2]
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 577)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 193, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 579 = 3 * 193)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨7, 83, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 581 = 7 * 83)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨11, 53, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 583 = 11 * 53)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 585 = 4513 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 585 = a (585) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 587)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨19, 31, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 589 = 19 * 31)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 197, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 591 = 3 * 197)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 593)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 595 = 3517 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 595 = a (595) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inr ⟨3, 199, by norm_num, by norm_num, by decide, by decide, ?_⟩⟩
    simpa [iterate_zero] using (by decide : 597 = 3 * 199)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 599)
  · exact absurd hodd (by decide)
  · refine ⟨0, Or.inl ?_⟩
    simpa [iterate_zero] using (by norm_num : Nat.Prime 601)
  · exact absurd hodd (by decide)
  · refine ⟨1, Or.inl ?_⟩
    have h0 : a 603 = 967 := by
      norm_num [a, decimalAppend, decimalDigitCount, Nat.maxPrimeFac, Nat.primeFactorsList, List.getLastI]
    have e : (a^[1]) 603 = a (603) := by
      simp [iterate_succ, iterate_zero]
    rw [e, h0]
    norm_num
  · exact absurd hodd (by decide)
