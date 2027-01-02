import OMAReductions.R_oeis_a275150_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a275150

-- Source: https://oeis.org/A275150
-- Credit: @JeremyDevs (statement), @charlesbreeze with GPT-6.

private theorem finite275u (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic (n+5)).prod
    ((Set.finite_Iic (n+5)).prod ((Set.finite_Iic (n+5)).prod
      (Set.finite_Iic (n+5))))).subset
  rintro ⟨x,y,z,k⟩ h
  change (k = 1 ∨ k = 5) ∧ (z = 0 → k = 1) ∧
    x^3 + 2*y^2 + k*z^2 = n at h
  rcases h with ⟨hk, _, he⟩
  have hx := Nat.le_self_pow (by decide : 3 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  change x ≤ n+5 ∧ y ≤ n+5 ∧ z ≤ n+5 ∧ k ≤ n+5
  rcases hk with rfl | rfl <;> omega

private theorem unique275 (n x y z k x' y' z' k' : ℕ)
    (h : P n x y z k) (h' : P n x' y' z' k')
    (hne : (x,y,z,k) ≠ (x',y',z',k')) :
    OMA.S_oeis_a275150.a n ≠ 1 := by
  intro ha
  have hc : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.ncard ≤ 1 := by
    exact le_of_eq ha
  exact hne ((Set.ncard_le_one (finite275u n)).mp hc (x,y,z,k) h (x',y',z',k') h')

private theorem block301 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 315) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 301 1 10 10 1 2 12 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 302 2 7 14 1 3 5 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 303 2 5 7 5 5 7 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 304 0 12 4 1 3 4 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 305 1 12 4 1 2 2 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 306 0 5 16 1 0 9 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 307 0 3 17 1 1 5 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 308 0 8 6 5 0 12 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 309 1 8 6 5 1 12 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 310 3 9 11 1 4 5 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 311 4 1 7 5 4 11 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 312 2 12 4 1 5 3 13 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 313 0 12 5 1 4 8 11 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 314 1 12 5 1 2 5 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 315 2 3 17 1 3 4 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block316 (n : ℕ) (hl : 316 ≤ n) (hu : n ≤ 330) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 316 2 8 6 5 2 12 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 317 0 6 7 5 4 2 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 318 1 6 7 5 3 1 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 319 3 12 2 1 5 5 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 320 0 0 8 5 3 12 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 321 0 4 17 1 0 10 11 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 322 0 1 8 5 0 11 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 323 0 7 15 1 0 11 9 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 324 0 0 18 1 0 8 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 325 0 10 5 5 1 0 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 326 0 1 18 1 1 10 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 327 1 1 18 1 3 10 10 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 328 0 2 8 5 0 6 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 329 1 2 8 5 1 6 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 330 2 1 8 5 2 11 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block331 (n : ℕ) (hl : 331 ≤ n) (hu : n ≤ 345) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 331 0 9 13 1 2 7 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 332 0 2 18 1 1 9 13 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 333 0 12 3 5 1 2 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 334 1 12 3 5 2 1 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 335 3 8 6 5 3 12 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 336 2 2 8 5 2 6 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 337 0 12 7 1 5 4 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 338 0 3 8 5 0 13 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 339 0 5 17 1 0 13 1 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 340 1 5 17 1 1 13 1 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 341 2 12 3 5 4 4 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 342 0 3 18 1 0 9 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 343 0 7 7 5 0 13 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 344 0 10 12 1 1 7 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 345 1 10 12 1 2 12 7 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block346 (n : ℕ) (hl : 346 ≤ n) (hu : n ≤ 360) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 346 2 3 8 5 2 13 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 347 0 13 3 1 2 5 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 348 1 13 3 1 3 4 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 349 3 1 8 5 3 11 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 350 2 3 18 1 2 9 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 351 2 7 7 5 2 13 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 352 0 4 8 5 0 12 8 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 353 0 8 15 1 1 4 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 354 0 7 16 1 0 13 4 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 355 1 7 16 1 1 13 4 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 356 0 4 18 1 4 12 2 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 357 1 4 18 1 4 12 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 358 0 9 14 1 0 13 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 359 1 9 14 1 1 13 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 360 2 4 8 5 2 12 8 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block361 (n : ℕ) (hl : 361 ≤ n) (hu : n ≤ 375) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 361 0 0 19 1 0 6 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 362 1 0 19 1 1 6 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 363 0 1 19 1 0 11 11 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 364 1 1 19 1 1 11 11 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 365 3 3 8 5 3 13 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 366 2 9 14 1 2 13 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 367 0 11 5 5 5 7 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 368 0 12 4 5 1 11 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 369 0 2 19 1 0 10 13 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 370 0 5 8 5 1 2 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 371 1 5 8 5 2 1 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 372 4 8 6 5 4 12 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 373 0 8 7 5 6 4 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 374 0 5 18 1 0 13 6 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 375 1 5 18 1 1 13 6 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block376 (n : ℕ) (hl : 376 ≤ n) (hu : n ≤ 390) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 376 2 12 4 5 5 11 3 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 377 2 2 19 1 2 10 13 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 378 2 5 8 5 5 2 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 379 0 3 19 1 3 4 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 380 0 10 6 5 1 3 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 381 1 10 6 5 2 8 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 382 2 5 18 1 2 13 6 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 383 0 13 3 5 3 4 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 384 0 8 16 1 1 13 3 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 385 1 8 16 1 3 9 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 386 0 11 12 1 4 1 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 387 0 7 17 1 0 9 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 388 0 12 10 1 1 7 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 389 1 12 10 1 4 10 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 390 3 1 19 1 3 11 11 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block391 (n : ℕ) (hl : 391 ≤ n) (hu : n ≤ 405) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 391 2 13 3 5 6 5 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 392 0 6 8 5 0 14 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 393 0 4 19 1 0 14 1 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 394 1 4 19 1 1 14 1 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 395 2 7 17 1 2 9 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 396 0 6 18 1 0 10 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 397 0 14 1 5 1 6 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 398 1 14 1 5 6 1 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · decide
  · exact (unique275 400 0 0 20 1 2 6 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 401 0 14 3 1 1 0 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 402 0 1 20 1 0 13 8 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 403 1 1 20 1 1 13 8 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 404 2 6 18 1 2 10 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 405 0 0 9 5 2 14 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block406 (n : ℕ) (hl : 406 ≤ n) (hu : n ≤ 420) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 406 1 0 9 5 3 3 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 407 0 1 9 5 0 9 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 408 0 2 20 1 0 14 4 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 409 0 12 11 1 1 2 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 410 1 12 11 1 2 1 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 411 0 5 19 1 0 11 13 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 412 0 14 2 5 1 5 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 413 0 2 9 5 0 12 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 414 1 2 9 5 1 12 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 415 2 1 9 5 2 9 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 416 2 2 20 1 2 14 4 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 417 0 8 17 1 0 14 5 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 418 0 3 20 1 0 7 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 419 0 13 9 1 1 3 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 420 1 13 9 1 2 14 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block421 (n : ℕ) (hl : 421 ≤ n) (hu : n ≤ 435) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 421 2 2 9 5 2 12 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 422 0 7 18 1 0 11 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 423 0 3 9 5 1 7 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 424 1 3 9 5 3 14 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 425 0 10 15 1 2 8 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 426 1 10 15 1 2 3 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 427 2 13 9 1 3 0 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 428 0 14 6 1 3 14 3 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 429 1 14 6 1 3 1 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 430 2 7 18 1 2 11 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 431 2 3 9 5 4 11 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 432 0 4 20 1 0 12 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 433 0 6 19 1 1 4 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 434 1 6 19 1 3 1 9 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 435 3 2 20 1 3 14 4 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block436 (n : ℕ) (hl : 436 ≤ n) (hu : n ≤ 450) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 436 2 14 6 1 3 12 11 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 437 0 4 9 5 0 14 3 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 438 0 11 14 1 0 13 10 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 439 1 11 14 1 1 13 10 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 440 2 4 20 1 2 12 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 441 0 0 21 1 0 14 7 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 442 1 0 21 1 1 14 7 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 443 0 1 21 1 4 3 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 444 1 1 21 1 3 8 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 445 0 10 7 5 2 4 9 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 446 1 10 7 5 2 11 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 447 4 13 3 5 5 1 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 448 0 8 8 5 4 8 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 449 0 2 21 1 1 8 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 450 0 5 20 1 0 15 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block451 (n : ℕ) (hl : 451 ≤ n) (hu : n ≤ 465) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 451 0 9 17 1 0 15 1 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 452 0 8 18 1 1 9 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 453 1 8 18 1 2 10 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · decide
  · exact (unique275 455 0 5 9 5 0 15 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 456 0 10 16 1 0 14 8 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 457 0 12 13 1 1 10 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 458 1 12 13 1 2 5 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 459 0 3 21 1 0 7 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 460 1 3 21 1 1 7 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 461 4 14 1 5 6 0 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 462 2 15 2 1 5 12 7 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 463 0 13 5 5 2 5 9 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 464 1 13 5 5 2 10 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 465 2 12 13 1 3 11 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block466 (n : ℕ) (hl : 466 ≤ n) (hu : n ≤ 480) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 466 0 15 4 1 4 1 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 467 0 11 15 1 1 15 4 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 468 0 12 6 5 1 11 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 469 1 12 6 5 4 0 9 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 470 0 15 2 5 3 1 21 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 471 1 15 2 5 2 13 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 472 0 6 20 1 0 14 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 473 0 4 21 1 0 14 9 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 474 1 4 21 1 1 14 9 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 475 0 15 5 1 2 11 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 476 1 15 5 1 2 12 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 477 0 6 9 5 3 5 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 478 1 6 9 5 2 15 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 479 3 8 18 1 5 7 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 480 2 6 20 1 2 14 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block481 (n : ℕ) (hl : 481 ≤ n) (hu : n ≤ 495) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 481 2 4 21 1 2 14 9 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 482 0 9 8 5 0 13 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 483 1 9 8 5 1 13 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 484 0 0 22 1 0 12 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 485 1 0 22 1 1 12 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 486 0 1 22 1 0 9 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 487 0 11 7 5 1 1 22 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 488 1 11 7 5 5 1 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 489 0 8 19 1 0 10 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 490 1 8 19 1 1 10 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 491 0 5 21 1 6 5 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 492 0 2 22 1 0 14 10 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 493 1 2 22 1 1 14 10 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 494 2 1 22 1 2 9 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 495 0 15 3 5 2 11 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block496 (n : ℕ) (hl : 496 ≤ n) (hu : n ≤ 510) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 496 1 15 3 5 4 4 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 497 2 8 19 1 2 10 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 498 0 7 20 1 0 11 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 499 0 15 7 1 1 7 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 500 0 0 10 5 1 15 7 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 501 1 0 10 5 4 4 9 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 502 0 1 10 5 0 3 22 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 503 0 7 9 5 1 1 10 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 504 1 7 9 5 3 6 9 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 505 4 0 21 1 4 14 7 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 506 2 7 20 1 2 11 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 507 0 13 13 1 2 15 7 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 508 0 2 10 5 1 13 13 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 509 1 2 10 5 3 9 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 510 2 1 10 5 2 3 22 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block511 (n : ℕ) (hl : 511 ≤ n) (hu : n ≤ 525) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 511 2 7 9 5 3 0 22 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 512 0 16 0 1 4 8 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 513 0 6 21 1 0 12 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 514 0 15 8 1 1 6 21 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 515 1 15 8 1 2 13 13 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 516 0 4 22 1 0 16 2 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 517 0 14 5 5 0 16 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 518 0 3 10 5 0 13 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 519 1 3 10 5 1 13 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 520 0 10 8 5 2 16 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 521 0 16 3 1 1 10 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 522 1 16 3 1 2 15 8 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 523 0 9 19 1 4 3 21 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 524 0 10 18 1 1 9 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 525 1 10 18 1 2 14 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block526 (n : ℕ) (hl : 526 ≤ n) (hu : n ≤ 540) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 526 2 3 10 5 2 13 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 527 3 0 10 5 4 13 5 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 528 0 8 20 1 0 16 4 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 529 0 0 23 1 1 8 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 530 0 15 4 5 1 0 23 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 531 0 1 23 1 0 11 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 532 0 4 10 5 0 16 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 533 0 8 9 5 0 12 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 534 0 5 22 1 0 13 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 535 1 5 22 1 1 13 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 536 0 14 12 1 2 8 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 537 0 2 23 1 0 16 5 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 538 1 2 23 1 1 16 5 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 539 0 7 21 1 2 1 23 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 540 1 7 21 1 2 4 10 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block541 (n : ℕ) (hl : 541 ≤ n) (hu : n ≤ 555) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 541 2 8 9 5 2 12 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 542 2 5 22 1 2 13 14 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 543 3 4 22 1 3 16 2 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 544 0 12 16 1 2 14 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 545 1 12 16 1 2 2 23 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 546 4 9 8 5 4 13 12 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 547 0 3 23 1 2 7 21 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 548 0 16 6 1 1 3 23 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 549 1 16 6 1 6 12 3 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 550 0 5 10 5 0 15 10 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 551 1 5 10 5 1 15 10 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 552 2 12 16 1 7 8 9 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 553 4 8 19 1 4 10 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 554 6 3 8 5 6 13 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 555 2 3 23 1 3 8 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block556 (n : ℕ) (hl : 556 ≤ n) (hu : n ≤ 570) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 556 0 6 22 1 2 16 6 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 557 0 16 3 5 1 6 22 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 558 1 16 3 5 2 5 10 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 559 3 4 10 5 3 16 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 560 3 8 9 5 3 12 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 561 0 4 23 1 0 10 19 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 562 0 9 20 1 0 11 8 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 563 0 13 15 1 1 9 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 564 1 13 15 1 2 6 22 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 565 2 16 3 5 8 2 3 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 566 0 11 18 1 3 7 21 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 567 0 9 9 5 1 11 18 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 568 1 9 9 5 5 1 21 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 569 0 8 21 1 2 4 23 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 570 1 8 21 1 2 9 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block571 (n : ℕ) (hl : 571 ≤ n) (hu : n ≤ 585) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 571 0 15 11 1 2 13 15 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 572 0 6 10 5 0 14 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 573 1 6 10 5 1 14 6 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 574 2 11 18 1 3 3 23 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 575 0 15 5 5 2 9 9 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 576 0 0 24 1 0 16 8 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 577 0 12 17 1 1 0 24 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 578 0 1 24 1 0 17 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 579 0 5 23 1 0 17 1 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 580 1 5 23 1 1 17 1 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 581 4 14 5 5 4 16 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 582 0 7 22 1 0 17 2 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 583 0 13 7 5 0 17 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 584 0 2 24 1 1 13 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 585 1 2 24 1 2 12 17 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

private theorem block586 (n : ℕ) (hl : 586 ≤ n) (hu : n ≤ 600) (ha : OMA.S_oeis_a275150.a n = 1) : n ∈ ({0,15,79,120,218,399,454,622,725,3240} : Finset ℕ) := by
  interval_cases n
  · exact (unique275 586 2 1 24 1 2 17 0 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 587 0 17 3 1 2 5 23 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 588 0 14 14 1 1 17 3 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 589 1 14 14 1 3 9 20 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 590 2 7 22 1 2 17 2 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 591 2 13 7 5 2 17 1 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 592 0 16 4 5 2 2 24 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 593 0 16 9 1 1 16 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 594 0 3 24 1 0 13 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 595 1 3 24 1 1 13 16 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 596 2 14 14 1 3 8 21 1 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 597 4 8 9 5 4 12 7 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 598 0 7 10 5 0 17 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 599 1 7 10 5 1 17 2 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim
  · exact (unique275 600 0 10 20 1 2 16 4 5 ⟨by decide, by decide, by norm_num⟩ ⟨by decide, by decide, by norm_num⟩ (by decide) ha).elim

theorem OMA.solution : OMA.R_oeis_a275150_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu ha
  by_cases h301 : n ≤ 315
  · exact block301 n (by omega) h301 ha
  by_cases h316 : n ≤ 330
  · exact block316 n (by omega) h316 ha
  by_cases h331 : n ≤ 345
  · exact block331 n (by omega) h331 ha
  by_cases h346 : n ≤ 360
  · exact block346 n (by omega) h346 ha
  by_cases h361 : n ≤ 375
  · exact block361 n (by omega) h361 ha
  by_cases h376 : n ≤ 390
  · exact block376 n (by omega) h376 ha
  by_cases h391 : n ≤ 405
  · exact block391 n (by omega) h391 ha
  by_cases h406 : n ≤ 420
  · exact block406 n (by omega) h406 ha
  by_cases h421 : n ≤ 435
  · exact block421 n (by omega) h421 ha
  by_cases h436 : n ≤ 450
  · exact block436 n (by omega) h436 ha
  by_cases h451 : n ≤ 465
  · exact block451 n (by omega) h451 ha
  by_cases h466 : n ≤ 480
  · exact block466 n (by omega) h466 ha
  by_cases h481 : n ≤ 495
  · exact block481 n (by omega) h481 ha
  by_cases h496 : n ≤ 510
  · exact block496 n (by omega) h496 ha
  by_cases h511 : n ≤ 525
  · exact block511 n (by omega) h511 ha
  by_cases h526 : n ≤ 540
  · exact block526 n (by omega) h526 ha
  by_cases h541 : n ≤ 555
  · exact block541 n (by omega) h541 ha
  by_cases h556 : n ≤ 570
  · exact block556 n (by omega) h556 ha
  by_cases h571 : n ≤ 585
  · exact block571 n (by omega) h571 ha
  exact block586 n (by omega) hu ha
