import OMAReductions.R_oeis_a349942_R1_H1_R1_H2_R1
import Mathlib
open OMA.S_oeis_a349942

-- Source: https://oeis.org/A349942
-- Credit: @JeremyDevs (statement), @charlesbreeze with GPT-6.

private theorem bounded349 (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic (25*n+25)).prod
    ((Set.finite_Iic (25*n+25)).prod ((Set.finite_Iic (25*n+25)).prod
      (Set.finite_Iic (25*n+25))))).subset
  rintro ⟨a,b,c,d⟩ h
  change 25 ∣ c^4+d^2 ∧ a^4+b^2+(c^4+d^2)/25 = n at h
  have hd := Nat.div_mul_cancel h.1
  have ha := Nat.le_self_pow (by decide : 4 ≠ 0) a
  have hb := Nat.le_self_pow (by decide : 2 ≠ 0) b
  have hc := Nat.le_self_pow (by decide : 4 ≠ 0) c
  have he := Nat.le_self_pow (by decide : 2 ≠ 0) d
  change a ≤ 25*n+25 ∧ b ≤ 25*n+25 ∧ c ≤ 25*n+25 ∧ d ≤ 25*n+25
  omega

private theorem mk349942 (n a b c d : ℕ) (h : P n a b c d) :
    0 < OMA.S_oeis_a349942.a n := by
  unfold OMA.S_oeis_a349942.a
  exact (Set.ncard_pos (bounded349 n)).2 ⟨(a,b,c,d), h⟩

private theorem block301 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 315) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 301 0 6 6 73 ⟨by norm_num, by norm_num⟩
  · exact mk349942 302 0 9 5 70 ⟨by norm_num, by norm_num⟩
  · exact mk349942 303 1 9 5 70 ⟨by norm_num, by norm_num⟩
  · exact mk349942 304 0 12 6 52 ⟨by norm_num, by norm_num⟩
  · exact mk349942 305 0 4 0 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 306 0 0 3 87 ⟨by norm_num, by norm_num⟩
  · exact mk349942 307 0 1 3 87 ⟨by norm_num, by norm_num⟩
  · exact mk349942 308 0 6 8 52 ⟨by norm_num, by norm_num⟩
  · exact mk349942 309 0 14 2 53 ⟨by norm_num, by norm_num⟩
  · exact mk349942 310 0 2 3 87 ⟨by norm_num, by norm_num⟩
  · exact mk349942 311 1 2 3 87 ⟨by norm_num, by norm_num⟩
  · exact mk349942 312 2 10 0 70 ⟨by norm_num, by norm_num⟩
  · exact mk349942 313 0 0 3 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 314 0 0 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 315 0 1 5 85 ⟨by norm_num, by norm_num⟩

private theorem block316 (n : ℕ) (hl : 316 ≤ n) (hu : n ≤ 330) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 316 1 1 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 317 0 2 3 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 318 0 2 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 319 1 2 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 320 0 0 4 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 321 0 1 4 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 322 0 3 3 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 323 0 3 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 324 0 0 0 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 325 0 1 0 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 326 0 10 7 57 ⟨by norm_num, by norm_num⟩
  · exact mk349942 327 1 10 7 57 ⟨by norm_num, by norm_num⟩
  · exact mk349942 328 0 2 0 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 329 0 3 4 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 330 0 4 5 85 ⟨by norm_num, by norm_num⟩

private theorem block331 (n : ℕ) (hl : 331 ≤ n) (hu : n ≤ 345) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 331 0 5 3 87 ⟨by norm_num, by norm_num⟩
  · exact mk349942 332 1 5 3 87 ⟨by norm_num, by norm_num⟩
  · exact mk349942 333 0 0 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 334 0 1 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 335 1 1 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 336 0 4 4 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 337 0 2 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 338 0 5 3 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 339 0 5 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 340 0 4 0 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 341 0 17 6 2 ⟨by norm_num, by norm_num⟩
  · exact mk349942 342 0 3 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 343 1 3 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 344 0 10 2 78 ⟨by norm_num, by norm_num⟩
  · exact mk349942 345 0 5 4 88 ⟨by norm_num, by norm_num⟩

private theorem block346 (n : ℕ) (hl : 346 ≤ n) (hu : n ≤ 360) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 346 0 0 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 347 0 1 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 348 1 1 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 349 0 0 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 350 0 1 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 351 1 1 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 352 0 12 2 72 ⟨by norm_num, by norm_num⟩
  · exact mk349942 353 0 2 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 354 0 13 1 68 ⟨by norm_num, by norm_num⟩
  · exact mk349942 355 0 3 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 356 0 6 4 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 357 0 17 4 38 ⟨by norm_num, by norm_num⟩
  · exact mk349942 358 0 3 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 359 1 3 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 360 0 6 0 90 ⟨by norm_num, by norm_num⟩

private theorem block361 (n : ℕ) (hl : 361 ≤ n) (hu : n ≤ 375) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 361 0 0 0 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 362 0 1 0 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 363 0 7 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 364 1 7 5 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 365 0 0 7 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 366 0 1 7 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 367 1 1 7 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 368 2 12 2 72 ⟨by norm_num, by norm_num⟩
  · exact mk349942 369 0 2 7 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 370 0 3 0 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 371 0 5 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 372 0 10 8 52 ⟨by norm_num, by norm_num⟩
  · exact mk349942 373 0 7 0 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 374 0 3 7 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 375 1 3 7 82 ⟨by norm_num, by norm_num⟩

private theorem block376 (n : ℕ) (hl : 376 ≤ n) (hu : n ≤ 390) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 376 0 18 6 2 ⟨by norm_num, by norm_num⟩
  · exact mk349942 377 0 0 2 97 ⟨by norm_num, by norm_num⟩
  · exact mk349942 378 0 1 2 97 ⟨by norm_num, by norm_num⟩
  · exact mk349942 379 1 1 2 97 ⟨by norm_num, by norm_num⟩
  · exact mk349942 380 3 5 9 17 ⟨by norm_num, by norm_num⟩
  · exact mk349942 381 0 2 2 97 ⟨by norm_num, by norm_num⟩
  · exact mk349942 382 0 6 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 383 1 6 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 384 0 8 4 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 385 0 6 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 386 0 0 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 387 0 1 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 388 0 8 0 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 389 0 10 0 85 ⟨by norm_num, by norm_num⟩
  · exact mk349942 390 0 2 5 95 ⟨by norm_num, by norm_num⟩

private theorem block391 (n : ℕ) (hl : 391 ≤ n) (hu : n ≤ 405) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 391 1 2 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 392 0 14 0 70 ⟨by norm_num, by norm_num⟩
  · exact mk349942 393 0 4 2 97 ⟨by norm_num, by norm_num⟩
  · exact mk349942 394 0 9 3 88 ⟨by norm_num, by norm_num⟩
  · exact mk349942 395 0 3 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 396 1 3 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 397 0 0 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 398 0 1 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 399 1 1 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 400 0 0 0 100 ⟨by norm_num, by norm_num⟩
  · exact mk349942 401 0 0 8 77 ⟨by norm_num, by norm_num⟩
  · exact mk349942 402 0 1 8 77 ⟨by norm_num, by norm_num⟩
  · exact mk349942 403 1 1 8 77 ⟨by norm_num, by norm_num⟩
  · exact mk349942 404 0 0 10 10 ⟨by norm_num, by norm_num⟩
  · exact mk349942 405 0 1 10 10 ⟨by norm_num, by norm_num⟩

private theorem block406 (n : ℕ) (hl : 406 ≤ n) (hu : n ≤ 420) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 406 0 3 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 407 1 3 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 408 0 2 10 10 ⟨by norm_num, by norm_num⟩
  · exact mk349942 409 0 0 10 15 ⟨by norm_num, by norm_num⟩
  · exact mk349942 410 0 1 10 15 ⟨by norm_num, by norm_num⟩
  · exact mk349942 411 0 5 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 412 1 5 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 413 0 2 10 15 ⟨by norm_num, by norm_num⟩
  · exact mk349942 414 0 7 7 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 415 1 7 7 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 416 0 0 10 20 ⟨by norm_num, by norm_num⟩
  · exact mk349942 417 0 1 10 20 ⟨by norm_num, by norm_num⟩
  · exact mk349942 418 0 3 10 15 ⟨by norm_num, by norm_num⟩
  · exact mk349942 419 0 13 5 75 ⟨by norm_num, by norm_num⟩
  · exact mk349942 420 0 2 10 20 ⟨by norm_num, by norm_num⟩

private theorem block421 (n : ℕ) (hl : 421 ≤ n) (hu : n ≤ 435) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 421 0 14 0 75 ⟨by norm_num, by norm_num⟩
  · exact mk349942 422 0 5 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 423 1 5 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 424 0 10 0 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 425 0 0 2 103 ⟨by norm_num, by norm_num⟩
  · exact mk349942 426 0 1 2 103 ⟨by norm_num, by norm_num⟩
  · exact mk349942 427 0 9 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 428 1 9 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 429 0 2 2 103 ⟨by norm_num, by norm_num⟩
  · exact mk349942 430 0 9 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 431 1 9 5 90 ⟨by norm_num, by norm_num⟩
  · exact mk349942 432 0 4 10 20 ⟨by norm_num, by norm_num⟩
  · exact mk349942 433 0 6 9 58 ⟨by norm_num, by norm_num⟩
  · exact mk349942 434 0 3 2 103 ⟨by norm_num, by norm_num⟩
  · exact mk349942 435 0 7 5 95 ⟨by norm_num, by norm_num⟩

private theorem block436 (n : ℕ) (hl : 436 ≤ n) (hu : n ≤ 450) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 436 0 0 6 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 437 0 1 6 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 438 0 13 1 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 439 1 13 1 82 ⟨by norm_num, by norm_num⟩
  · exact mk349942 440 0 2 6 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 441 0 0 0 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 442 0 0 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 443 0 1 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 444 1 1 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 445 0 2 0 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 446 0 2 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 447 1 2 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 448 2 4 10 20 ⟨by norm_num, by norm_num⟩
  · exact mk349942 449 0 0 10 35 ⟨by norm_num, by norm_num⟩
  · exact mk349942 450 0 1 10 35 ⟨by norm_num, by norm_num⟩

private theorem block451 (n : ℕ) (hl : 451 ≤ n) (hu : n ≤ 465) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 451 0 3 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 452 0 4 6 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 453 0 2 10 35 ⟨by norm_num, by norm_num⟩
  · exact mk349942 454 0 11 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 455 1 11 9 42 ⟨by norm_num, by norm_num⟩
  · exact mk349942 456 2 2 6 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 457 0 4 0 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 458 0 0 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 459 0 1 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 460 1 1 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 461 0 5 6 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 462 0 2 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 463 1 2 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 464 0 0 10 40 ⟨by norm_num, by norm_num⟩
  · exact mk349942 465 0 1 10 40 ⟨by norm_num, by norm_num⟩

private theorem block466 (n : ℕ) (hl : 466 ≤ n) (hu : n ≤ 480) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 466 0 0 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 467 0 1 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 468 0 0 6 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 469 0 1 6 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 470 0 2 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 471 1 2 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 472 0 2 6 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 473 0 3 10 40 ⟨by norm_num, by norm_num⟩
  · exact mk349942 474 0 4 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 475 0 3 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 476 1 3 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 477 0 3 6 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 478 0 6 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 479 1 6 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 480 0 4 10 40 ⟨by norm_num, by norm_num⟩

private theorem block481 (n : ℕ) (hl : 481 ≤ n) (hu : n ≤ 495) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 481 0 0 10 45 ⟨by norm_num, by norm_num⟩
  · exact mk349942 482 0 1 10 45 ⟨by norm_num, by norm_num⟩
  · exact mk349942 483 0 5 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 484 0 0 0 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 485 0 1 0 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 486 0 10 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 487 1 10 5 95 ⟨by norm_num, by norm_num⟩
  · exact mk349942 488 0 2 0 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 489 0 5 10 40 ⟨by norm_num, by norm_num⟩
  · exact mk349942 490 0 3 10 45 ⟨by norm_num, by norm_num⟩
  · exact mk349942 491 0 5 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 492 1 5 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 493 0 3 0 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 494 0 6 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 495 1 6 1 107 ⟨by norm_num, by norm_num⟩

private theorem block496 (n : ℕ) (hl : 496 ≤ n) (hu : n ≤ 510) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 496 2 4 10 40 ⟨by norm_num, by norm_num⟩
  · exact mk349942 497 0 4 10 45 ⟨by norm_num, by norm_num⟩
  · exact mk349942 498 0 7 10 35 ⟨by norm_num, by norm_num⟩
  · exact mk349942 499 0 15 9 17 ⟨by norm_num, by norm_num⟩
  · exact mk349942 500 0 0 10 50 ⟨by norm_num, by norm_num⟩
  · exact mk349942 501 0 1 10 50 ⟨by norm_num, by norm_num⟩
  · exact mk349942 502 0 6 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 503 1 6 5 105 ⟨by norm_num, by norm_num⟩
  · exact mk349942 504 0 2 10 50 ⟨by norm_num, by norm_num⟩
  · exact mk349942 505 0 0 3 112 ⟨by norm_num, by norm_num⟩
  · exact mk349942 506 0 1 3 112 ⟨by norm_num, by norm_num⟩
  · exact mk349942 507 0 7 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 508 1 7 1 107 ⟨by norm_num, by norm_num⟩
  · exact mk349942 509 0 0 5 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 510 0 1 5 110 ⟨by norm_num, by norm_num⟩

private theorem block511 (n : ℕ) (hl : 511 ≤ n) (hu : n ≤ 525) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 511 1 1 5 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 512 0 0 4 112 ⟨by norm_num, by norm_num⟩
  · exact mk349942 513 0 1 4 112 ⟨by norm_num, by norm_num⟩
  · exact mk349942 514 0 0 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 515 0 1 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 516 0 2 4 112 ⟨by norm_num, by norm_num⟩
  · exact mk349942 517 0 6 10 45 ⟨by norm_num, by norm_num⟩
  · exact mk349942 518 0 2 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 519 1 2 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 520 0 6 0 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 521 0 0 4 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 522 0 1 4 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 523 0 3 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 524 1 3 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 525 0 2 4 113 ⟨by norm_num, by norm_num⟩

private theorem block526 (n : ℕ) (hl : 526 ≤ n) (hu : n ≤ 540) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 526 1 2 4 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 527 3 2 7 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 528 0 4 4 112 ⟨by norm_num, by norm_num⟩
  · exact mk349942 529 0 0 0 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 530 0 1 0 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 531 0 15 3 87 ⟨by norm_num, by norm_num⟩
  · exact mk349942 532 0 8 6 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 533 0 2 0 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 534 0 5 5 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 535 1 5 5 110 ⟨by norm_num, by norm_num⟩
  · exact mk349942 536 0 6 10 50 ⟨by norm_num, by norm_num⟩
  · exact mk349942 537 0 4 4 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 538 0 0 9 83 ⟨by norm_num, by norm_num⟩
  · exact mk349942 539 0 1 9 83 ⟨by norm_num, by norm_num⟩
  · exact mk349942 540 1 1 9 83 ⟨by norm_num, by norm_num⟩

private theorem block541 (n : ℕ) (hl : 541 ≤ n) (hu : n ≤ 555) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 541 0 6 3 112 ⟨by norm_num, by norm_num⟩
  · exact mk349942 542 0 2 9 83 ⟨by norm_num, by norm_num⟩
  · exact mk349942 543 1 2 9 83 ⟨by norm_num, by norm_num⟩
  · exact mk349942 544 0 0 10 60 ⟨by norm_num, by norm_num⟩
  · exact mk349942 545 0 1 10 60 ⟨by norm_num, by norm_num⟩
  · exact mk349942 546 0 5 4 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 547 0 3 9 83 ⟨by norm_num, by norm_num⟩
  · exact mk349942 548 0 0 8 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 549 0 1 8 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 550 0 6 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 551 1 6 3 113 ⟨by norm_num, by norm_num⟩
  · exact mk349942 552 0 2 8 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 553 0 3 10 60 ⟨by norm_num, by norm_num⟩
  · exact mk349942 554 0 0 5 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 555 0 1 5 115 ⟨by norm_num, by norm_num⟩

private theorem block556 (n : ℕ) (hl : 556 ≤ n) (hu : n ≤ 570) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 556 1 1 5 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 557 0 0 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 558 0 1 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 559 1 1 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 560 0 4 10 60 ⟨by norm_num, by norm_num⟩
  · exact mk349942 561 0 2 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 562 0 9 10 45 ⟨by norm_num, by norm_num⟩
  · exact mk349942 563 0 3 5 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 564 0 4 8 98 ⟨by norm_num, by norm_num⟩
  · exact mk349942 565 0 6 0 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 566 0 3 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 567 1 3 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 568 0 10 6 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 569 0 0 10 65 ⟨by norm_num, by norm_num⟩
  · exact mk349942 570 0 1 10 65 ⟨by norm_num, by norm_num⟩

private theorem block571 (n : ℕ) (hl : 571 ≤ n) (hu : n ≤ 585) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 571 0 15 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 572 1 15 1 93 ⟨by norm_num, by norm_num⟩
  · exact mk349942 573 0 2 10 65 ⟨by norm_num, by norm_num⟩
  · exact mk349942 574 0 6 9 83 ⟨by norm_num, by norm_num⟩
  · exact mk349942 575 1 6 9 83 ⟨by norm_num, by norm_num⟩
  · exact mk349942 576 0 0 0 120 ⟨by norm_num, by norm_num⟩
  · exact mk349942 577 0 1 0 120 ⟨by norm_num, by norm_num⟩
  · exact mk349942 578 0 3 10 65 ⟨by norm_num, by norm_num⟩
  · exact mk349942 579 0 5 5 115 ⟨by norm_num, by norm_num⟩
  · exact mk349942 580 0 0 8 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 581 0 1 8 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 582 0 5 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 583 1 5 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 584 0 2 8 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 585 0 3 0 120 ⟨by norm_num, by norm_num⟩

private theorem block586 (n : ℕ) (hl : 586 ≤ n) (hu : n ≤ 600) : 0 < OMA.S_oeis_a349942.a n := by
  interval_cases n
  · exact mk349942 586 0 0 11 3 ⟨by norm_num, by norm_num⟩
  · exact mk349942 587 0 1 11 3 ⟨by norm_num, by norm_num⟩
  · exact mk349942 588 1 1 11 3 ⟨by norm_num, by norm_num⟩
  · exact mk349942 589 0 3 8 102 ⟨by norm_num, by norm_num⟩
  · exact mk349942 590 0 2 11 3 ⟨by norm_num, by norm_num⟩
  · exact mk349942 591 1 2 11 3 ⟨by norm_num, by norm_num⟩
  · exact mk349942 592 0 4 0 120 ⟨by norm_num, by norm_num⟩
  · exact mk349942 593 0 6 1 118 ⟨by norm_num, by norm_num⟩
  · exact mk349942 594 0 5 10 65 ⟨by norm_num, by norm_num⟩
  · exact mk349942 595 0 3 11 3 ⟨by norm_num, by norm_num⟩
  · exact mk349942 596 0 0 2 122 ⟨by norm_num, by norm_num⟩
  · exact mk349942 597 0 1 2 122 ⟨by norm_num, by norm_num⟩
  · exact mk349942 598 0 18 9 17 ⟨by norm_num, by norm_num⟩
  · exact mk349942 599 1 18 9 17 ⟨by norm_num, by norm_num⟩
  · exact mk349942 600 0 2 2 122 ⟨by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a349942_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu
  by_cases h301 : n ≤ 315
  · exact block301 n (by omega) h301
  by_cases h316 : n ≤ 330
  · exact block316 n (by omega) h316
  by_cases h331 : n ≤ 345
  · exact block331 n (by omega) h331
  by_cases h346 : n ≤ 360
  · exact block346 n (by omega) h346
  by_cases h361 : n ≤ 375
  · exact block361 n (by omega) h361
  by_cases h376 : n ≤ 390
  · exact block376 n (by omega) h376
  by_cases h391 : n ≤ 405
  · exact block391 n (by omega) h391
  by_cases h406 : n ≤ 420
  · exact block406 n (by omega) h406
  by_cases h421 : n ≤ 435
  · exact block421 n (by omega) h421
  by_cases h436 : n ≤ 450
  · exact block436 n (by omega) h436
  by_cases h451 : n ≤ 465
  · exact block451 n (by omega) h451
  by_cases h466 : n ≤ 480
  · exact block466 n (by omega) h466
  by_cases h481 : n ≤ 495
  · exact block481 n (by omega) h481
  by_cases h496 : n ≤ 510
  · exact block496 n (by omega) h496
  by_cases h511 : n ≤ 525
  · exact block511 n (by omega) h511
  by_cases h526 : n ≤ 540
  · exact block526 n (by omega) h526
  by_cases h541 : n ≤ 555
  · exact block541 n (by omega) h541
  by_cases h556 : n ≤ 570
  · exact block556 n (by omega) h556
  by_cases h571 : n ≤ 585
  · exact block571 n (by omega) h571
  exact block586 n (by omega) hu
