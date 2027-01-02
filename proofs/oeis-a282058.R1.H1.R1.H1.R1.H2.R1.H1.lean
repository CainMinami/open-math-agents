import OMAReductions.R_oeis_a282058_R1_H1_R1_H1_R1_H2_R1

-- Problem: oeis-a282058.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: Sudharsan Rajendiran's statement and the reductions of @loopstudioapp,
-- @Alewawa and @walterreade. The next interval is from receipt 160942.
-- Source: https://oeis.org/A282058 (Felix Fröhlich, Z.-W. Sun)

open OMA.S_oeis_a282058

/- The odd inputs outside 1 mod 3 are 6q+3 or 6q+5. In each branch the
   quotient has fifty possible values. Exhibit a triangular index and the
   two odd-square indices, or identify the specified exclusion. -/

set_option maxHeartbeats 3000000 in
private theorem residue3 (q : ℕ) (hl : 50 ≤ q) (hu : q ≤ 99) :
    ¬ IsTri (6*q+3) → 6*q+3 ∉ known → IsTriPlusTwoOddSq (6*q+3) := by
  interval_cases q
  · exact fun _ _ => ⟨22, 0, 3, by decide⟩  -- 303
  · exact fun _ _ => ⟨2, 4, 7, by decide⟩  -- 309
  · exact fun _ _ => ⟨1, 2, 8, by decide⟩  -- 315
  · exact fun _ _ => ⟨5, 4, 7, by decide⟩  -- 321
  · exact fun _ _ => ⟨6, 4, 7, by decide⟩  -- 327
  · exact fun _ _ => ⟨13, 5, 5, by decide⟩  -- 333
  · exact fun _ _ => ⟨1, 3, 8, by decide⟩  -- 339
  · exact fun _ _ => ⟨10, 0, 8, by decide⟩  -- 345
  · exact fun h _ => (h ⟨26, by decide⟩).elim  -- 351
  · exact fun _ h => (h (by decide)).elim  -- 357
  · exact fun _ _ => ⟨1, 0, 9, by decide⟩  -- 363
  · exact fun _ _ => ⟨10, 2, 8, by decide⟩  -- 369
  · exact fun _ _ => ⟨22, 0, 5, by decide⟩  -- 375
  · exact fun _ _ => ⟨13, 0, 8, by decide⟩  -- 381
  · exact fun _ _ => ⟨1, 2, 9, by decide⟩  -- 387
  · exact fun _ _ => ⟨10, 3, 8, by decide⟩  -- 393
  · exact fun _ _ => ⟨22, 2, 5, by decide⟩  -- 399
  · exact fun _ _ => ⟨13, 2, 8, by decide⟩  -- 405
  · exact fun _ _ => ⟨1, 3, 9, by decide⟩  -- 411
  · exact fun _ _ => ⟨10, 0, 9, by decide⟩  -- 417
  · exact fun _ _ => ⟨22, 0, 6, by decide⟩  -- 423
  · exact fun _ _ => ⟨13, 3, 8, by decide⟩  -- 429
  · exact fun h _ => (h ⟨29, by decide⟩).elim  -- 435
  · exact fun _ _ => ⟨10, 2, 9, by decide⟩  -- 441
  · exact fun _ _ => ⟨22, 2, 6, by decide⟩  -- 447
  · exact fun _ _ => ⟨2, 1, 10, by decide⟩  -- 453
  · exact fun _ _ => ⟨1, 6, 8, by decide⟩  -- 459
  · exact fun h _ => (h ⟨30, by decide⟩).elim  -- 465
  · exact fun _ _ => ⟨6, 1, 10, by decide⟩  -- 471
  · exact fun _ _ => ⟨13, 2, 9, by decide⟩  -- 477
  · exact fun _ _ => ⟨1, 5, 9, by decide⟩  -- 483
  · exact fun _ h => (h (by decide)).elim  -- 489
  · exact fun _ _ => ⟨9, 1, 10, by decide⟩  -- 495
  · exact fun _ _ => ⟨13, 3, 9, by decide⟩  -- 501
  · exact fun _ h => (h (by decide)).elim  -- 507
  · exact fun _ _ => ⟨10, 6, 8, by decide⟩  -- 513
  · exact fun _ _ => ⟨25, 2, 6, by decide⟩  -- 519
  · exact fun _ _ => ⟨2, 4, 10, by decide⟩  -- 525
  · exact fun _ _ => ⟨1, 0, 11, by decide⟩  -- 531
  · exact fun _ _ => ⟨5, 4, 10, by decide⟩  -- 537
  · exact fun _ _ => ⟨6, 4, 10, by decide⟩  -- 543
  · exact fun _ _ => ⟨13, 6, 8, by decide⟩  -- 549
  · exact fun _ _ => ⟨1, 2, 11, by decide⟩  -- 555
  · exact fun h _ => (h ⟨33, by decide⟩).elim  -- 561
  · exact fun _ _ => ⟨9, 4, 10, by decide⟩  -- 567
  · exact fun _ _ => ⟨13, 5, 9, by decide⟩  -- 573
  · exact fun _ _ => ⟨1, 3, 11, by decide⟩  -- 579
  · exact fun _ _ => ⟨10, 0, 11, by decide⟩  -- 585
  · exact fun _ _ => ⟨22, 3, 8, by decide⟩  -- 591
  · exact fun _ _ => ⟨29, 4, 4, by decide⟩  -- 597

set_option maxHeartbeats 3000000 in
private theorem residue5 (q : ℕ) (hl : 50 ≤ q) (hu : q ≤ 99) :
    ¬ IsTri (6*q+5) → 6*q+5 ∉ known → IsTriPlusTwoOddSq (6*q+5) := by
  interval_cases q
  · exact fun _ _ => ⟨5, 0, 8, by decide⟩  -- 305
  · exact fun _ _ => ⟨6, 0, 8, by decide⟩  -- 311
  · exact fun _ _ => ⟨2, 2, 8, by decide⟩  -- 317
  · exact fun _ _ => ⟨14, 3, 6, by decide⟩  -- 323
  · exact fun _ _ => ⟨5, 2, 8, by decide⟩  -- 329
  · exact fun _ _ => ⟨6, 2, 8, by decide⟩  -- 335
  · exact fun _ _ => ⟨2, 3, 8, by decide⟩  -- 341
  · exact fun _ _ => ⟨1, 5, 7, by decide⟩  -- 347
  · exact fun _ _ => ⟨5, 3, 8, by decide⟩  -- 353
  · exact fun _ _ => ⟨6, 3, 8, by decide⟩  -- 359
  · exact fun _ _ => ⟨2, 0, 9, by decide⟩  -- 365
  · exact fun _ _ => ⟨1, 1, 9, by decide⟩  -- 371
  · exact fun _ _ => ⟨5, 0, 9, by decide⟩  -- 377
  · exact fun _ _ => ⟨6, 0, 9, by decide⟩  -- 383
  · exact fun _ _ => ⟨2, 2, 9, by decide⟩  -- 389
  · exact fun _ _ => ⟨1, 6, 7, by decide⟩  -- 395
  · exact fun _ _ => ⟨5, 2, 9, by decide⟩  -- 401
  · exact fun _ _ => ⟨6, 2, 9, by decide⟩  -- 407
  · exact fun _ _ => ⟨2, 3, 9, by decide⟩  -- 413
  · exact fun _ _ => ⟨14, 2, 8, by decide⟩  -- 419
  · exact fun _ _ => ⟨5, 3, 9, by decide⟩  -- 425
  · exact fun _ _ => ⟨6, 3, 9, by decide⟩  -- 431
  · exact fun _ _ => ⟨13, 5, 7, by decide⟩  -- 437
  · exact fun _ _ => ⟨1, 0, 10, by decide⟩  -- 443
  · exact fun _ _ => ⟨10, 6, 7, by decide⟩  -- 449
  · exact fun _ _ => ⟨9, 3, 9, by decide⟩  -- 455
  · exact fun _ _ => ⟨2, 6, 8, by decide⟩  -- 461
  · exact fun _ _ => ⟨1, 2, 10, by decide⟩  -- 467
  · exact fun _ _ => ⟨5, 6, 8, by decide⟩  -- 473
  · exact fun _ _ => ⟨6, 6, 8, by decide⟩  -- 479
  · exact fun _ _ => ⟨2, 5, 9, by decide⟩  -- 485
  · exact fun _ _ => ⟨1, 3, 10, by decide⟩  -- 491
  · exact fun _ _ => ⟨5, 5, 9, by decide⟩  -- 497
  · exact fun _ _ => ⟨6, 5, 9, by decide⟩  -- 503
  · exact fun _ _ => ⟨18, 3, 8, by decide⟩  -- 509
  · exact fun _ _ => ⟨1, 7, 8, by decide⟩  -- 515
  · exact fun _ _ => ⟨10, 2, 10, by decide⟩  -- 521
  · exact fun _ _ => ⟨9, 5, 9, by decide⟩  -- 527
  · exact fun _ _ => ⟨2, 0, 11, by decide⟩  -- 533
  · exact fun _ _ => ⟨1, 1, 11, by decide⟩  -- 539
  · exact fun _ _ => ⟨5, 0, 11, by decide⟩  -- 545
  · exact fun _ _ => ⟨6, 0, 11, by decide⟩  -- 551
  · exact fun _ _ => ⟨2, 2, 11, by decide⟩  -- 557
  · exact fun _ _ => ⟨1, 5, 10, by decide⟩  -- 563
  · exact fun _ _ => ⟨5, 2, 11, by decide⟩  -- 569
  · exact fun _ _ => ⟨6, 2, 11, by decide⟩  -- 575
  · exact fun _ _ => ⟨2, 3, 11, by decide⟩  -- 581
  · exact fun _ _ => ⟨1, 7, 9, by decide⟩  -- 587
  · exact fun _ _ => ⟨5, 3, 11, by decide⟩  -- 593
  · exact fun _ _ => ⟨6, 3, 11, by decide⟩  -- 599

theorem OMA.solution : OMA.R_oeis_a282058_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu hodd hmod
  obtain ⟨j, hj⟩ := hodd
  have hr : n = 6 * (n / 6) + 3 ∨ n = 6 * (n / 6) + 5 := by omega
  have hlo : 50 ≤ n / 6 := by omega
  have hhi : n / 6 ≤ 99 := by omega
  rcases hr with h | h
  · rw [h]
    exact residue3 (n / 6) hlo hhi
  · rw [h]
    exact residue5 (n / 6) hlo hhi
