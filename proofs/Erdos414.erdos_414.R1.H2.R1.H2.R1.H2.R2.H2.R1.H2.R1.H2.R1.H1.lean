import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

open Erdos414

namespace Erdos414Certificate

-- Each divisor up to 170 contributes once. Count its partner as well
-- precisely when that partner lies above the cutoff.
private def wt (n d : ℕ) : ℕ :=
  if n % d = 0 then (if 170 < n / d then 2 else 1) else 0

private def count (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => count n j + wt n (j + 1)

private theorem count_sum (n j : ℕ) :
    count n j = ∑ i ∈ Finset.range j, wt n (i + 1) := by
  induction j with
  | zero => simp [count]
  | succ j ih => rw [count, Finset.sum_range_succ, ih]

private theorem count_le (n j : ℕ) : count n j ≤ 2 * j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    have hw : wt n (j + 1) ≤ 2 := by
      unfold wt
      split_ifs <;> decide
    rw [count, Nat.mul_succ]
    exact Nat.add_le_add ih hw

private def indices (n : ℕ) : Finset ℕ :=
  (Finset.range 170).filter fun i => n % (i + 1) = 0

private theorem mem_indices {i n : ℕ} :
    i ∈ indices n ↔ i < 170 ∧ i + 1 ∣ n := by
  rw [indices, Finset.mem_filter, Finset.mem_range, Nat.dvd_iff_mod_eq_zero]

private theorem count_cards (n : ℕ) :
    count n 170 = (indices n).card +
      ((indices n).filter fun i => 170 < n / (i + 1)).card := by
  have ones (s : Finset ℕ) : s.card = ∑ _i ∈ s, (1 : ℕ) := by simp
  rw [count_sum, ones, ones]
  simp only [indices, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold wt
  split_ifs <;> rfl

private theorem small_card {n : ℕ} (hn : 0 < n) :
    (indices n).card = (n.divisors.filter fun d => d ≤ 170).card := by
  refine Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi', hd⟩ := mem_indices.mp hi
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hi'⟩
  · intro i _ j _ hij
    exact Nat.succ.inj hij
  · intro d hd
    obtain ⟨hd', hu⟩ := Finset.mem_filter.mp hd
    have dvd := (Nat.mem_divisors.mp hd').1
    have hp := Nat.pos_of_dvd_of_pos dvd hn
    have he : d - 1 + 1 = d := Nat.sub_add_cancel hp
    refine ⟨d - 1, mem_indices.mpr ⟨by omega, ?_⟩, he⟩
    rw [he]
    exact dvd

-- On divisors of a positive number, taking the complementary divisor
-- is an involution. Above 170 its image is small since 171² > 28566.
private theorem large_card {n : ℕ} (hn : 0 < n) (hu : n ≤ 28566) :
    ((indices n).filter fun i => 170 < n / (i + 1)).card =
      (n.divisors.filter fun d => ¬ d ≤ 170).card := by
  refine Finset.card_bij (fun i _ => n / (i + 1)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi', hgt⟩ := Finset.mem_filter.mp hi
    have hd := (mem_indices.mp hi').2
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hn.ne'⟩, not_le.mpr hgt⟩
  · intro i hi j hj hij
    have di := (mem_indices.mp (Finset.mem_filter.mp hi).1).2
    have dj := (mem_indices.mp (Finset.mem_filter.mp hj).1).2
    have he := congrArg (fun x => n / x) hij
    change n / (n / (i + 1)) = n / (n / (j + 1)) at he
    rw [Nat.div_div_self di hn.ne', Nat.div_div_self dj hn.ne'] at he
    exact Nat.succ.inj he
  · intro d hd
    obtain ⟨hd', hgt⟩ := Finset.mem_filter.mp hd
    have dvd := (Nat.mem_divisors.mp hd').1
    have hq := Nat.div_dvd_of_dvd dvd
    have hp := Nat.pos_of_dvd_of_pos hq hn
    have hsmall : n / d ≤ 170 := by
      by_contra hbig
      have hmul := Nat.mul_le_mul (by omega : 171 ≤ n / d) (by omega : 171 ≤ d)
      rw [Nat.div_mul_cancel dvd] at hmul
      omega
    have he : n / d - 1 + 1 = n / d := Nat.sub_add_cancel hp
    have hinv : n / (n / d - 1 + 1) = d := by
      rw [he, Nat.div_div_self dvd hn.ne']
    refine ⟨n / d - 1, ?_, hinv⟩
    rw [Finset.mem_filter, mem_indices, hinv, he]
    exact ⟨⟨by omega, hq⟩, lt_of_not_ge hgt⟩

private theorem cardEq {n : ℕ} (hn : 0 < n) (hu : n ≤ 28566) :
    n.divisors.card = count n 170 := by
  rw [count_cards, small_card hn, large_card hn hu]
  exact (Finset.card_filter_add_card_filter_not (s := n.divisors) (fun d => d ≤ 170)).symm

private theorem step_bounds {n : ℕ} (hn : 0 < n) (hu : n ≤ 28000) :
    n < h n ∧ h n ≤ n + 340 := by
  have hone : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
  have hp : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, hone⟩
  have hb : n.divisors.card ≤ 340 := by
    rw [cardEq hn (by omega)]
    exact count_le n 170
  unfold h
  omega

private def Hit (n : ℕ) : Prop := ∃ i : ℕ, h^[i] n = 28566

private theorem back {n y : ℕ} (e : h n = y) (hy : Hit y) : Hit n := by
  obtain ⟨i, hi⟩ := hy
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, e, hi]⟩

private theorem edge (n y : ℕ) (hp : 0 < n) (hu : n ≤ 28566)
    (e : n + count n 170 = y) (hy : Hit y) : Hit n := by
  refine back (n := n) ?_ hy
  rw [h, cardEq hp hu, e]

-- Destinations precede their sources so that paths share their tails.
private theorem hit28566 : Hit 28566 := ⟨0, rfl⟩
private theorem hit28562 : Hit 28562 :=
  edge 28562 28566 (by decide) (by decide) (by decide +kernel) hit28566
private theorem hit28561 : Hit 28561 :=
  edge 28561 28566 (by decide) (by decide) (by decide +kernel) hit28566
private theorem hit28559 : Hit 28559 :=
  edge 28559 28561 (by decide) (by decide) (by decide +kernel) hit28561
private theorem hit28555 : Hit 28555 :=
  edge 28555 28559 (by decide) (by decide) (by decide +kernel) hit28559
private theorem hit28554 : Hit 28554 :=
  edge 28554 28562 (by decide) (by decide) (by decide +kernel) hit28562
private theorem hit28539 : Hit 28539 :=
  edge 28539 28555 (by decide) (by decide) (by decide +kernel) hit28555
private theorem hit28537 : Hit 28537 :=
  edge 28537 28539 (by decide) (by decide) (by decide +kernel) hit28539
private theorem hit28530 : Hit 28530 :=
  edge 28530 28554 (by decide) (by decide) (by decide +kernel) hit28554
private theorem hit28525 : Hit 28525 :=
  edge 28525 28537 (by decide) (by decide) (by decide +kernel) hit28537
private theorem hit28522 : Hit 28522 :=
  edge 28522 28530 (by decide) (by decide) (by decide +kernel) hit28530
private theorem hit28509 : Hit 28509 :=
  edge 28509 28525 (by decide) (by decide) (by decide +kernel) hit28525
private theorem hit28503 : Hit 28503 :=
  edge 28503 28509 (by decide) (by decide) (by decide +kernel) hit28509
private theorem hit28495 : Hit 28495 :=
  edge 28495 28503 (by decide) (by decide) (by decide +kernel) hit28503
private theorem hit28491 : Hit 28491 :=
  edge 28491 28495 (by decide) (by decide) (by decide +kernel) hit28495
private theorem hit28490 : Hit 28490 :=
  edge 28490 28522 (by decide) (by decide) (by decide +kernel) hit28522
private theorem hit28487 : Hit 28487 :=
  edge 28487 28491 (by decide) (by decide) (by decide +kernel) hit28491
private theorem hit28486 : Hit 28486 :=
  edge 28486 28490 (by decide) (by decide) (by decide +kernel) hit28490
private theorem hit28484 : Hit 28484 :=
  edge 28484 28490 (by decide) (by decide) (by decide +kernel) hit28490
private theorem hit28479 : Hit 28479 :=
  edge 28479 28487 (by decide) (by decide) (by decide +kernel) hit28487
private theorem hit28478 : Hit 28478 :=
  edge 28478 28486 (by decide) (by decide) (by decide +kernel) hit28486
private theorem hit28477 : Hit 28477 :=
  edge 28477 28479 (by decide) (by decide) (by decide +kernel) hit28479
private theorem hit28469 : Hit 28469 :=
  edge 28469 28477 (by decide) (by decide) (by decide +kernel) hit28477
private theorem hit28464 : Hit 28464 :=
  edge 28464 28484 (by decide) (by decide) (by decide +kernel) hit28484
private theorem hit28462 : Hit 28462 :=
  edge 28462 28478 (by decide) (by decide) (by decide +kernel) hit28478
private theorem hit28461 : Hit 28461 :=
  edge 28461 28469 (by decide) (by decide) (by decide +kernel) hit28469
private theorem hit28456 : Hit 28456 :=
  edge 28456 28464 (by decide) (by decide) (by decide +kernel) hit28464
private theorem hit28450 : Hit 28450 :=
  edge 28450 28462 (by decide) (by decide) (by decide +kernel) hit28462
private theorem hit28449 : Hit 28449 :=
  edge 28449 28461 (by decide) (by decide) (by decide +kernel) hit28461
private theorem hit28447 : Hit 28447 :=
  edge 28447 28449 (by decide) (by decide) (by decide +kernel) hit28449
private theorem hit28435 : Hit 28435 :=
  edge 28435 28447 (by decide) (by decide) (by decide +kernel) hit28447
private theorem hit28434 : Hit 28434 :=
  edge 28434 28450 (by decide) (by decide) (by decide +kernel) hit28450
private theorem hit28427 : Hit 28427 :=
  edge 28427 28435 (by decide) (by decide) (by decide +kernel) hit28435
private theorem hit28426 : Hit 28426 :=
  edge 28426 28434 (by decide) (by decide) (by decide +kernel) hit28434
private theorem hit28424 : Hit 28424 :=
  edge 28424 28456 (by decide) (by decide) (by decide +kernel) hit28456
private theorem hit28423 : Hit 28423 :=
  edge 28423 28427 (by decide) (by decide) (by decide +kernel) hit28427
private theorem hit28419 : Hit 28419 :=
  edge 28419 28423 (by decide) (by decide) (by decide +kernel) hit28423
private theorem hit28418 : Hit 28418 :=
  edge 28418 28426 (by decide) (by decide) (by decide +kernel) hit28426
private theorem hit28415 : Hit 28415 :=
  edge 28415 28419 (by decide) (by decide) (by decide +kernel) hit28419
private theorem hit28414 : Hit 28414 :=
  edge 28414 28418 (by decide) (by decide) (by decide +kernel) hit28418
private theorem hit28410 : Hit 28410 :=
  edge 28410 28426 (by decide) (by decide) (by decide +kernel) hit28426
private theorem hit28408 : Hit 28408 :=
  edge 28408 28424 (by decide) (by decide) (by decide +kernel) hit28424
private theorem hit28407 : Hit 28407 :=
  edge 28407 28415 (by decide) (by decide) (by decide +kernel) hit28415
private theorem hit28406 : Hit 28406 :=
  edge 28406 28414 (by decide) (by decide) (by decide +kernel) hit28414
private theorem hit28398 : Hit 28398 :=
  edge 28398 28406 (by decide) (by decide) (by decide +kernel) hit28406
private theorem hit28396 : Hit 28396 :=
  edge 28396 28408 (by decide) (by decide) (by decide +kernel) hit28408
private theorem hit28395 : Hit 28395 :=
  edge 28395 28407 (by decide) (by decide) (by decide +kernel) hit28407
private theorem hit28393 : Hit 28393 :=
  edge 28393 28395 (by decide) (by decide) (by decide +kernel) hit28395
private theorem hit28389 : Hit 28389 :=
  edge 28389 28393 (by decide) (by decide) (by decide +kernel) hit28393
private theorem hit28387 : Hit 28387 :=
  edge 28387 28389 (by decide) (by decide) (by decide +kernel) hit28389
private theorem hit28385 : Hit 28385 :=
  edge 28385 28393 (by decide) (by decide) (by decide +kernel) hit28393
private theorem hit28384 : Hit 28384 :=
  edge 28384 28396 (by decide) (by decide) (by decide +kernel) hit28396
private theorem hit28383 : Hit 28383 :=
  edge 28383 28387 (by decide) (by decide) (by decide +kernel) hit28387
private theorem hit28381 : Hit 28381 :=
  edge 28381 28385 (by decide) (by decide) (by decide +kernel) hit28385
private theorem hit28376 : Hit 28376 :=
  edge 28376 28384 (by decide) (by decide) (by decide +kernel) hit28384
private theorem hit28371 : Hit 28371 :=
  edge 28371 28383 (by decide) (by decide) (by decide +kernel) hit28383
private theorem hit28368 : Hit 28368 :=
  edge 28368 28398 (by decide) (by decide) (by decide +kernel) hit28398
private theorem hit28367 : Hit 28367 :=
  edge 28367 28371 (by decide) (by decide) (by decide +kernel) hit28371
private theorem hit28365 : Hit 28365 :=
  edge 28365 28381 (by decide) (by decide) (by decide +kernel) hit28381
private theorem hit28364 : Hit 28364 :=
  edge 28364 28376 (by decide) (by decide) (by decide +kernel) hit28376
private theorem hit28363 : Hit 28363 :=
  edge 28363 28367 (by decide) (by decide) (by decide +kernel) hit28367
private theorem hit28361 : Hit 28361 :=
  edge 28361 28365 (by decide) (by decide) (by decide +kernel) hit28365
private theorem hit28355 : Hit 28355 :=
  edge 28355 28363 (by decide) (by decide) (by decide +kernel) hit28363
private theorem hit28353 : Hit 28353 :=
  edge 28353 28361 (by decide) (by decide) (by decide +kernel) hit28361
private theorem hit28351 : Hit 28351 :=
  edge 28351 28353 (by decide) (by decide) (by decide +kernel) hit28353
private theorem hit28350 : Hit 28350 :=
  edge 28350 28410 (by decide) (by decide) (by decide +kernel) hit28410
private theorem hit28349 : Hit 28349 :=
  edge 28349 28351 (by decide) (by decide) (by decide +kernel) hit28351
private theorem hit28347 : Hit 28347 :=
  edge 28347 28355 (by decide) (by decide) (by decide +kernel) hit28355
private theorem hit28346 : Hit 28346 :=
  edge 28346 28350 (by decide) (by decide) (by decide +kernel) hit28350
private theorem hit28345 : Hit 28345 :=
  edge 28345 28349 (by decide) (by decide) (by decide +kernel) hit28349
private theorem hit28343 : Hit 28343 :=
  edge 28343 28347 (by decide) (by decide) (by decide +kernel) hit28347
private theorem hit28342 : Hit 28342 :=
  edge 28342 28350 (by decide) (by decide) (by decide +kernel) hit28350
private theorem hit28341 : Hit 28341 :=
  edge 28341 28353 (by decide) (by decide) (by decide +kernel) hit28353
private theorem hit28340 : Hit 28340 :=
  edge 28340 28364 (by decide) (by decide) (by decide +kernel) hit28364
private theorem hit28339 : Hit 28339 :=
  edge 28339 28343 (by decide) (by decide) (by decide +kernel) hit28343
private theorem hit28338 : Hit 28338 :=
  edge 28338 28346 (by decide) (by decide) (by decide +kernel) hit28346
private theorem hit28337 : Hit 28337 :=
  edge 28337 28341 (by decide) (by decide) (by decide +kernel) hit28341
private theorem hit28336 : Hit 28336 :=
  edge 28336 28376 (by decide) (by decide) (by decide +kernel) hit28376
private theorem hit28335 : Hit 28335 :=
  edge 28335 28343 (by decide) (by decide) (by decide +kernel) hit28343
private theorem hit28334 : Hit 28334 :=
  edge 28334 28342 (by decide) (by decide) (by decide +kernel) hit28342
private theorem hit28333 : Hit 28333 :=
  edge 28333 28337 (by decide) (by decide) (by decide +kernel) hit28337
private theorem hit28332 : Hit 28332 :=
  edge 28332 28350 (by decide) (by decide) (by decide +kernel) hit28350
private theorem hit28331 : Hit 28331 :=
  edge 28331 28335 (by decide) (by decide) (by decide +kernel) hit28335
private theorem hit28330 : Hit 28330 :=
  edge 28330 28338 (by decide) (by decide) (by decide +kernel) hit28338
private theorem hit28329 : Hit 28329 :=
  edge 28329 28345 (by decide) (by decide) (by decide +kernel) hit28345
private theorem hit28328 : Hit 28328 :=
  edge 28328 28336 (by decide) (by decide) (by decide +kernel) hit28336
private theorem hit28327 : Hit 28327 :=
  edge 28327 28331 (by decide) (by decide) (by decide +kernel) hit28331
private theorem hit28326 : Hit 28326 :=
  edge 28326 28334 (by decide) (by decide) (by decide +kernel) hit28334
private theorem hit28325 : Hit 28325 :=
  edge 28325 28337 (by decide) (by decide) (by decide +kernel) hit28337
private theorem hit28324 : Hit 28324 :=
  edge 28324 28336 (by decide) (by decide) (by decide +kernel) hit28336
private theorem hit28323 : Hit 28323 :=
  edge 28323 28331 (by decide) (by decide) (by decide +kernel) hit28331
private theorem hit28322 : Hit 28322 :=
  edge 28322 28340 (by decide) (by decide) (by decide +kernel) hit28340
private theorem hit28321 : Hit 28321 :=
  edge 28321 28325 (by decide) (by decide) (by decide +kernel) hit28325
private theorem hit28320 : Hit 28320 :=
  edge 28320 28368 (by decide) (by decide) (by decide +kernel) hit28368
private theorem hit28319 : Hit 28319 :=
  edge 28319 28321 (by decide) (by decide) (by decide +kernel) hit28321
private theorem hit28318 : Hit 28318 :=
  edge 28318 28322 (by decide) (by decide) (by decide +kernel) hit28322
private theorem hit28317 : Hit 28317 :=
  edge 28317 28321 (by decide) (by decide) (by decide +kernel) hit28321
private theorem hit28316 : Hit 28316 :=
  edge 28316 28322 (by decide) (by decide) (by decide +kernel) hit28322
private theorem hit28315 : Hit 28315 :=
  edge 28315 28323 (by decide) (by decide) (by decide +kernel) hit28323
private theorem hit28314 : Hit 28314 :=
  edge 28314 28350 (by decide) (by decide) (by decide +kernel) hit28350
private theorem hit28313 : Hit 28313 :=
  edge 28313 28317 (by decide) (by decide) (by decide +kernel) hit28317
private theorem hit28312 : Hit 28312 :=
  edge 28312 28320 (by decide) (by decide) (by decide +kernel) hit28320
private theorem hit28311 : Hit 28311 :=
  edge 28311 28315 (by decide) (by decide) (by decide +kernel) hit28315
private theorem hit28310 : Hit 28310 :=
  edge 28310 28326 (by decide) (by decide) (by decide +kernel) hit28326
private theorem hit28309 : Hit 28309 :=
  edge 28309 28311 (by decide) (by decide) (by decide +kernel) hit28311
private theorem hit28308 : Hit 28308 :=
  edge 28308 28332 (by decide) (by decide) (by decide +kernel) hit28332
private theorem hit28307 : Hit 28307 :=
  edge 28307 28309 (by decide) (by decide) (by decide +kernel) hit28309
private theorem hit28306 : Hit 28306 :=
  edge 28306 28310 (by decide) (by decide) (by decide +kernel) hit28310
private theorem hit28305 : Hit 28305 :=
  edge 28305 28329 (by decide) (by decide) (by decide +kernel) hit28329
private theorem hit28304 : Hit 28304 :=
  edge 28304 28324 (by decide) (by decide) (by decide +kernel) hit28324
private theorem hit28303 : Hit 28303 :=
  edge 28303 28311 (by decide) (by decide) (by decide +kernel) hit28311
private theorem hit28302 : Hit 28302 :=
  edge 28302 28318 (by decide) (by decide) (by decide +kernel) hit28318
private theorem hit28301 : Hit 28301 :=
  edge 28301 28309 (by decide) (by decide) (by decide +kernel) hit28309
private theorem hit28300 : Hit 28300 :=
  edge 28300 28318 (by decide) (by decide) (by decide +kernel) hit28318
private theorem hit28299 : Hit 28299 :=
  edge 28299 28303 (by decide) (by decide) (by decide +kernel) hit28303
private theorem hit28298 : Hit 28298 :=
  edge 28298 28302 (by decide) (by decide) (by decide +kernel) hit28302
private theorem hit28297 : Hit 28297 :=
  edge 28297 28299 (by decide) (by decide) (by decide +kernel) hit28299
private theorem hit28296 : Hit 28296 :=
  edge 28296 28328 (by decide) (by decide) (by decide +kernel) hit28328
private theorem hit28295 : Hit 28295 :=
  edge 28295 28299 (by decide) (by decide) (by decide +kernel) hit28299
private theorem hit28294 : Hit 28294 :=
  edge 28294 28310 (by decide) (by decide) (by decide +kernel) hit28310
private theorem hit28293 : Hit 28293 :=
  edge 28293 28297 (by decide) (by decide) (by decide +kernel) hit28297
private theorem hit28292 : Hit 28292 :=
  edge 28292 28304 (by decide) (by decide) (by decide +kernel) hit28304
private theorem hit28291 : Hit 28291 :=
  edge 28291 28295 (by decide) (by decide) (by decide +kernel) hit28295
private theorem hit28290 : Hit 28290 :=
  edge 28290 28322 (by decide) (by decide) (by decide +kernel) hit28322
private theorem hit28289 : Hit 28289 :=
  edge 28289 28291 (by decide) (by decide) (by decide +kernel) hit28291
private theorem hit28288 : Hit 28288 :=
  edge 28288 28320 (by decide) (by decide) (by decide +kernel) hit28320
private theorem hit28287 : Hit 28287 :=
  edge 28287 28299 (by decide) (by decide) (by decide +kernel) hit28299
private theorem hit28286 : Hit 28286 :=
  edge 28286 28290 (by decide) (by decide) (by decide +kernel) hit28290
private theorem hit28285 : Hit 28285 :=
  edge 28285 28289 (by decide) (by decide) (by decide +kernel) hit28289
private theorem hit28284 : Hit 28284 :=
  edge 28284 28296 (by decide) (by decide) (by decide +kernel) hit28296
private theorem hit28283 : Hit 28283 :=
  edge 28283 28285 (by decide) (by decide) (by decide +kernel) hit28285
private theorem hit28282 : Hit 28282 :=
  edge 28282 28290 (by decide) (by decide) (by decide +kernel) hit28290
private theorem hit28281 : Hit 28281 :=
  edge 28281 28289 (by decide) (by decide) (by decide +kernel) hit28289
private theorem hit28280 : Hit 28280 :=
  edge 28280 28312 (by decide) (by decide) (by decide +kernel) hit28312
private theorem hit28279 : Hit 28279 :=
  edge 28279 28281 (by decide) (by decide) (by decide +kernel) hit28281
private theorem hit28278 : Hit 28278 :=
  edge 28278 28290 (by decide) (by decide) (by decide +kernel) hit28290
private theorem hit28277 : Hit 28277 :=
  edge 28277 28279 (by decide) (by decide) (by decide +kernel) hit28279
private theorem hit28276 : Hit 28276 :=
  edge 28276 28282 (by decide) (by decide) (by decide +kernel) hit28282
private theorem hit28275 : Hit 28275 :=
  edge 28275 28299 (by decide) (by decide) (by decide +kernel) hit28299
private theorem hit28274 : Hit 28274 :=
  edge 28274 28282 (by decide) (by decide) (by decide +kernel) hit28282
private theorem hit28273 : Hit 28273 :=
  edge 28273 28279 (by decide) (by decide) (by decide +kernel) hit28279
private theorem hit28272 : Hit 28272 :=
  edge 28272 28312 (by decide) (by decide) (by decide +kernel) hit28312
private theorem hit28271 : Hit 28271 :=
  edge 28271 28275 (by decide) (by decide) (by decide +kernel) hit28275
private theorem hit28270 : Hit 28270 :=
  edge 28270 28286 (by decide) (by decide) (by decide +kernel) hit28286
private theorem hit28269 : Hit 28269 :=
  edge 28269 28279 (by decide) (by decide) (by decide +kernel) hit28279
private theorem hit28268 : Hit 28268 :=
  edge 28268 28280 (by decide) (by decide) (by decide +kernel) hit28280
private theorem hit28267 : Hit 28267 :=
  edge 28267 28271 (by decide) (by decide) (by decide +kernel) hit28271
private theorem hit28266 : Hit 28266 :=
  edge 28266 28282 (by decide) (by decide) (by decide +kernel) hit28282
private theorem hit28265 : Hit 28265 :=
  edge 28265 28269 (by decide) (by decide) (by decide +kernel) hit28269
private theorem hit28264 : Hit 28264 :=
  edge 28264 28272 (by decide) (by decide) (by decide +kernel) hit28272
private theorem hit28263 : Hit 28263 :=
  edge 28263 28267 (by decide) (by decide) (by decide +kernel) hit28267
private theorem hit28262 : Hit 28262 :=
  edge 28262 28270 (by decide) (by decide) (by decide +kernel) hit28270
private theorem hit28261 : Hit 28261 :=
  edge 28261 28265 (by decide) (by decide) (by decide +kernel) hit28265
private theorem hit28260 : Hit 28260 :=
  edge 28260 28296 (by decide) (by decide) (by decide +kernel) hit28296
private theorem hit28259 : Hit 28259 :=
  edge 28259 28267 (by decide) (by decide) (by decide +kernel) hit28267
private theorem hit28258 : Hit 28258 :=
  edge 28258 28266 (by decide) (by decide) (by decide +kernel) hit28266
private theorem hit28257 : Hit 28257 :=
  edge 28257 28261 (by decide) (by decide) (by decide +kernel) hit28261
private theorem hit28256 : Hit 28256 :=
  edge 28256 28268 (by decide) (by decide) (by decide +kernel) hit28268
private theorem hit28255 : Hit 28255 :=
  edge 28255 28259 (by decide) (by decide) (by decide +kernel) hit28259
private theorem hit28254 : Hit 28254 :=
  edge 28254 28270 (by decide) (by decide) (by decide +kernel) hit28270
private theorem hit28253 : Hit 28253 :=
  edge 28253 28257 (by decide) (by decide) (by decide +kernel) hit28257
private theorem hit28252 : Hit 28252 :=
  edge 28252 28264 (by decide) (by decide) (by decide +kernel) hit28264
private theorem hit28251 : Hit 28251 :=
  edge 28251 28263 (by decide) (by decide) (by decide +kernel) hit28263
private theorem hit28250 : Hit 28250 :=
  edge 28250 28266 (by decide) (by decide) (by decide +kernel) hit28266
private theorem hit28249 : Hit 28249 :=
  edge 28249 28257 (by decide) (by decide) (by decide +kernel) hit28257
private theorem hit28248 : Hit 28248 :=
  edge 28248 28280 (by decide) (by decide) (by decide +kernel) hit28280
private theorem hit28247 : Hit 28247 :=
  edge 28247 28251 (by decide) (by decide) (by decide +kernel) hit28251
private theorem hit28246 : Hit 28246 :=
  edge 28246 28254 (by decide) (by decide) (by decide +kernel) hit28254
private theorem hit28245 : Hit 28245 :=
  edge 28245 28261 (by decide) (by decide) (by decide +kernel) hit28261
private theorem hit28244 : Hit 28244 :=
  edge 28244 28256 (by decide) (by decide) (by decide +kernel) hit28256
private theorem hit28243 : Hit 28243 :=
  edge 28243 28247 (by decide) (by decide) (by decide +kernel) hit28247
private theorem hit28242 : Hit 28242 :=
  edge 28242 28258 (by decide) (by decide) (by decide +kernel) hit28258
private theorem hit28241 : Hit 28241 :=
  edge 28241 28245 (by decide) (by decide) (by decide +kernel) hit28245
private theorem hit28240 : Hit 28240 :=
  edge 28240 28260 (by decide) (by decide) (by decide +kernel) hit28260
private theorem hit28239 : Hit 28239 :=
  edge 28239 28243 (by decide) (by decide) (by decide +kernel) hit28243
private theorem hit28238 : Hit 28238 :=
  edge 28238 28246 (by decide) (by decide) (by decide +kernel) hit28246
private theorem hit28237 : Hit 28237 :=
  edge 28237 28245 (by decide) (by decide) (by decide +kernel) hit28245
private theorem hit28236 : Hit 28236 :=
  edge 28236 28260 (by decide) (by decide) (by decide +kernel) hit28260
private theorem hit28235 : Hit 28235 :=
  edge 28235 28239 (by decide) (by decide) (by decide +kernel) hit28239
private theorem hit28234 : Hit 28234 :=
  edge 28234 28242 (by decide) (by decide) (by decide +kernel) hit28242
private theorem hit28233 : Hit 28233 :=
  edge 28233 28239 (by decide) (by decide) (by decide +kernel) hit28239
private theorem hit28232 : Hit 28232 :=
  edge 28232 28240 (by decide) (by decide) (by decide +kernel) hit28240
private theorem hit28231 : Hit 28231 :=
  edge 28231 28239 (by decide) (by decide) (by decide +kernel) hit28239
private theorem hit28230 : Hit 28230 :=
  edge 28230 28246 (by decide) (by decide) (by decide +kernel) hit28246
private theorem hit28229 : Hit 28229 :=
  edge 28229 28231 (by decide) (by decide) (by decide +kernel) hit28231
private theorem hit28228 : Hit 28228 :=
  edge 28228 28234 (by decide) (by decide) (by decide +kernel) hit28234
private theorem hit28227 : Hit 28227 :=
  edge 28227 28233 (by decide) (by decide) (by decide +kernel) hit28233
private theorem hit28226 : Hit 28226 :=
  edge 28226 28234 (by decide) (by decide) (by decide +kernel) hit28234
private theorem hit28225 : Hit 28225 :=
  edge 28225 28231 (by decide) (by decide) (by decide +kernel) hit28231
private theorem hit28224 : Hit 28224 :=
  edge 28224 28287 (by decide) (by decide) (by decide +kernel) hit28287
private theorem hit28223 : Hit 28223 :=
  edge 28223 28229 (by decide) (by decide) (by decide +kernel) hit28229
private theorem hit28222 : Hit 28222 :=
  edge 28222 28230 (by decide) (by decide) (by decide +kernel) hit28230
private theorem hit28221 : Hit 28221 :=
  edge 28221 28229 (by decide) (by decide) (by decide +kernel) hit28229
private theorem hit28220 : Hit 28220 :=
  edge 28220 28244 (by decide) (by decide) (by decide +kernel) hit28244
private theorem hit28219 : Hit 28219 :=
  edge 28219 28221 (by decide) (by decide) (by decide +kernel) hit28221
private theorem hit28218 : Hit 28218 :=
  edge 28218 28226 (by decide) (by decide) (by decide +kernel) hit28226
private theorem hit28217 : Hit 28217 :=
  edge 28217 28225 (by decide) (by decide) (by decide +kernel) hit28225
private theorem hit28216 : Hit 28216 :=
  edge 28216 28224 (by decide) (by decide) (by decide +kernel) hit28224
private theorem hit28215 : Hit 28215 :=
  edge 28215 28247 (by decide) (by decide) (by decide +kernel) hit28247
private theorem hit28214 : Hit 28214 :=
  edge 28214 28218 (by decide) (by decide) (by decide +kernel) hit28218
private theorem hit28213 : Hit 28213 :=
  edge 28213 28217 (by decide) (by decide) (by decide +kernel) hit28217
private theorem hit28212 : Hit 28212 :=
  edge 28212 28224 (by decide) (by decide) (by decide +kernel) hit28224
private theorem hit28211 : Hit 28211 :=
  edge 28211 28213 (by decide) (by decide) (by decide +kernel) hit28213
private theorem hit28210 : Hit 28210 :=
  edge 28210 28242 (by decide) (by decide) (by decide +kernel) hit28242
private theorem hit28209 : Hit 28209 :=
  edge 28209 28213 (by decide) (by decide) (by decide +kernel) hit28213
private theorem hit28208 : Hit 28208 :=
  edge 28208 28228 (by decide) (by decide) (by decide +kernel) hit28228
private theorem hit28207 : Hit 28207 :=
  edge 28207 28211 (by decide) (by decide) (by decide +kernel) hit28211
private theorem hit28206 : Hit 28206 :=
  edge 28206 28218 (by decide) (by decide) (by decide +kernel) hit28218
private theorem hit28205 : Hit 28205 :=
  edge 28205 28209 (by decide) (by decide) (by decide +kernel) hit28209
private theorem hit28204 : Hit 28204 :=
  edge 28204 28216 (by decide) (by decide) (by decide +kernel) hit28216
private theorem hit28203 : Hit 28203 :=
  edge 28203 28219 (by decide) (by decide) (by decide +kernel) hit28219
private theorem hit28202 : Hit 28202 :=
  edge 28202 28210 (by decide) (by decide) (by decide +kernel) hit28210
private theorem hit28201 : Hit 28201 :=
  edge 28201 28203 (by decide) (by decide) (by decide +kernel) hit28203
private theorem hit28200 : Hit 28200 :=
  edge 28200 28248 (by decide) (by decide) (by decide +kernel) hit28248
private theorem hit28199 : Hit 28199 :=
  edge 28199 28203 (by decide) (by decide) (by decide +kernel) hit28203
private theorem hit28198 : Hit 28198 :=
  edge 28198 28206 (by decide) (by decide) (by decide +kernel) hit28206
private theorem hit28197 : Hit 28197 :=
  edge 28197 28209 (by decide) (by decide) (by decide +kernel) hit28209
private theorem hit28196 : Hit 28196 :=
  edge 28196 28220 (by decide) (by decide) (by decide +kernel) hit28220
private theorem hit28195 : Hit 28195 :=
  edge 28195 28199 (by decide) (by decide) (by decide +kernel) hit28199
private theorem hit28194 : Hit 28194 :=
  edge 28194 28210 (by decide) (by decide) (by decide +kernel) hit28210
private theorem hit28193 : Hit 28193 :=
  edge 28193 28199 (by decide) (by decide) (by decide +kernel) hit28199
private theorem hit28192 : Hit 28192 :=
  edge 28192 28204 (by decide) (by decide) (by decide +kernel) hit28204
private theorem hit28191 : Hit 28191 :=
  edge 28191 28195 (by decide) (by decide) (by decide +kernel) hit28195
private theorem hit28190 : Hit 28190 :=
  edge 28190 28198 (by decide) (by decide) (by decide +kernel) hit28198
private theorem hit28189 : Hit 28189 :=
  edge 28189 28193 (by decide) (by decide) (by decide +kernel) hit28193
private theorem hit28188 : Hit 28188 :=
  edge 28188 28224 (by decide) (by decide) (by decide +kernel) hit28224
private theorem hit28187 : Hit 28187 :=
  edge 28187 28191 (by decide) (by decide) (by decide +kernel) hit28191
private theorem hit28186 : Hit 28186 :=
  edge 28186 28194 (by decide) (by decide) (by decide +kernel) hit28194
private theorem hit28185 : Hit 28185 :=
  edge 28185 28193 (by decide) (by decide) (by decide +kernel) hit28193
private theorem hit28184 : Hit 28184 :=
  edge 28184 28200 (by decide) (by decide) (by decide +kernel) hit28200
private theorem hit28183 : Hit 28183 :=
  edge 28183 28185 (by decide) (by decide) (by decide +kernel) hit28185
private theorem hit28182 : Hit 28182 :=
  edge 28182 28214 (by decide) (by decide) (by decide +kernel) hit28214
private theorem hit28181 : Hit 28181 :=
  edge 28181 28183 (by decide) (by decide) (by decide +kernel) hit28183
private theorem hit28180 : Hit 28180 :=
  edge 28180 28192 (by decide) (by decide) (by decide +kernel) hit28192
private theorem hit28179 : Hit 28179 :=
  edge 28179 28191 (by decide) (by decide) (by decide +kernel) hit28191
private theorem hit28178 : Hit 28178 :=
  edge 28178 28186 (by decide) (by decide) (by decide +kernel) hit28186
private theorem hit28177 : Hit 28177 :=
  edge 28177 28181 (by decide) (by decide) (by decide +kernel) hit28181
private theorem hit28176 : Hit 28176 :=
  edge 28176 28196 (by decide) (by decide) (by decide +kernel) hit28196
private theorem hit28175 : Hit 28175 :=
  edge 28175 28193 (by decide) (by decide) (by decide +kernel) hit28193
private theorem hit28174 : Hit 28174 :=
  edge 28174 28178 (by decide) (by decide) (by decide +kernel) hit28178
private theorem hit28173 : Hit 28173 :=
  edge 28173 28177 (by decide) (by decide) (by decide +kernel) hit28177
private theorem hit28172 : Hit 28172 :=
  edge 28172 28178 (by decide) (by decide) (by decide +kernel) hit28178
private theorem hit28171 : Hit 28171 :=
  edge 28171 28179 (by decide) (by decide) (by decide +kernel) hit28179
private theorem hit28170 : Hit 28170 :=
  edge 28170 28194 (by decide) (by decide) (by decide +kernel) hit28194
private theorem hit28169 : Hit 28169 :=
  edge 28169 28173 (by decide) (by decide) (by decide +kernel) hit28173
private theorem hit28168 : Hit 28168 :=
  edge 28168 28184 (by decide) (by decide) (by decide +kernel) hit28184
private theorem hit28167 : Hit 28167 :=
  edge 28167 28175 (by decide) (by decide) (by decide +kernel) hit28175
private theorem hit28166 : Hit 28166 :=
  edge 28166 28170 (by decide) (by decide) (by decide +kernel) hit28170
private theorem hit28165 : Hit 28165 :=
  edge 28165 28173 (by decide) (by decide) (by decide +kernel) hit28173
private theorem hit28164 : Hit 28164 :=
  edge 28164 28176 (by decide) (by decide) (by decide +kernel) hit28176
private theorem hit28163 : Hit 28163 :=
  edge 28163 28165 (by decide) (by decide) (by decide +kernel) hit28165
private theorem hit28162 : Hit 28162 :=
  edge 28162 28166 (by decide) (by decide) (by decide +kernel) hit28166
private theorem hit28161 : Hit 28161 :=
  edge 28161 28177 (by decide) (by decide) (by decide +kernel) hit28177
private theorem hit28160 : Hit 28160 :=
  edge 28160 28200 (by decide) (by decide) (by decide +kernel) hit28200
private theorem hit28159 : Hit 28159 :=
  edge 28159 28163 (by decide) (by decide) (by decide +kernel) hit28163
private theorem hit28158 : Hit 28158 :=
  edge 28158 28182 (by decide) (by decide) (by decide +kernel) hit28182
private theorem hit28157 : Hit 28157 :=
  edge 28157 28161 (by decide) (by decide) (by decide +kernel) hit28161
private theorem hit28156 : Hit 28156 :=
  edge 28156 28162 (by decide) (by decide) (by decide +kernel) hit28162
private theorem hit28155 : Hit 28155 :=
  edge 28155 28163 (by decide) (by decide) (by decide +kernel) hit28163
private theorem hit28154 : Hit 28154 :=
  edge 28154 28162 (by decide) (by decide) (by decide +kernel) hit28162
private theorem hit28153 : Hit 28153 :=
  edge 28153 28157 (by decide) (by decide) (by decide +kernel) hit28157
private theorem hit28152 : Hit 28152 :=
  edge 28152 28200 (by decide) (by decide) (by decide +kernel) hit28200
private theorem hit28151 : Hit 28151 :=
  edge 28151 28153 (by decide) (by decide) (by decide +kernel) hit28153
private theorem hit28150 : Hit 28150 :=
  edge 28150 28162 (by decide) (by decide) (by decide +kernel) hit28162
private theorem hit28149 : Hit 28149 :=
  edge 28149 28157 (by decide) (by decide) (by decide +kernel) hit28157
private theorem hit28148 : Hit 28148 :=
  edge 28148 28160 (by decide) (by decide) (by decide +kernel) hit28160
private theorem hit28147 : Hit 28147 :=
  edge 28147 28151 (by decide) (by decide) (by decide +kernel) hit28151
private theorem hit28146 : Hit 28146 :=
  edge 28146 28154 (by decide) (by decide) (by decide +kernel) hit28154
private theorem hit28145 : Hit 28145 :=
  edge 28145 28153 (by decide) (by decide) (by decide +kernel) hit28153
private theorem hit28144 : Hit 28144 :=
  edge 28144 28154 (by decide) (by decide) (by decide +kernel) hit28154
private theorem hit28143 : Hit 28143 :=
  edge 28143 28155 (by decide) (by decide) (by decide +kernel) hit28155
private theorem hit28142 : Hit 28142 :=
  edge 28142 28146 (by decide) (by decide) (by decide +kernel) hit28146
private theorem hit28141 : Hit 28141 :=
  edge 28141 28145 (by decide) (by decide) (by decide +kernel) hit28145
private theorem hit28140 : Hit 28140 :=
  edge 28140 28188 (by decide) (by decide) (by decide +kernel) hit28188
private theorem hit28139 : Hit 28139 :=
  edge 28139 28143 (by decide) (by decide) (by decide +kernel) hit28143
private theorem hit28138 : Hit 28138 :=
  edge 28138 28146 (by decide) (by decide) (by decide +kernel) hit28146
private theorem hit28137 : Hit 28137 :=
  edge 28137 28145 (by decide) (by decide) (by decide +kernel) hit28145
private theorem hit28136 : Hit 28136 :=
  edge 28136 28144 (by decide) (by decide) (by decide +kernel) hit28144
private theorem hit28135 : Hit 28135 :=
  edge 28135 28143 (by decide) (by decide) (by decide +kernel) hit28143
private theorem hit28134 : Hit 28134 :=
  edge 28134 28150 (by decide) (by decide) (by decide +kernel) hit28150
private theorem hit28133 : Hit 28133 :=
  edge 28133 28137 (by decide) (by decide) (by decide +kernel) hit28137
private theorem hit28132 : Hit 28132 :=
  edge 28132 28144 (by decide) (by decide) (by decide +kernel) hit28144
private theorem hit28131 : Hit 28131 :=
  edge 28131 28135 (by decide) (by decide) (by decide +kernel) hit28135
private theorem hit28130 : Hit 28130 :=
  edge 28130 28146 (by decide) (by decide) (by decide +kernel) hit28146
private theorem hit28129 : Hit 28129 :=
  edge 28129 28133 (by decide) (by decide) (by decide +kernel) hit28133
private theorem hit28128 : Hit 28128 :=
  edge 28128 28152 (by decide) (by decide) (by decide +kernel) hit28152
private theorem hit28127 : Hit 28127 :=
  edge 28127 28131 (by decide) (by decide) (by decide +kernel) hit28131
private theorem hit28126 : Hit 28126 :=
  edge 28126 28142 (by decide) (by decide) (by decide +kernel) hit28142
private theorem hit28125 : Hit 28125 :=
  edge 28125 28143 (by decide) (by decide) (by decide +kernel) hit28143
private theorem hit28124 : Hit 28124 :=
  edge 28124 28136 (by decide) (by decide) (by decide +kernel) hit28136
private theorem hit28123 : Hit 28123 :=
  edge 28123 28125 (by decide) (by decide) (by decide +kernel) hit28125
private theorem hit28122 : Hit 28122 :=
  edge 28122 28138 (by decide) (by decide) (by decide +kernel) hit28138
private theorem hit28121 : Hit 28121 :=
  edge 28121 28125 (by decide) (by decide) (by decide +kernel) hit28125
private theorem hit28120 : Hit 28120 :=
  edge 28120 28152 (by decide) (by decide) (by decide +kernel) hit28152
private theorem hit28119 : Hit 28119 :=
  edge 28119 28135 (by decide) (by decide) (by decide +kernel) hit28135
private theorem hit28118 : Hit 28118 :=
  edge 28118 28126 (by decide) (by decide) (by decide +kernel) hit28126
private theorem hit28117 : Hit 28117 :=
  edge 28117 28121 (by decide) (by decide) (by decide +kernel) hit28121
private theorem hit28116 : Hit 28116 :=
  edge 28116 28152 (by decide) (by decide) (by decide +kernel) hit28152
private theorem hit28115 : Hit 28115 :=
  edge 28115 28119 (by decide) (by decide) (by decide +kernel) hit28119
private theorem hit28114 : Hit 28114 :=
  edge 28114 28118 (by decide) (by decide) (by decide +kernel) hit28118
private theorem hit28113 : Hit 28113 :=
  edge 28113 28117 (by decide) (by decide) (by decide +kernel) hit28117
private theorem hit28112 : Hit 28112 :=
  edge 28112 28132 (by decide) (by decide) (by decide +kernel) hit28132
private theorem hit28111 : Hit 28111 :=
  edge 28111 28113 (by decide) (by decide) (by decide +kernel) hit28113
private theorem hit28110 : Hit 28110 :=
  edge 28110 28126 (by decide) (by decide) (by decide +kernel) hit28126
private theorem hit28109 : Hit 28109 :=
  edge 28109 28111 (by decide) (by decide) (by decide +kernel) hit28111
private theorem hit28108 : Hit 28108 :=
  edge 28108 28114 (by decide) (by decide) (by decide +kernel) hit28114
private theorem hit28107 : Hit 28107 :=
  edge 28107 28117 (by decide) (by decide) (by decide +kernel) hit28117
private theorem hit28106 : Hit 28106 :=
  edge 28106 28122 (by decide) (by decide) (by decide +kernel) hit28122
private theorem hit28105 : Hit 28105 :=
  edge 28105 28121 (by decide) (by decide) (by decide +kernel) hit28121
private theorem hit28104 : Hit 28104 :=
  edge 28104 28120 (by decide) (by decide) (by decide +kernel) hit28120
private theorem hit28103 : Hit 28103 :=
  edge 28103 28107 (by decide) (by decide) (by decide +kernel) hit28107
private theorem hit28102 : Hit 28102 :=
  edge 28102 28106 (by decide) (by decide) (by decide +kernel) hit28106
private theorem hit28101 : Hit 28101 :=
  edge 28101 28117 (by decide) (by decide) (by decide +kernel) hit28117
private theorem hit28100 : Hit 28100 :=
  edge 28100 28118 (by decide) (by decide) (by decide +kernel) hit28118
private theorem hit28099 : Hit 28099 :=
  edge 28099 28101 (by decide) (by decide) (by decide +kernel) hit28101
private theorem hit28098 : Hit 28098 :=
  edge 28098 28122 (by decide) (by decide) (by decide +kernel) hit28122
private theorem hit28097 : Hit 28097 :=
  edge 28097 28099 (by decide) (by decide) (by decide +kernel) hit28099
private theorem hit28096 : Hit 28096 :=
  edge 28096 28110 (by decide) (by decide) (by decide +kernel) hit28110
private theorem hit28095 : Hit 28095 :=
  edge 28095 28103 (by decide) (by decide) (by decide +kernel) hit28103
private theorem hit28094 : Hit 28094 :=
  edge 28094 28102 (by decide) (by decide) (by decide +kernel) hit28102
private theorem hit28093 : Hit 28093 :=
  edge 28093 28097 (by decide) (by decide) (by decide +kernel) hit28097
private theorem hit28092 : Hit 28092 :=
  edge 28092 28104 (by decide) (by decide) (by decide +kernel) hit28104
private theorem hit28091 : Hit 28091 :=
  edge 28091 28095 (by decide) (by decide) (by decide +kernel) hit28095
private theorem hit28090 : Hit 28090 :=
  edge 28090 28102 (by decide) (by decide) (by decide +kernel) hit28102
private theorem hit28089 : Hit 28089 :=
  edge 28089 28095 (by decide) (by decide) (by decide +kernel) hit28095
private theorem hit28088 : Hit 28088 :=
  edge 28088 28096 (by decide) (by decide) (by decide +kernel) hit28096
private theorem hit28087 : Hit 28087 :=
  edge 28087 28089 (by decide) (by decide) (by decide +kernel) hit28089
private theorem hit28086 : Hit 28086 :=
  edge 28086 28102 (by decide) (by decide) (by decide +kernel) hit28102
private theorem hit28085 : Hit 28085 :=
  edge 28085 28093 (by decide) (by decide) (by decide +kernel) hit28093
private theorem hit28084 : Hit 28084 :=
  edge 28084 28108 (by decide) (by decide) (by decide +kernel) hit28108
private theorem hit28083 : Hit 28083 :=
  edge 28083 28099 (by decide) (by decide) (by decide +kernel) hit28099
private theorem hit28082 : Hit 28082 :=
  edge 28082 28090 (by decide) (by decide) (by decide +kernel) hit28090
private theorem hit28081 : Hit 28081 :=
  edge 28081 28083 (by decide) (by decide) (by decide +kernel) hit28083
private theorem hit28080 : Hit 28080 :=
  edge 28080 28160 (by decide) (by decide) (by decide +kernel) hit28160
private theorem hit28079 : Hit 28079 :=
  edge 28079 28083 (by decide) (by decide) (by decide +kernel) hit28083
private theorem hit28078 : Hit 28078 :=
  edge 28078 28086 (by decide) (by decide) (by decide +kernel) hit28086
private theorem hit28077 : Hit 28077 :=
  edge 28077 28089 (by decide) (by decide) (by decide +kernel) hit28089
private theorem hit28076 : Hit 28076 :=
  edge 28076 28082 (by decide) (by decide) (by decide +kernel) hit28082
private theorem hit28075 : Hit 28075 :=
  edge 28075 28081 (by decide) (by decide) (by decide +kernel) hit28081
private theorem hit28074 : Hit 28074 :=
  edge 28074 28082 (by decide) (by decide) (by decide +kernel) hit28082
private theorem hit28073 : Hit 28073 :=
  edge 28073 28077 (by decide) (by decide) (by decide +kernel) hit28077
private theorem hit28072 : Hit 28072 :=
  edge 28072 28096 (by decide) (by decide) (by decide +kernel) hit28096
private theorem hit28071 : Hit 28071 :=
  edge 28071 28077 (by decide) (by decide) (by decide +kernel) hit28077
private theorem hit28070 : Hit 28070 :=
  edge 28070 28086 (by decide) (by decide) (by decide +kernel) hit28086
private theorem hit28069 : Hit 28069 :=
  edge 28069 28071 (by decide) (by decide) (by decide +kernel) hit28071
private theorem hit28068 : Hit 28068 :=
  edge 28068 28080 (by decide) (by decide) (by decide +kernel) hit28080
private theorem hit28067 : Hit 28067 :=
  edge 28067 28075 (by decide) (by decide) (by decide +kernel) hit28075
private theorem hit28066 : Hit 28066 :=
  edge 28066 28070 (by decide) (by decide) (by decide +kernel) hit28070
private theorem hit28065 : Hit 28065 :=
  edge 28065 28073 (by decide) (by decide) (by decide +kernel) hit28073
private theorem hit28064 : Hit 28064 :=
  edge 28064 28076 (by decide) (by decide) (by decide +kernel) hit28076
private theorem hit28063 : Hit 28063 :=
  edge 28063 28071 (by decide) (by decide) (by decide +kernel) hit28071
private theorem hit28062 : Hit 28062 :=
  edge 28062 28074 (by decide) (by decide) (by decide +kernel) hit28074
private theorem hit28061 : Hit 28061 :=
  edge 28061 28065 (by decide) (by decide) (by decide +kernel) hit28065
private theorem hit28060 : Hit 28060 :=
  edge 28060 28084 (by decide) (by decide) (by decide +kernel) hit28084
private theorem hit28059 : Hit 28059 :=
  edge 28059 28067 (by decide) (by decide) (by decide +kernel) hit28067
private theorem hit28058 : Hit 28058 :=
  edge 28058 28062 (by decide) (by decide) (by decide +kernel) hit28062
private theorem hit28057 : Hit 28057 :=
  edge 28057 28059 (by decide) (by decide) (by decide +kernel) hit28059
private theorem hit28056 : Hit 28056 :=
  edge 28056 28088 (by decide) (by decide) (by decide +kernel) hit28088
private theorem hit28055 : Hit 28055 :=
  edge 28055 28063 (by decide) (by decide) (by decide +kernel) hit28063
private theorem hit28054 : Hit 28054 :=
  edge 28054 28066 (by decide) (by decide) (by decide +kernel) hit28066
private theorem hit28053 : Hit 28053 :=
  edge 28053 28061 (by decide) (by decide) (by decide +kernel) hit28061
private theorem hit28052 : Hit 28052 :=
  edge 28052 28058 (by decide) (by decide) (by decide +kernel) hit28058
private theorem hit28051 : Hit 28051 :=
  edge 28051 28053 (by decide) (by decide) (by decide +kernel) hit28053
private theorem hit28050 : Hit 28050 :=
  edge 28050 28098 (by decide) (by decide) (by decide +kernel) hit28098
private theorem hit28049 : Hit 28049 :=
  edge 28049 28053 (by decide) (by decide) (by decide +kernel) hit28053
private theorem hit28048 : Hit 28048 :=
  edge 28048 28058 (by decide) (by decide) (by decide +kernel) hit28058
private theorem hit28047 : Hit 28047 :=
  edge 28047 28051 (by decide) (by decide) (by decide +kernel) hit28051
private theorem hit28046 : Hit 28046 :=
  edge 28046 28054 (by decide) (by decide) (by decide +kernel) hit28054
private theorem hit28045 : Hit 28045 :=
  edge 28045 28053 (by decide) (by decide) (by decide +kernel) hit28053
private theorem hit28044 : Hit 28044 :=
  edge 28044 28080 (by decide) (by decide) (by decide +kernel) hit28080
private theorem hit28043 : Hit 28043 :=
  edge 28043 28047 (by decide) (by decide) (by decide +kernel) hit28047
private theorem hit28042 : Hit 28042 :=
  edge 28042 28050 (by decide) (by decide) (by decide +kernel) hit28050
private theorem hit28041 : Hit 28041 :=
  edge 28041 28049 (by decide) (by decide) (by decide +kernel) hit28049
private theorem hit28040 : Hit 28040 :=
  edge 28040 28056 (by decide) (by decide) (by decide +kernel) hit28056
private theorem hit28039 : Hit 28039 :=
  edge 28039 28043 (by decide) (by decide) (by decide +kernel) hit28043
private theorem hit28038 : Hit 28038 :=
  edge 28038 28046 (by decide) (by decide) (by decide +kernel) hit28046
private theorem hit28037 : Hit 28037 :=
  edge 28037 28043 (by decide) (by decide) (by decide +kernel) hit28043
private theorem hit28036 : Hit 28036 :=
  edge 28036 28048 (by decide) (by decide) (by decide +kernel) hit28048
private theorem hit28035 : Hit 28035 :=
  edge 28035 28059 (by decide) (by decide) (by decide +kernel) hit28059
private theorem hit28034 : Hit 28034 :=
  edge 28034 28042 (by decide) (by decide) (by decide +kernel) hit28042
private theorem hit28033 : Hit 28033 :=
  edge 28033 28039 (by decide) (by decide) (by decide +kernel) hit28039
private theorem hit28032 : Hit 28032 :=
  edge 28032 28064 (by decide) (by decide) (by decide +kernel) hit28064
private theorem hit28031 : Hit 28031 :=
  edge 28031 28033 (by decide) (by decide) (by decide +kernel) hit28033
private theorem hit28030 : Hit 28030 :=
  edge 28030 28038 (by decide) (by decide) (by decide +kernel) hit28038
private theorem hit28029 : Hit 28029 :=
  edge 28029 28033 (by decide) (by decide) (by decide +kernel) hit28033
private theorem hit28028 : Hit 28028 :=
  edge 28028 28064 (by decide) (by decide) (by decide +kernel) hit28064
private theorem hit28027 : Hit 28027 :=
  edge 28027 28029 (by decide) (by decide) (by decide +kernel) hit28029
private theorem hit28026 : Hit 28026 :=
  edge 28026 28046 (by decide) (by decide) (by decide +kernel) hit28046
private theorem hit28025 : Hit 28025 :=
  edge 28025 28037 (by decide) (by decide) (by decide +kernel) hit28037
private theorem hit28024 : Hit 28024 :=
  edge 28024 28040 (by decide) (by decide) (by decide +kernel) hit28040
private theorem hit28023 : Hit 28023 :=
  edge 28023 28027 (by decide) (by decide) (by decide +kernel) hit28027
private theorem hit28022 : Hit 28022 :=
  edge 28022 28026 (by decide) (by decide) (by decide +kernel) hit28026
private theorem hit28021 : Hit 28021 :=
  edge 28021 28025 (by decide) (by decide) (by decide +kernel) hit28025
private theorem hit28020 : Hit 28020 :=
  edge 28020 28044 (by decide) (by decide) (by decide +kernel) hit28044
private theorem hit28019 : Hit 28019 :=
  edge 28019 28021 (by decide) (by decide) (by decide +kernel) hit28021
private theorem hit28018 : Hit 28018 :=
  edge 28018 28022 (by decide) (by decide) (by decide +kernel) hit28022
private theorem hit28017 : Hit 28017 :=
  edge 28017 28029 (by decide) (by decide) (by decide +kernel) hit28029
private theorem hit28016 : Hit 28016 :=
  edge 28016 28036 (by decide) (by decide) (by decide +kernel) hit28036
private theorem hit28015 : Hit 28015 :=
  edge 28015 28023 (by decide) (by decide) (by decide +kernel) hit28023
private theorem hit28014 : Hit 28014 :=
  edge 28014 28046 (by decide) (by decide) (by decide +kernel) hit28046
private theorem hit28013 : Hit 28013 :=
  edge 28013 28017 (by decide) (by decide) (by decide +kernel) hit28017
private theorem hit28012 : Hit 28012 :=
  edge 28012 28024 (by decide) (by decide) (by decide +kernel) hit28024
private theorem hit28011 : Hit 28011 :=
  edge 28011 28015 (by decide) (by decide) (by decide +kernel) hit28015
private theorem hit28010 : Hit 28010 :=
  edge 28010 28018 (by decide) (by decide) (by decide +kernel) hit28018
private theorem hit28009 : Hit 28009 :=
  edge 28009 28013 (by decide) (by decide) (by decide +kernel) hit28013
private theorem hit28008 : Hit 28008 :=
  edge 28008 28032 (by decide) (by decide) (by decide +kernel) hit28032
private theorem hit28007 : Hit 28007 :=
  edge 28007 28011 (by decide) (by decide) (by decide +kernel) hit28011
private theorem hit28006 : Hit 28006 :=
  edge 28006 28022 (by decide) (by decide) (by decide +kernel) hit28022
private theorem hit28005 : Hit 28005 :=
  edge 28005 28013 (by decide) (by decide) (by decide +kernel) hit28013
private theorem hit28004 : Hit 28004 :=
  edge 28004 28010 (by decide) (by decide) (by decide +kernel) hit28010
private theorem hit28003 : Hit 28003 :=
  edge 28003 28007 (by decide) (by decide) (by decide +kernel) hit28007
private theorem hit28002 : Hit 28002 :=
  edge 28002 28018 (by decide) (by decide) (by decide +kernel) hit28018
private theorem hit28001 : Hit 28001 :=
  edge 28001 28003 (by decide) (by decide) (by decide +kernel) hit28003

-- Combine adjacent closed intervals without a long chain of case splits.
private def Cover (l r : ℕ) : Prop := ∀ n : ℕ, l ≤ n → n ≤ r → Hit n

private theorem single {a : ℕ} (ha : Hit a) : Cover a a := by
  intro n hl hr
  exact (le_antisymm hl hr) ▸ ha

private theorem join {l b r c : ℕ} (e : c = b + 1)
    (hl : Cover l b) (hr : Cover c r) : Cover l r := by
  intro n hn hu
  by_cases hb : n ≤ b
  · exact hl n hn hb
  · exact hr n (by omega) hu

private theorem cover28001_28002 : Cover 28001 28002 :=
  join (by rfl) (single hit28001) (single hit28002)
private theorem cover28001_28003 : Cover 28001 28003 :=
  join (by rfl) cover28001_28002 (single hit28003)
private theorem cover28004_28005 : Cover 28004 28005 :=
  join (by rfl) (single hit28004) (single hit28005)
private theorem cover28004_28006 : Cover 28004 28006 :=
  join (by rfl) cover28004_28005 (single hit28006)
private theorem cover28001_28006 : Cover 28001 28006 :=
  join (by rfl) cover28001_28003 cover28004_28006
private theorem cover28007_28008 : Cover 28007 28008 :=
  join (by rfl) (single hit28007) (single hit28008)
private theorem cover28007_28009 : Cover 28007 28009 :=
  join (by rfl) cover28007_28008 (single hit28009)
private theorem cover28010_28011 : Cover 28010 28011 :=
  join (by rfl) (single hit28010) (single hit28011)
private theorem cover28007_28011 : Cover 28007 28011 :=
  join (by rfl) cover28007_28009 cover28010_28011
private theorem cover28001_28011 : Cover 28001 28011 :=
  join (by rfl) cover28001_28006 cover28007_28011
private theorem cover28012_28013 : Cover 28012 28013 :=
  join (by rfl) (single hit28012) (single hit28013)
private theorem cover28012_28014 : Cover 28012 28014 :=
  join (by rfl) cover28012_28013 (single hit28014)
private theorem cover28015_28016 : Cover 28015 28016 :=
  join (by rfl) (single hit28015) (single hit28016)
private theorem cover28015_28017 : Cover 28015 28017 :=
  join (by rfl) cover28015_28016 (single hit28017)
private theorem cover28012_28017 : Cover 28012 28017 :=
  join (by rfl) cover28012_28014 cover28015_28017
private theorem cover28018_28019 : Cover 28018 28019 :=
  join (by rfl) (single hit28018) (single hit28019)
private theorem cover28018_28020 : Cover 28018 28020 :=
  join (by rfl) cover28018_28019 (single hit28020)
private theorem cover28021_28022 : Cover 28021 28022 :=
  join (by rfl) (single hit28021) (single hit28022)
private theorem cover28018_28022 : Cover 28018 28022 :=
  join (by rfl) cover28018_28020 cover28021_28022
private theorem cover28012_28022 : Cover 28012 28022 :=
  join (by rfl) cover28012_28017 cover28018_28022
private theorem cover28001_28022 : Cover 28001 28022 :=
  join (by rfl) cover28001_28011 cover28012_28022
private theorem cover28023_28024 : Cover 28023 28024 :=
  join (by rfl) (single hit28023) (single hit28024)
private theorem cover28023_28025 : Cover 28023 28025 :=
  join (by rfl) cover28023_28024 (single hit28025)
private theorem cover28026_28027 : Cover 28026 28027 :=
  join (by rfl) (single hit28026) (single hit28027)
private theorem cover28026_28028 : Cover 28026 28028 :=
  join (by rfl) cover28026_28027 (single hit28028)
private theorem cover28023_28028 : Cover 28023 28028 :=
  join (by rfl) cover28023_28025 cover28026_28028
private theorem cover28029_28030 : Cover 28029 28030 :=
  join (by rfl) (single hit28029) (single hit28030)
private theorem cover28029_28031 : Cover 28029 28031 :=
  join (by rfl) cover28029_28030 (single hit28031)
private theorem cover28032_28033 : Cover 28032 28033 :=
  join (by rfl) (single hit28032) (single hit28033)
private theorem cover28029_28033 : Cover 28029 28033 :=
  join (by rfl) cover28029_28031 cover28032_28033
private theorem cover28023_28033 : Cover 28023 28033 :=
  join (by rfl) cover28023_28028 cover28029_28033
private theorem cover28034_28035 : Cover 28034 28035 :=
  join (by rfl) (single hit28034) (single hit28035)
private theorem cover28034_28036 : Cover 28034 28036 :=
  join (by rfl) cover28034_28035 (single hit28036)
private theorem cover28037_28038 : Cover 28037 28038 :=
  join (by rfl) (single hit28037) (single hit28038)
private theorem cover28034_28038 : Cover 28034 28038 :=
  join (by rfl) cover28034_28036 cover28037_28038
private theorem cover28039_28040 : Cover 28039 28040 :=
  join (by rfl) (single hit28039) (single hit28040)
private theorem cover28039_28041 : Cover 28039 28041 :=
  join (by rfl) cover28039_28040 (single hit28041)
private theorem cover28042_28043 : Cover 28042 28043 :=
  join (by rfl) (single hit28042) (single hit28043)
private theorem cover28039_28043 : Cover 28039 28043 :=
  join (by rfl) cover28039_28041 cover28042_28043
private theorem cover28034_28043 : Cover 28034 28043 :=
  join (by rfl) cover28034_28038 cover28039_28043
private theorem cover28023_28043 : Cover 28023 28043 :=
  join (by rfl) cover28023_28033 cover28034_28043
private theorem cover28001_28043 : Cover 28001 28043 :=
  join (by rfl) cover28001_28022 cover28023_28043
private theorem cover28044_28045 : Cover 28044 28045 :=
  join (by rfl) (single hit28044) (single hit28045)
private theorem cover28044_28046 : Cover 28044 28046 :=
  join (by rfl) cover28044_28045 (single hit28046)
private theorem cover28047_28048 : Cover 28047 28048 :=
  join (by rfl) (single hit28047) (single hit28048)
private theorem cover28047_28049 : Cover 28047 28049 :=
  join (by rfl) cover28047_28048 (single hit28049)
private theorem cover28044_28049 : Cover 28044 28049 :=
  join (by rfl) cover28044_28046 cover28047_28049
private theorem cover28050_28051 : Cover 28050 28051 :=
  join (by rfl) (single hit28050) (single hit28051)
private theorem cover28050_28052 : Cover 28050 28052 :=
  join (by rfl) cover28050_28051 (single hit28052)
private theorem cover28053_28054 : Cover 28053 28054 :=
  join (by rfl) (single hit28053) (single hit28054)
private theorem cover28050_28054 : Cover 28050 28054 :=
  join (by rfl) cover28050_28052 cover28053_28054
private theorem cover28044_28054 : Cover 28044 28054 :=
  join (by rfl) cover28044_28049 cover28050_28054
private theorem cover28055_28056 : Cover 28055 28056 :=
  join (by rfl) (single hit28055) (single hit28056)
private theorem cover28055_28057 : Cover 28055 28057 :=
  join (by rfl) cover28055_28056 (single hit28057)
private theorem cover28058_28059 : Cover 28058 28059 :=
  join (by rfl) (single hit28058) (single hit28059)
private theorem cover28055_28059 : Cover 28055 28059 :=
  join (by rfl) cover28055_28057 cover28058_28059
private theorem cover28060_28061 : Cover 28060 28061 :=
  join (by rfl) (single hit28060) (single hit28061)
private theorem cover28060_28062 : Cover 28060 28062 :=
  join (by rfl) cover28060_28061 (single hit28062)
private theorem cover28063_28064 : Cover 28063 28064 :=
  join (by rfl) (single hit28063) (single hit28064)
private theorem cover28060_28064 : Cover 28060 28064 :=
  join (by rfl) cover28060_28062 cover28063_28064
private theorem cover28055_28064 : Cover 28055 28064 :=
  join (by rfl) cover28055_28059 cover28060_28064
private theorem cover28044_28064 : Cover 28044 28064 :=
  join (by rfl) cover28044_28054 cover28055_28064
private theorem cover28065_28066 : Cover 28065 28066 :=
  join (by rfl) (single hit28065) (single hit28066)
private theorem cover28065_28067 : Cover 28065 28067 :=
  join (by rfl) cover28065_28066 (single hit28067)
private theorem cover28068_28069 : Cover 28068 28069 :=
  join (by rfl) (single hit28068) (single hit28069)
private theorem cover28068_28070 : Cover 28068 28070 :=
  join (by rfl) cover28068_28069 (single hit28070)
private theorem cover28065_28070 : Cover 28065 28070 :=
  join (by rfl) cover28065_28067 cover28068_28070
private theorem cover28071_28072 : Cover 28071 28072 :=
  join (by rfl) (single hit28071) (single hit28072)
private theorem cover28071_28073 : Cover 28071 28073 :=
  join (by rfl) cover28071_28072 (single hit28073)
private theorem cover28074_28075 : Cover 28074 28075 :=
  join (by rfl) (single hit28074) (single hit28075)
private theorem cover28071_28075 : Cover 28071 28075 :=
  join (by rfl) cover28071_28073 cover28074_28075
private theorem cover28065_28075 : Cover 28065 28075 :=
  join (by rfl) cover28065_28070 cover28071_28075
private theorem cover28076_28077 : Cover 28076 28077 :=
  join (by rfl) (single hit28076) (single hit28077)
private theorem cover28076_28078 : Cover 28076 28078 :=
  join (by rfl) cover28076_28077 (single hit28078)
private theorem cover28079_28080 : Cover 28079 28080 :=
  join (by rfl) (single hit28079) (single hit28080)
private theorem cover28076_28080 : Cover 28076 28080 :=
  join (by rfl) cover28076_28078 cover28079_28080
private theorem cover28081_28082 : Cover 28081 28082 :=
  join (by rfl) (single hit28081) (single hit28082)
private theorem cover28081_28083 : Cover 28081 28083 :=
  join (by rfl) cover28081_28082 (single hit28083)
private theorem cover28084_28085 : Cover 28084 28085 :=
  join (by rfl) (single hit28084) (single hit28085)
private theorem cover28081_28085 : Cover 28081 28085 :=
  join (by rfl) cover28081_28083 cover28084_28085
private theorem cover28076_28085 : Cover 28076 28085 :=
  join (by rfl) cover28076_28080 cover28081_28085
private theorem cover28065_28085 : Cover 28065 28085 :=
  join (by rfl) cover28065_28075 cover28076_28085
private theorem cover28044_28085 : Cover 28044 28085 :=
  join (by rfl) cover28044_28064 cover28065_28085
private theorem cover28001_28085 : Cover 28001 28085 :=
  join (by rfl) cover28001_28043 cover28044_28085
private theorem cover28086_28087 : Cover 28086 28087 :=
  join (by rfl) (single hit28086) (single hit28087)
private theorem cover28086_28088 : Cover 28086 28088 :=
  join (by rfl) cover28086_28087 (single hit28088)
private theorem cover28089_28090 : Cover 28089 28090 :=
  join (by rfl) (single hit28089) (single hit28090)
private theorem cover28089_28091 : Cover 28089 28091 :=
  join (by rfl) cover28089_28090 (single hit28091)
private theorem cover28086_28091 : Cover 28086 28091 :=
  join (by rfl) cover28086_28088 cover28089_28091
private theorem cover28092_28093 : Cover 28092 28093 :=
  join (by rfl) (single hit28092) (single hit28093)
private theorem cover28092_28094 : Cover 28092 28094 :=
  join (by rfl) cover28092_28093 (single hit28094)
private theorem cover28095_28096 : Cover 28095 28096 :=
  join (by rfl) (single hit28095) (single hit28096)
private theorem cover28092_28096 : Cover 28092 28096 :=
  join (by rfl) cover28092_28094 cover28095_28096
private theorem cover28086_28096 : Cover 28086 28096 :=
  join (by rfl) cover28086_28091 cover28092_28096
private theorem cover28097_28098 : Cover 28097 28098 :=
  join (by rfl) (single hit28097) (single hit28098)
private theorem cover28097_28099 : Cover 28097 28099 :=
  join (by rfl) cover28097_28098 (single hit28099)
private theorem cover28100_28101 : Cover 28100 28101 :=
  join (by rfl) (single hit28100) (single hit28101)
private theorem cover28100_28102 : Cover 28100 28102 :=
  join (by rfl) cover28100_28101 (single hit28102)
private theorem cover28097_28102 : Cover 28097 28102 :=
  join (by rfl) cover28097_28099 cover28100_28102
private theorem cover28103_28104 : Cover 28103 28104 :=
  join (by rfl) (single hit28103) (single hit28104)
private theorem cover28103_28105 : Cover 28103 28105 :=
  join (by rfl) cover28103_28104 (single hit28105)
private theorem cover28106_28107 : Cover 28106 28107 :=
  join (by rfl) (single hit28106) (single hit28107)
private theorem cover28103_28107 : Cover 28103 28107 :=
  join (by rfl) cover28103_28105 cover28106_28107
private theorem cover28097_28107 : Cover 28097 28107 :=
  join (by rfl) cover28097_28102 cover28103_28107
private theorem cover28086_28107 : Cover 28086 28107 :=
  join (by rfl) cover28086_28096 cover28097_28107
private theorem cover28108_28109 : Cover 28108 28109 :=
  join (by rfl) (single hit28108) (single hit28109)
private theorem cover28108_28110 : Cover 28108 28110 :=
  join (by rfl) cover28108_28109 (single hit28110)
private theorem cover28111_28112 : Cover 28111 28112 :=
  join (by rfl) (single hit28111) (single hit28112)
private theorem cover28111_28113 : Cover 28111 28113 :=
  join (by rfl) cover28111_28112 (single hit28113)
private theorem cover28108_28113 : Cover 28108 28113 :=
  join (by rfl) cover28108_28110 cover28111_28113
private theorem cover28114_28115 : Cover 28114 28115 :=
  join (by rfl) (single hit28114) (single hit28115)
private theorem cover28114_28116 : Cover 28114 28116 :=
  join (by rfl) cover28114_28115 (single hit28116)
private theorem cover28117_28118 : Cover 28117 28118 :=
  join (by rfl) (single hit28117) (single hit28118)
private theorem cover28114_28118 : Cover 28114 28118 :=
  join (by rfl) cover28114_28116 cover28117_28118
private theorem cover28108_28118 : Cover 28108 28118 :=
  join (by rfl) cover28108_28113 cover28114_28118
private theorem cover28119_28120 : Cover 28119 28120 :=
  join (by rfl) (single hit28119) (single hit28120)
private theorem cover28119_28121 : Cover 28119 28121 :=
  join (by rfl) cover28119_28120 (single hit28121)
private theorem cover28122_28123 : Cover 28122 28123 :=
  join (by rfl) (single hit28122) (single hit28123)
private theorem cover28119_28123 : Cover 28119 28123 :=
  join (by rfl) cover28119_28121 cover28122_28123
private theorem cover28124_28125 : Cover 28124 28125 :=
  join (by rfl) (single hit28124) (single hit28125)
private theorem cover28124_28126 : Cover 28124 28126 :=
  join (by rfl) cover28124_28125 (single hit28126)
private theorem cover28127_28128 : Cover 28127 28128 :=
  join (by rfl) (single hit28127) (single hit28128)
private theorem cover28124_28128 : Cover 28124 28128 :=
  join (by rfl) cover28124_28126 cover28127_28128
private theorem cover28119_28128 : Cover 28119 28128 :=
  join (by rfl) cover28119_28123 cover28124_28128
private theorem cover28108_28128 : Cover 28108 28128 :=
  join (by rfl) cover28108_28118 cover28119_28128
private theorem cover28086_28128 : Cover 28086 28128 :=
  join (by rfl) cover28086_28107 cover28108_28128
private theorem cover28129_28130 : Cover 28129 28130 :=
  join (by rfl) (single hit28129) (single hit28130)
private theorem cover28129_28131 : Cover 28129 28131 :=
  join (by rfl) cover28129_28130 (single hit28131)
private theorem cover28132_28133 : Cover 28132 28133 :=
  join (by rfl) (single hit28132) (single hit28133)
private theorem cover28132_28134 : Cover 28132 28134 :=
  join (by rfl) cover28132_28133 (single hit28134)
private theorem cover28129_28134 : Cover 28129 28134 :=
  join (by rfl) cover28129_28131 cover28132_28134
private theorem cover28135_28136 : Cover 28135 28136 :=
  join (by rfl) (single hit28135) (single hit28136)
private theorem cover28135_28137 : Cover 28135 28137 :=
  join (by rfl) cover28135_28136 (single hit28137)
private theorem cover28138_28139 : Cover 28138 28139 :=
  join (by rfl) (single hit28138) (single hit28139)
private theorem cover28135_28139 : Cover 28135 28139 :=
  join (by rfl) cover28135_28137 cover28138_28139
private theorem cover28129_28139 : Cover 28129 28139 :=
  join (by rfl) cover28129_28134 cover28135_28139
private theorem cover28140_28141 : Cover 28140 28141 :=
  join (by rfl) (single hit28140) (single hit28141)
private theorem cover28140_28142 : Cover 28140 28142 :=
  join (by rfl) cover28140_28141 (single hit28142)
private theorem cover28143_28144 : Cover 28143 28144 :=
  join (by rfl) (single hit28143) (single hit28144)
private theorem cover28140_28144 : Cover 28140 28144 :=
  join (by rfl) cover28140_28142 cover28143_28144
private theorem cover28145_28146 : Cover 28145 28146 :=
  join (by rfl) (single hit28145) (single hit28146)
private theorem cover28145_28147 : Cover 28145 28147 :=
  join (by rfl) cover28145_28146 (single hit28147)
private theorem cover28148_28149 : Cover 28148 28149 :=
  join (by rfl) (single hit28148) (single hit28149)
private theorem cover28145_28149 : Cover 28145 28149 :=
  join (by rfl) cover28145_28147 cover28148_28149
private theorem cover28140_28149 : Cover 28140 28149 :=
  join (by rfl) cover28140_28144 cover28145_28149
private theorem cover28129_28149 : Cover 28129 28149 :=
  join (by rfl) cover28129_28139 cover28140_28149
private theorem cover28150_28151 : Cover 28150 28151 :=
  join (by rfl) (single hit28150) (single hit28151)
private theorem cover28150_28152 : Cover 28150 28152 :=
  join (by rfl) cover28150_28151 (single hit28152)
private theorem cover28153_28154 : Cover 28153 28154 :=
  join (by rfl) (single hit28153) (single hit28154)
private theorem cover28153_28155 : Cover 28153 28155 :=
  join (by rfl) cover28153_28154 (single hit28155)
private theorem cover28150_28155 : Cover 28150 28155 :=
  join (by rfl) cover28150_28152 cover28153_28155
private theorem cover28156_28157 : Cover 28156 28157 :=
  join (by rfl) (single hit28156) (single hit28157)
private theorem cover28156_28158 : Cover 28156 28158 :=
  join (by rfl) cover28156_28157 (single hit28158)
private theorem cover28159_28160 : Cover 28159 28160 :=
  join (by rfl) (single hit28159) (single hit28160)
private theorem cover28156_28160 : Cover 28156 28160 :=
  join (by rfl) cover28156_28158 cover28159_28160
private theorem cover28150_28160 : Cover 28150 28160 :=
  join (by rfl) cover28150_28155 cover28156_28160
private theorem cover28161_28162 : Cover 28161 28162 :=
  join (by rfl) (single hit28161) (single hit28162)
private theorem cover28161_28163 : Cover 28161 28163 :=
  join (by rfl) cover28161_28162 (single hit28163)
private theorem cover28164_28165 : Cover 28164 28165 :=
  join (by rfl) (single hit28164) (single hit28165)
private theorem cover28161_28165 : Cover 28161 28165 :=
  join (by rfl) cover28161_28163 cover28164_28165
private theorem cover28166_28167 : Cover 28166 28167 :=
  join (by rfl) (single hit28166) (single hit28167)
private theorem cover28166_28168 : Cover 28166 28168 :=
  join (by rfl) cover28166_28167 (single hit28168)
private theorem cover28169_28170 : Cover 28169 28170 :=
  join (by rfl) (single hit28169) (single hit28170)
private theorem cover28166_28170 : Cover 28166 28170 :=
  join (by rfl) cover28166_28168 cover28169_28170
private theorem cover28161_28170 : Cover 28161 28170 :=
  join (by rfl) cover28161_28165 cover28166_28170
private theorem cover28150_28170 : Cover 28150 28170 :=
  join (by rfl) cover28150_28160 cover28161_28170
private theorem cover28129_28170 : Cover 28129 28170 :=
  join (by rfl) cover28129_28149 cover28150_28170
private theorem cover28086_28170 : Cover 28086 28170 :=
  join (by rfl) cover28086_28128 cover28129_28170
private theorem cover28001_28170 : Cover 28001 28170 :=
  join (by rfl) cover28001_28085 cover28086_28170
private theorem cover28171_28172 : Cover 28171 28172 :=
  join (by rfl) (single hit28171) (single hit28172)
private theorem cover28171_28173 : Cover 28171 28173 :=
  join (by rfl) cover28171_28172 (single hit28173)
private theorem cover28174_28175 : Cover 28174 28175 :=
  join (by rfl) (single hit28174) (single hit28175)
private theorem cover28174_28176 : Cover 28174 28176 :=
  join (by rfl) cover28174_28175 (single hit28176)
private theorem cover28171_28176 : Cover 28171 28176 :=
  join (by rfl) cover28171_28173 cover28174_28176
private theorem cover28177_28178 : Cover 28177 28178 :=
  join (by rfl) (single hit28177) (single hit28178)
private theorem cover28177_28179 : Cover 28177 28179 :=
  join (by rfl) cover28177_28178 (single hit28179)
private theorem cover28180_28181 : Cover 28180 28181 :=
  join (by rfl) (single hit28180) (single hit28181)
private theorem cover28177_28181 : Cover 28177 28181 :=
  join (by rfl) cover28177_28179 cover28180_28181
private theorem cover28171_28181 : Cover 28171 28181 :=
  join (by rfl) cover28171_28176 cover28177_28181
private theorem cover28182_28183 : Cover 28182 28183 :=
  join (by rfl) (single hit28182) (single hit28183)
private theorem cover28182_28184 : Cover 28182 28184 :=
  join (by rfl) cover28182_28183 (single hit28184)
private theorem cover28185_28186 : Cover 28185 28186 :=
  join (by rfl) (single hit28185) (single hit28186)
private theorem cover28185_28187 : Cover 28185 28187 :=
  join (by rfl) cover28185_28186 (single hit28187)
private theorem cover28182_28187 : Cover 28182 28187 :=
  join (by rfl) cover28182_28184 cover28185_28187
private theorem cover28188_28189 : Cover 28188 28189 :=
  join (by rfl) (single hit28188) (single hit28189)
private theorem cover28188_28190 : Cover 28188 28190 :=
  join (by rfl) cover28188_28189 (single hit28190)
private theorem cover28191_28192 : Cover 28191 28192 :=
  join (by rfl) (single hit28191) (single hit28192)
private theorem cover28188_28192 : Cover 28188 28192 :=
  join (by rfl) cover28188_28190 cover28191_28192
private theorem cover28182_28192 : Cover 28182 28192 :=
  join (by rfl) cover28182_28187 cover28188_28192
private theorem cover28171_28192 : Cover 28171 28192 :=
  join (by rfl) cover28171_28181 cover28182_28192
private theorem cover28193_28194 : Cover 28193 28194 :=
  join (by rfl) (single hit28193) (single hit28194)
private theorem cover28193_28195 : Cover 28193 28195 :=
  join (by rfl) cover28193_28194 (single hit28195)
private theorem cover28196_28197 : Cover 28196 28197 :=
  join (by rfl) (single hit28196) (single hit28197)
private theorem cover28196_28198 : Cover 28196 28198 :=
  join (by rfl) cover28196_28197 (single hit28198)
private theorem cover28193_28198 : Cover 28193 28198 :=
  join (by rfl) cover28193_28195 cover28196_28198
private theorem cover28199_28200 : Cover 28199 28200 :=
  join (by rfl) (single hit28199) (single hit28200)
private theorem cover28199_28201 : Cover 28199 28201 :=
  join (by rfl) cover28199_28200 (single hit28201)
private theorem cover28202_28203 : Cover 28202 28203 :=
  join (by rfl) (single hit28202) (single hit28203)
private theorem cover28199_28203 : Cover 28199 28203 :=
  join (by rfl) cover28199_28201 cover28202_28203
private theorem cover28193_28203 : Cover 28193 28203 :=
  join (by rfl) cover28193_28198 cover28199_28203
private theorem cover28204_28205 : Cover 28204 28205 :=
  join (by rfl) (single hit28204) (single hit28205)
private theorem cover28204_28206 : Cover 28204 28206 :=
  join (by rfl) cover28204_28205 (single hit28206)
private theorem cover28207_28208 : Cover 28207 28208 :=
  join (by rfl) (single hit28207) (single hit28208)
private theorem cover28204_28208 : Cover 28204 28208 :=
  join (by rfl) cover28204_28206 cover28207_28208
private theorem cover28209_28210 : Cover 28209 28210 :=
  join (by rfl) (single hit28209) (single hit28210)
private theorem cover28209_28211 : Cover 28209 28211 :=
  join (by rfl) cover28209_28210 (single hit28211)
private theorem cover28212_28213 : Cover 28212 28213 :=
  join (by rfl) (single hit28212) (single hit28213)
private theorem cover28209_28213 : Cover 28209 28213 :=
  join (by rfl) cover28209_28211 cover28212_28213
private theorem cover28204_28213 : Cover 28204 28213 :=
  join (by rfl) cover28204_28208 cover28209_28213
private theorem cover28193_28213 : Cover 28193 28213 :=
  join (by rfl) cover28193_28203 cover28204_28213
private theorem cover28171_28213 : Cover 28171 28213 :=
  join (by rfl) cover28171_28192 cover28193_28213
private theorem cover28214_28215 : Cover 28214 28215 :=
  join (by rfl) (single hit28214) (single hit28215)
private theorem cover28214_28216 : Cover 28214 28216 :=
  join (by rfl) cover28214_28215 (single hit28216)
private theorem cover28217_28218 : Cover 28217 28218 :=
  join (by rfl) (single hit28217) (single hit28218)
private theorem cover28217_28219 : Cover 28217 28219 :=
  join (by rfl) cover28217_28218 (single hit28219)
private theorem cover28214_28219 : Cover 28214 28219 :=
  join (by rfl) cover28214_28216 cover28217_28219
private theorem cover28220_28221 : Cover 28220 28221 :=
  join (by rfl) (single hit28220) (single hit28221)
private theorem cover28220_28222 : Cover 28220 28222 :=
  join (by rfl) cover28220_28221 (single hit28222)
private theorem cover28223_28224 : Cover 28223 28224 :=
  join (by rfl) (single hit28223) (single hit28224)
private theorem cover28220_28224 : Cover 28220 28224 :=
  join (by rfl) cover28220_28222 cover28223_28224
private theorem cover28214_28224 : Cover 28214 28224 :=
  join (by rfl) cover28214_28219 cover28220_28224
private theorem cover28225_28226 : Cover 28225 28226 :=
  join (by rfl) (single hit28225) (single hit28226)
private theorem cover28225_28227 : Cover 28225 28227 :=
  join (by rfl) cover28225_28226 (single hit28227)
private theorem cover28228_28229 : Cover 28228 28229 :=
  join (by rfl) (single hit28228) (single hit28229)
private theorem cover28225_28229 : Cover 28225 28229 :=
  join (by rfl) cover28225_28227 cover28228_28229
private theorem cover28230_28231 : Cover 28230 28231 :=
  join (by rfl) (single hit28230) (single hit28231)
private theorem cover28230_28232 : Cover 28230 28232 :=
  join (by rfl) cover28230_28231 (single hit28232)
private theorem cover28233_28234 : Cover 28233 28234 :=
  join (by rfl) (single hit28233) (single hit28234)
private theorem cover28230_28234 : Cover 28230 28234 :=
  join (by rfl) cover28230_28232 cover28233_28234
private theorem cover28225_28234 : Cover 28225 28234 :=
  join (by rfl) cover28225_28229 cover28230_28234
private theorem cover28214_28234 : Cover 28214 28234 :=
  join (by rfl) cover28214_28224 cover28225_28234
private theorem cover28235_28236 : Cover 28235 28236 :=
  join (by rfl) (single hit28235) (single hit28236)
private theorem cover28235_28237 : Cover 28235 28237 :=
  join (by rfl) cover28235_28236 (single hit28237)
private theorem cover28238_28239 : Cover 28238 28239 :=
  join (by rfl) (single hit28238) (single hit28239)
private theorem cover28238_28240 : Cover 28238 28240 :=
  join (by rfl) cover28238_28239 (single hit28240)
private theorem cover28235_28240 : Cover 28235 28240 :=
  join (by rfl) cover28235_28237 cover28238_28240
private theorem cover28241_28242 : Cover 28241 28242 :=
  join (by rfl) (single hit28241) (single hit28242)
private theorem cover28241_28243 : Cover 28241 28243 :=
  join (by rfl) cover28241_28242 (single hit28243)
private theorem cover28244_28245 : Cover 28244 28245 :=
  join (by rfl) (single hit28244) (single hit28245)
private theorem cover28241_28245 : Cover 28241 28245 :=
  join (by rfl) cover28241_28243 cover28244_28245
private theorem cover28235_28245 : Cover 28235 28245 :=
  join (by rfl) cover28235_28240 cover28241_28245
private theorem cover28246_28247 : Cover 28246 28247 :=
  join (by rfl) (single hit28246) (single hit28247)
private theorem cover28246_28248 : Cover 28246 28248 :=
  join (by rfl) cover28246_28247 (single hit28248)
private theorem cover28249_28250 : Cover 28249 28250 :=
  join (by rfl) (single hit28249) (single hit28250)
private theorem cover28246_28250 : Cover 28246 28250 :=
  join (by rfl) cover28246_28248 cover28249_28250
private theorem cover28251_28252 : Cover 28251 28252 :=
  join (by rfl) (single hit28251) (single hit28252)
private theorem cover28251_28253 : Cover 28251 28253 :=
  join (by rfl) cover28251_28252 (single hit28253)
private theorem cover28254_28255 : Cover 28254 28255 :=
  join (by rfl) (single hit28254) (single hit28255)
private theorem cover28251_28255 : Cover 28251 28255 :=
  join (by rfl) cover28251_28253 cover28254_28255
private theorem cover28246_28255 : Cover 28246 28255 :=
  join (by rfl) cover28246_28250 cover28251_28255
private theorem cover28235_28255 : Cover 28235 28255 :=
  join (by rfl) cover28235_28245 cover28246_28255
private theorem cover28214_28255 : Cover 28214 28255 :=
  join (by rfl) cover28214_28234 cover28235_28255
private theorem cover28171_28255 : Cover 28171 28255 :=
  join (by rfl) cover28171_28213 cover28214_28255
private theorem cover28256_28257 : Cover 28256 28257 :=
  join (by rfl) (single hit28256) (single hit28257)
private theorem cover28256_28258 : Cover 28256 28258 :=
  join (by rfl) cover28256_28257 (single hit28258)
private theorem cover28259_28260 : Cover 28259 28260 :=
  join (by rfl) (single hit28259) (single hit28260)
private theorem cover28259_28261 : Cover 28259 28261 :=
  join (by rfl) cover28259_28260 (single hit28261)
private theorem cover28256_28261 : Cover 28256 28261 :=
  join (by rfl) cover28256_28258 cover28259_28261
private theorem cover28262_28263 : Cover 28262 28263 :=
  join (by rfl) (single hit28262) (single hit28263)
private theorem cover28262_28264 : Cover 28262 28264 :=
  join (by rfl) cover28262_28263 (single hit28264)
private theorem cover28265_28266 : Cover 28265 28266 :=
  join (by rfl) (single hit28265) (single hit28266)
private theorem cover28262_28266 : Cover 28262 28266 :=
  join (by rfl) cover28262_28264 cover28265_28266
private theorem cover28256_28266 : Cover 28256 28266 :=
  join (by rfl) cover28256_28261 cover28262_28266
private theorem cover28267_28268 : Cover 28267 28268 :=
  join (by rfl) (single hit28267) (single hit28268)
private theorem cover28267_28269 : Cover 28267 28269 :=
  join (by rfl) cover28267_28268 (single hit28269)
private theorem cover28270_28271 : Cover 28270 28271 :=
  join (by rfl) (single hit28270) (single hit28271)
private theorem cover28270_28272 : Cover 28270 28272 :=
  join (by rfl) cover28270_28271 (single hit28272)
private theorem cover28267_28272 : Cover 28267 28272 :=
  join (by rfl) cover28267_28269 cover28270_28272
private theorem cover28273_28274 : Cover 28273 28274 :=
  join (by rfl) (single hit28273) (single hit28274)
private theorem cover28273_28275 : Cover 28273 28275 :=
  join (by rfl) cover28273_28274 (single hit28275)
private theorem cover28276_28277 : Cover 28276 28277 :=
  join (by rfl) (single hit28276) (single hit28277)
private theorem cover28273_28277 : Cover 28273 28277 :=
  join (by rfl) cover28273_28275 cover28276_28277
private theorem cover28267_28277 : Cover 28267 28277 :=
  join (by rfl) cover28267_28272 cover28273_28277
private theorem cover28256_28277 : Cover 28256 28277 :=
  join (by rfl) cover28256_28266 cover28267_28277
private theorem cover28278_28279 : Cover 28278 28279 :=
  join (by rfl) (single hit28278) (single hit28279)
private theorem cover28278_28280 : Cover 28278 28280 :=
  join (by rfl) cover28278_28279 (single hit28280)
private theorem cover28281_28282 : Cover 28281 28282 :=
  join (by rfl) (single hit28281) (single hit28282)
private theorem cover28281_28283 : Cover 28281 28283 :=
  join (by rfl) cover28281_28282 (single hit28283)
private theorem cover28278_28283 : Cover 28278 28283 :=
  join (by rfl) cover28278_28280 cover28281_28283
private theorem cover28284_28285 : Cover 28284 28285 :=
  join (by rfl) (single hit28284) (single hit28285)
private theorem cover28284_28286 : Cover 28284 28286 :=
  join (by rfl) cover28284_28285 (single hit28286)
private theorem cover28287_28288 : Cover 28287 28288 :=
  join (by rfl) (single hit28287) (single hit28288)
private theorem cover28284_28288 : Cover 28284 28288 :=
  join (by rfl) cover28284_28286 cover28287_28288
private theorem cover28278_28288 : Cover 28278 28288 :=
  join (by rfl) cover28278_28283 cover28284_28288
private theorem cover28289_28290 : Cover 28289 28290 :=
  join (by rfl) (single hit28289) (single hit28290)
private theorem cover28289_28291 : Cover 28289 28291 :=
  join (by rfl) cover28289_28290 (single hit28291)
private theorem cover28292_28293 : Cover 28292 28293 :=
  join (by rfl) (single hit28292) (single hit28293)
private theorem cover28289_28293 : Cover 28289 28293 :=
  join (by rfl) cover28289_28291 cover28292_28293
private theorem cover28294_28295 : Cover 28294 28295 :=
  join (by rfl) (single hit28294) (single hit28295)
private theorem cover28294_28296 : Cover 28294 28296 :=
  join (by rfl) cover28294_28295 (single hit28296)
private theorem cover28297_28298 : Cover 28297 28298 :=
  join (by rfl) (single hit28297) (single hit28298)
private theorem cover28294_28298 : Cover 28294 28298 :=
  join (by rfl) cover28294_28296 cover28297_28298
private theorem cover28289_28298 : Cover 28289 28298 :=
  join (by rfl) cover28289_28293 cover28294_28298
private theorem cover28278_28298 : Cover 28278 28298 :=
  join (by rfl) cover28278_28288 cover28289_28298
private theorem cover28256_28298 : Cover 28256 28298 :=
  join (by rfl) cover28256_28277 cover28278_28298
private theorem cover28299_28300 : Cover 28299 28300 :=
  join (by rfl) (single hit28299) (single hit28300)
private theorem cover28299_28301 : Cover 28299 28301 :=
  join (by rfl) cover28299_28300 (single hit28301)
private theorem cover28302_28303 : Cover 28302 28303 :=
  join (by rfl) (single hit28302) (single hit28303)
private theorem cover28302_28304 : Cover 28302 28304 :=
  join (by rfl) cover28302_28303 (single hit28304)
private theorem cover28299_28304 : Cover 28299 28304 :=
  join (by rfl) cover28299_28301 cover28302_28304
private theorem cover28305_28306 : Cover 28305 28306 :=
  join (by rfl) (single hit28305) (single hit28306)
private theorem cover28305_28307 : Cover 28305 28307 :=
  join (by rfl) cover28305_28306 (single hit28307)
private theorem cover28308_28309 : Cover 28308 28309 :=
  join (by rfl) (single hit28308) (single hit28309)
private theorem cover28305_28309 : Cover 28305 28309 :=
  join (by rfl) cover28305_28307 cover28308_28309
private theorem cover28299_28309 : Cover 28299 28309 :=
  join (by rfl) cover28299_28304 cover28305_28309
private theorem cover28310_28311 : Cover 28310 28311 :=
  join (by rfl) (single hit28310) (single hit28311)
private theorem cover28310_28312 : Cover 28310 28312 :=
  join (by rfl) cover28310_28311 (single hit28312)
private theorem cover28313_28314 : Cover 28313 28314 :=
  join (by rfl) (single hit28313) (single hit28314)
private theorem cover28310_28314 : Cover 28310 28314 :=
  join (by rfl) cover28310_28312 cover28313_28314
private theorem cover28315_28316 : Cover 28315 28316 :=
  join (by rfl) (single hit28315) (single hit28316)
private theorem cover28315_28317 : Cover 28315 28317 :=
  join (by rfl) cover28315_28316 (single hit28317)
private theorem cover28318_28319 : Cover 28318 28319 :=
  join (by rfl) (single hit28318) (single hit28319)
private theorem cover28315_28319 : Cover 28315 28319 :=
  join (by rfl) cover28315_28317 cover28318_28319
private theorem cover28310_28319 : Cover 28310 28319 :=
  join (by rfl) cover28310_28314 cover28315_28319
private theorem cover28299_28319 : Cover 28299 28319 :=
  join (by rfl) cover28299_28309 cover28310_28319
private theorem cover28320_28321 : Cover 28320 28321 :=
  join (by rfl) (single hit28320) (single hit28321)
private theorem cover28320_28322 : Cover 28320 28322 :=
  join (by rfl) cover28320_28321 (single hit28322)
private theorem cover28323_28324 : Cover 28323 28324 :=
  join (by rfl) (single hit28323) (single hit28324)
private theorem cover28323_28325 : Cover 28323 28325 :=
  join (by rfl) cover28323_28324 (single hit28325)
private theorem cover28320_28325 : Cover 28320 28325 :=
  join (by rfl) cover28320_28322 cover28323_28325
private theorem cover28326_28327 : Cover 28326 28327 :=
  join (by rfl) (single hit28326) (single hit28327)
private theorem cover28326_28328 : Cover 28326 28328 :=
  join (by rfl) cover28326_28327 (single hit28328)
private theorem cover28329_28330 : Cover 28329 28330 :=
  join (by rfl) (single hit28329) (single hit28330)
private theorem cover28326_28330 : Cover 28326 28330 :=
  join (by rfl) cover28326_28328 cover28329_28330
private theorem cover28320_28330 : Cover 28320 28330 :=
  join (by rfl) cover28320_28325 cover28326_28330
private theorem cover28331_28332 : Cover 28331 28332 :=
  join (by rfl) (single hit28331) (single hit28332)
private theorem cover28331_28333 : Cover 28331 28333 :=
  join (by rfl) cover28331_28332 (single hit28333)
private theorem cover28334_28335 : Cover 28334 28335 :=
  join (by rfl) (single hit28334) (single hit28335)
private theorem cover28331_28335 : Cover 28331 28335 :=
  join (by rfl) cover28331_28333 cover28334_28335
private theorem cover28336_28337 : Cover 28336 28337 :=
  join (by rfl) (single hit28336) (single hit28337)
private theorem cover28336_28338 : Cover 28336 28338 :=
  join (by rfl) cover28336_28337 (single hit28338)
private theorem cover28339_28340 : Cover 28339 28340 :=
  join (by rfl) (single hit28339) (single hit28340)
private theorem cover28336_28340 : Cover 28336 28340 :=
  join (by rfl) cover28336_28338 cover28339_28340
private theorem cover28331_28340 : Cover 28331 28340 :=
  join (by rfl) cover28331_28335 cover28336_28340
private theorem cover28320_28340 : Cover 28320 28340 :=
  join (by rfl) cover28320_28330 cover28331_28340
private theorem cover28299_28340 : Cover 28299 28340 :=
  join (by rfl) cover28299_28319 cover28320_28340
private theorem cover28256_28340 : Cover 28256 28340 :=
  join (by rfl) cover28256_28298 cover28299_28340
private theorem cover28171_28340 : Cover 28171 28340 :=
  join (by rfl) cover28171_28255 cover28256_28340
private theorem cover28001_28340 : Cover 28001 28340 :=
  join (by rfl) cover28001_28170 cover28171_28340

-- The remaining distance to 28001 falls by at least one at each step.
-- A step from below 28001 cannot overshoot the certified interval.
private theorem descend (d n : ℕ) (hn : 0 < n) (hu : n ≤ 28340)
    (hd : 28001 ≤ n + d) : Hit n := by
  induction d generalizing n with
  | zero => exact cover28001_28340 n hd hu
  | succ d ih =>
    by_cases hlow : 28001 ≤ n
    · exact cover28001_28340 n hlow hu
    · obtain ⟨hinc, hbound⟩ := step_bounds hn (by omega)
      exact back (y := h n) rfl (ih (h n) (by omega) (by omega) (by omega))

private theorem reaches {n : ℕ} (hn : 0 < n) (hu : n ≤ 28000) : Hit n :=
  descend 28001 n hn (by omega) (by omega)

end Erdos414Certificate

open Erdos414Certificate

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  obtain ⟨i, hi⟩ := reaches (by omega : 0 < n) hhi
  obtain ⟨j, hj⟩ := reaches (by decide : 0 < 14000) (by decide)
  exact ⟨14000, by decide, hlo, i, j, hi.trans hj.symm⟩
