import OMAReductions.R_oeis_a291150_R1_H1_R1_H2_R1
import Mathlib
open OMA.S_oeis_a291150

-- Source: https://oeis.org/A291150
-- Parent: https://github.com/lefttosolve2/open-math-agents/blob/f22d1fc414fd15df9fdd89a4ea92c83cfc5c90f4/reductions/oeis-a291150.R1.H1.R1.H2.R1.lean
-- Parent credit: @walterreade, https://lefttosolve.com/r/159895
-- Credit: @JeremyDevs (statement), @eltociear (R1), @charlesbreeze with GPT-6.
private theorem bounded291 (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic (2*n+1)).prod
    ((Set.finite_Iic (2*n+1)).prod ((Set.finite_Iic (2*n+1)).prod
      (Set.finite_Iic (2*n+1))))).subset
  rintro ⟨x,y,z,w⟩ h
  change x^2+y^2+z^2+4*w^2=2*n+1 ∧ x≤y ∧ y≤z ∧ _ at h
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  have hw := Nat.le_self_pow (by decide : 2 ≠ 0) w
  change x≤2*n+1 ∧ y≤2*n+1 ∧ z≤2*n+1 ∧ w≤2*n+1
  omega

private theorem mk291 (n x y z w : ℕ) (hp : P n x y z w) :
    0 < OMA.S_oeis_a291150.a n := by
  unfold OMA.S_oeis_a291150.a
  exact (Set.ncard_pos (bounded291 n)).2 ⟨(x,y,z,w), hp⟩

private theorem pr0 : (2^0+2^0+2^1+1 : ℕ).Prime := by norm_num
private theorem pr1 : (2^0+2^0+2^7+1 : ℕ).Prime := by norm_num
private theorem pr2 : (2^1+2^1+2^1+1 : ℕ).Prime := by norm_num
private theorem pr3 : (2^1+2^2+2^4+1 : ℕ).Prime := by norm_num
private theorem pr4 : (2^1+2^3+2^3+1 : ℕ).Prime := by norm_num
private theorem pr5 : (2^1+2^9+2^19+1 : ℕ).Prime := by norm_num
private theorem pr6 : (2^1+2^11+2^21+1 : ℕ).Prime := by norm_num
private theorem pr7 : (2^1+2^17+2^17+1 : ℕ).Prime := by norm_num
private theorem pr8 : (2^2+2^2+2^7+1 : ℕ).Prime := by norm_num
private theorem pr9 : (2^2+2^2+2^9+1 : ℕ).Prime := by norm_num
private theorem pr10 : (2^2+2^2+2^23+1 : ℕ).Prime := by norm_num
private theorem pr11 : (2^2+2^4+2^15+1 : ℕ).Prime := by norm_num
private theorem pr12 : (2^2+2^5+2^6+1 : ℕ).Prime := by norm_num
private theorem pr13 : (2^2+2^8+2^15+1 : ℕ).Prime := by norm_num
private theorem pr14 : (2^2+2^13+2^22+1 : ℕ).Prime := by norm_num
private theorem pr15 : (2^3+2^6+2^6+1 : ℕ).Prime := by norm_num
private theorem pr16 : (2^3+2^8+2^8+1 : ℕ).Prime := by norm_num
private theorem pr17 : (2^3+2^13+2^23+1 : ℕ).Prime := by norm_num
private theorem pr18 : (2^3+2^15+2^25+1 : ℕ).Prime := by norm_num
private theorem pr19 : (2^3+2^17+2^17+1 : ℕ).Prime := by norm_num
private theorem pr20 : (2^3+2^22+2^22+1 : ℕ).Prime := by norm_num
private theorem pr21 : (2^4+2^4+2^15+1 : ℕ).Prime := by norm_num
private theorem pr22 : (2^4+2^7+2^12+1 : ℕ).Prime := by norm_num
private theorem pr23 : (2^5+2^11+2^11+1 : ℕ).Prime := by norm_num
private theorem pr24 : (2^5+2^13+2^13+1 : ℕ).Prime := by norm_num
private theorem pr25 : (2^5+2^13+2^21+1 : ℕ).Prime := by norm_num
private theorem pr26 : (2^5+2^14+2^14+1 : ℕ).Prime := by norm_num
private theorem pr27 : (2^6+2^7+2^18+1 : ℕ).Prime := by norm_num
private theorem pr28 : (2^6+2^13+2^24+1 : ℕ).Prime := by norm_num
private theorem pr29 : (2^6+2^14+2^25+1 : ℕ).Prime := by norm_num
private theorem pr30 : (2^7+2^9+2^25+1 : ℕ).Prime := by norm_num
private theorem pr31 : (2^7+2^11+2^13+1 : ℕ).Prime := by norm_num
private theorem pr32 : (2^7+2^12+2^20+1 : ℕ).Prime := by norm_num
private theorem pr33 : (2^7+2^17+2^19+1 : ℕ).Prime := by norm_num
private theorem pr34 : (2^7+2^21+2^21+1 : ℕ).Prime := by norm_num
private theorem pr35 : (2^9+2^9+2^19+1 : ℕ).Prime := by norm_num
private theorem pr36 : (2^9+2^11+2^17+1 : ℕ).Prime := by norm_num
private theorem pr37 : (2^9+2^11+2^25+1 : ℕ).Prime := by norm_num
private theorem pr38 : (2^9+2^13+2^19+1 : ℕ).Prime := by norm_num
private theorem pr39 : (2^9+2^13+2^23+1 : ℕ).Prime := by norm_num
private theorem pr40 : (2^9+2^17+2^17+1 : ℕ).Prime := by norm_num
private theorem pr41 : (2^9+2^19+2^19+1 : ℕ).Prime := by norm_num
private theorem pr42 : (2^10+2^10+2^17+1 : ℕ).Prime := by norm_num
private theorem pr43 : (2^10+2^12+2^21+1 : ℕ).Prime := by norm_num
private theorem pr44 : (2^10+2^15+2^18+1 : ℕ).Prime := by norm_num
private theorem pr45 : (2^11+2^11+2^13+1 : ℕ).Prime := by norm_num
private theorem pr46 : (2^11+2^11+2^21+1 : ℕ).Prime := by norm_num
private theorem pr47 : (2^11+2^13+2^19+1 : ℕ).Prime := by norm_num
private theorem pr48 : (2^11+2^16+2^16+1 : ℕ).Prime := by norm_num
private theorem pr49 : (2^11+2^16+2^24+1 : ℕ).Prime := by norm_num
private theorem pr50 : (2^11+2^18+2^22+1 : ℕ).Prime := by norm_num
private theorem pr51 : (2^12+2^12+2^15+1 : ℕ).Prime := by norm_num
private theorem pr52 : (2^13+2^13+2^17+1 : ℕ).Prime := by norm_num
private theorem pr53 : (2^13+2^13+2^23+1 : ℕ).Prime := by norm_num
private theorem pr54 : (2^13+2^14+2^14+1 : ℕ).Prime := by norm_num
private theorem pr55 : (2^13+2^17+2^23+1 : ℕ).Prime := by norm_num
private theorem pr56 : (2^14+2^14+2^15+1 : ℕ).Prime := by norm_num
private theorem pr57 : (2^14+2^14+2^17+1 : ℕ).Prime := by norm_num
private theorem pr58 : (2^14+2^14+2^19+1 : ℕ).Prime := by norm_num
private theorem pr59 : (2^15+2^16+2^16+1 : ℕ).Prime := by norm_num
private theorem pr60 : (2^15+2^18+2^18+1 : ℕ).Prime := by norm_num
private theorem pr61 : (2^15+2^19+2^21+1 : ℕ).Prime := by norm_num

private theorem block301 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 315) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 301 3 17 17 2 ⟨by norm_num, by decide, by decide, pr19⟩
  · exact mk291 302 6 7 18 7 ⟨by norm_num, by decide, by decide, pr27⟩
  · exact mk291 303 11 11 13 7 ⟨by norm_num, by decide, by decide, pr45⟩
  · exact mk291 304 7 12 20 2 ⟨by norm_num, by decide, by decide, pr32⟩
  · exact mk291 305 9 13 19 0 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 306 12 12 15 5 ⟨by norm_num, by decide, by decide, pr51⟩
  · exact mk291 307 9 13 19 1 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 308 2 8 15 9 ⟨by norm_num, by decide, by decide, pr13⟩
  · exact mk291 309 5 13 13 8 ⟨by norm_num, by decide, by decide, pr24⟩
  · exact mk291 310 3 8 8 11 ⟨by norm_num, by decide, by decide, pr16⟩
  · exact mk291 311 3 17 17 3 ⟨by norm_num, by decide, by decide, pr19⟩
  · exact mk291 312 13 14 14 4 ⟨by norm_num, by decide, by decide, pr54⟩
  · exact mk291 313 9 13 19 2 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 314 7 12 20 3 ⟨by norm_num, by decide, by decide, pr32⟩
  · exact mk291 315 13 13 17 1 ⟨by norm_num, by decide, by decide, pr52⟩

private theorem block316 (n : ℕ) (hl : 316 ≤ n) (hu : n ≤ 330) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 316 11 16 16 0 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 317 5 13 21 0 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 318 11 16 16 1 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 319 5 13 21 1 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 320 2 5 6 12 ⟨by norm_num, by decide, by decide, pr12⟩
  · exact mk291 321 13 13 17 2 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 322 2 4 15 10 ⟨by norm_num, by decide, by decide, pr11⟩
  · exact mk291 323 9 13 19 3 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 324 11 16 16 2 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 325 11 13 19 0 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 326 10 15 18 1 ⟨by norm_num, by decide, by decide, pr44⟩
  · exact mk291 327 11 13 19 1 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 328 12 12 15 6 ⟨by norm_num, by decide, by decide, pr51⟩
  · exact mk291 329 9 17 17 0 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 330 13 14 14 5 ⟨by norm_num, by decide, by decide, pr54⟩

private theorem block331 (n : ℕ) (hl : 331 ≤ n) (hu : n ≤ 345) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 331 13 13 17 3 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 332 2 2 9 12 ⟨by norm_num, by decide, by decide, pr9⟩
  · exact mk291 333 11 13 19 2 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 334 11 16 16 3 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 335 5 13 21 3 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 336 5 14 14 8 ⟨by norm_num, by decide, by decide, pr26⟩
  · exact mk291 337 9 13 19 4 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 338 0 0 1 13 ⟨by norm_num, by decide, by decide, pr0⟩
  · exact mk291 339 1 17 17 5 ⟨by norm_num, by decide, by decide, pr7⟩
  · exact mk291 340 14 14 17 0 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 341 11 11 21 0 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 342 14 14 17 1 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 343 11 13 19 3 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 344 10 12 21 1 ⟨by norm_num, by decide, by decide, pr43⟩
  · exact mk291 345 13 13 17 4 ⟨by norm_num, by decide, by decide, pr52⟩

private theorem block346 (n : ℕ) (hl : 346 ≤ n) (hu : n ≤ 360) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 346 2 8 15 10 ⟨by norm_num, by decide, by decide, pr13⟩
  · exact mk291 347 9 17 17 3 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 348 14 14 17 2 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 349 7 17 19 0 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 350 10 12 21 2 ⟨by norm_num, by decide, by decide, pr43⟩
  · exact mk291 351 7 17 19 1 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 352 13 14 14 6 ⟨by norm_num, by decide, by decide, pr54⟩
  · exact mk291 353 3 13 23 0 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 354 12 12 15 7 ⟨by norm_num, by decide, by decide, pr51⟩
  · exact mk291 355 9 13 19 5 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 356 3 8 8 12 ⟨by norm_num, by decide, by decide, pr16⟩
  · exact mk291 357 11 13 19 4 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 358 14 14 17 3 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 359 11 11 21 3 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 360 10 12 21 3 ⟨by norm_num, by decide, by decide, pr43⟩

private theorem block361 (n : ℕ) (hl : 361 ≤ n) (hu : n ≤ 375) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 361 9 17 17 4 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 362 0 0 7 13 ⟨by norm_num, by decide, by decide, pr1⟩
  · exact mk291 363 13 13 17 5 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 364 2 4 15 11 ⟨by norm_num, by decide, by decide, pr11⟩
  · exact mk291 365 3 17 17 6 ⟨by norm_num, by decide, by decide, pr19⟩
  · exact mk291 366 11 16 16 5 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 367 7 17 19 3 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 368 15 16 16 0 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 369 7 11 13 10 ⟨by norm_num, by decide, by decide, pr31⟩
  · exact mk291 370 15 16 16 1 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 371 3 13 23 3 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 372 14 14 17 4 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 373 11 11 21 4 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 374 10 12 21 4 ⟨by norm_num, by decide, by decide, pr43⟩
  · exact mk291 375 11 13 19 5 ⟨by norm_num, by decide, by decide, pr47⟩

private theorem block376 (n : ℕ) (hl : 376 ≤ n) (hu : n ≤ 390) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 376 15 16 16 2 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 377 9 13 19 6 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 378 14 14 19 1 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 379 9 17 17 5 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 380 14 14 15 6 ⟨by norm_num, by decide, by decide, pr56⟩
  · exact mk291 381 7 17 19 4 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 382 2 2 9 13 ⟨by norm_num, by decide, by decide, pr9⟩
  · exact mk291 383 1 9 19 9 ⟨by norm_num, by decide, by decide, pr5⟩
  · exact mk291 384 14 14 19 2 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 385 13 13 17 6 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 386 15 16 16 3 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 387 1 17 17 7 ⟨by norm_num, by decide, by decide, pr7⟩
  · exact mk291 388 11 16 16 6 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 389 5 13 21 6 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 390 14 14 17 5 ⟨by norm_num, by decide, by decide, pr57⟩

private theorem block391 (n : ℕ) (hl : 391 ≤ n) (hu : n ≤ 405) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 391 11 11 21 5 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 392 10 12 21 5 ⟨by norm_num, by decide, by decide, pr43⟩
  · exact mk291 393 1 1 1 14 ⟨by norm_num, by decide, by decide, pr2⟩
  · exact mk291 394 14 14 19 3 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 395 7 9 25 3 ⟨by norm_num, by decide, by decide, pr30⟩
  · exact mk291 396 2 2 23 8 ⟨by norm_num, by decide, by decide, pr10⟩
  · exact mk291 397 11 13 19 6 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 398 6 13 24 2 ⟨by norm_num, by decide, by decide, pr28⟩
  · exact mk291 399 7 17 19 5 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 400 15 16 16 4 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 401 9 17 17 6 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 402 1 2 4 14 ⟨by norm_num, by decide, by decide, pr3⟩
  · exact mk291 403 9 13 19 7 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 404 6 7 18 10 ⟨by norm_num, by decide, by decide, pr27⟩
  · exact mk291 405 11 11 13 10 ⟨by norm_num, by decide, by decide, pr45⟩

private theorem block406 (n : ℕ) (hl : 406 ≤ n) (hu : n ≤ 420) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 406 10 10 17 9 ⟨by norm_num, by decide, by decide, pr42⟩
  · exact mk291 407 9 13 23 3 ⟨by norm_num, by decide, by decide, pr39⟩
  · exact mk291 408 14 14 19 4 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 409 1 11 21 8 ⟨by norm_num, by decide, by decide, pr6⟩
  · exact mk291 410 2 4 15 12 ⟨by norm_num, by decide, by decide, pr11⟩
  · exact mk291 411 13 13 17 7 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 412 14 14 17 6 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 413 11 11 21 6 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 414 11 16 16 7 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 415 5 13 21 7 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 416 4 4 15 12 ⟨by norm_num, by decide, by decide, pr21⟩
  · exact mk291 417 1 17 17 8 ⟨by norm_num, by decide, by decide, pr7⟩
  · exact mk291 418 15 16 16 5 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 419 9 19 19 3 ⟨by norm_num, by decide, by decide, pr41⟩
  · exact mk291 420 2 2 7 14 ⟨by norm_num, by decide, by decide, pr8⟩

private theorem block421 (n : ℕ) (hl : 421 ≤ n) (hu : n ≤ 435) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 421 7 17 19 6 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 422 10 15 18 7 ⟨by norm_num, by decide, by decide, pr44⟩
  · exact mk291 423 11 13 19 7 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 424 7 12 20 8 ⟨by norm_num, by decide, by decide, pr32⟩
  · exact mk291 425 3 13 23 6 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 426 14 14 19 5 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 427 9 17 17 7 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 428 6 14 25 0 ⟨by norm_num, by decide, by decide, pr29⟩
  · exact mk291 429 3 15 25 0 ⟨by norm_num, by decide, by decide, pr18⟩
  · exact mk291 430 2 2 23 9 ⟨by norm_num, by decide, by decide, pr10⟩
  · exact mk291 431 3 15 25 1 ⟨by norm_num, by decide, by decide, pr18⟩
  · exact mk291 432 3 6 6 14 ⟨by norm_num, by decide, by decide, pr15⟩
  · exact mk291 433 9 13 19 8 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 434 2 8 15 12 ⟨by norm_num, by decide, by decide, pr13⟩
  · exact mk291 435 13 13 23 1 ⟨by norm_num, by decide, by decide, pr53⟩

private theorem block436 (n : ℕ) (hl : 436 ≤ n) (hu : n ≤ 450) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 436 15 18 18 0 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 437 3 15 25 2 ⟨by norm_num, by decide, by decide, pr18⟩
  · exact mk291 438 14 14 17 7 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 439 11 11 21 7 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 440 15 16 16 6 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 441 13 13 17 8 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 442 13 14 14 9 ⟨by norm_num, by decide, by decide, pr54⟩
  · exact mk291 443 1 11 21 9 ⟨by norm_num, by decide, by decide, pr6⟩
  · exact mk291 444 15 18 18 2 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 445 5 13 21 8 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 446 6 14 25 3 ⟨by norm_num, by decide, by decide, pr29⟩
  · exact mk291 447 7 17 19 7 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 448 14 14 19 6 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 449 7 9 25 6 ⟨by norm_num, by decide, by decide, pr30⟩
  · exact mk291 450 5 14 14 11 ⟨by norm_num, by decide, by decide, pr26⟩

private theorem block451 (n : ℕ) (hl : 451 ≤ n) (hu : n ≤ 465) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 451 3 13 23 7 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 452 10 15 18 8 ⟨by norm_num, by decide, by decide, pr44⟩
  · exact mk291 453 11 13 19 8 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 454 15 18 18 3 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 455 3 17 17 9 ⟨by norm_num, by decide, by decide, pr19⟩
  · exact mk291 456 12 12 15 10 ⟨by norm_num, by decide, by decide, pr51⟩
  · exact mk291 457 9 17 17 8 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 458 7 12 20 9 ⟨by norm_num, by decide, by decide, pr32⟩
  · exact mk291 459 1 3 3 15 ⟨by norm_num, by decide, by decide, pr4⟩
  · exact mk291 460 3 8 8 14 ⟨by norm_num, by decide, by decide, pr16⟩
  · exact mk291 461 3 15 25 4 ⟨by norm_num, by decide, by decide, pr18⟩
  · exact mk291 462 6 13 24 6 ⟨by norm_num, by decide, by decide, pr28⟩
  · exact mk291 463 1 9 19 11 ⟨by norm_num, by decide, by decide, pr5⟩
  · exact mk291 464 11 18 22 0 ⟨by norm_num, by decide, by decide, pr50⟩
  · exact mk291 465 7 21 21 0 ⟨by norm_num, by decide, by decide, pr34⟩

private theorem block466 (n : ℕ) (hl : 466 ≤ n) (hu : n ≤ 480) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 466 15 16 16 7 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 467 9 13 19 9 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 468 14 14 17 8 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 469 11 11 21 8 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 470 10 12 21 8 ⟨by norm_num, by decide, by decide, pr43⟩
  · exact mk291 471 5 11 11 13 ⟨by norm_num, by decide, by decide, pr23⟩
  · exact mk291 472 11 18 22 2 ⟨by norm_num, by decide, by decide, pr50⟩
  · exact mk291 473 7 21 21 2 ⟨by norm_num, by decide, by decide, pr34⟩
  · exact mk291 474 14 14 19 7 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 475 13 13 17 9 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 476 11 16 24 0 ⟨by norm_num, by decide, by decide, pr49⟩
  · exact mk291 477 7 17 19 8 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 478 11 16 16 9 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 479 5 13 21 9 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 480 13 14 14 10 ⟨by norm_num, by decide, by decide, pr54⟩

private theorem block481 (n : ℕ) (hl : 481 ≤ n) (hu : n ≤ 495) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 481 3 13 23 8 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 482 11 18 22 3 ⟨by norm_num, by decide, by decide, pr50⟩
  · exact mk291 483 7 21 21 3 ⟨by norm_num, by decide, by decide, pr34⟩
  · exact mk291 484 2 8 15 13 ⟨by norm_num, by decide, by decide, pr13⟩
  · exact mk291 485 9 11 25 6 ⟨by norm_num, by decide, by decide, pr37⟩
  · exact mk291 486 15 18 18 5 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 487 11 13 19 9 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 488 3 22 22 0 ⟨by norm_num, by decide, by decide, pr20⟩
  · exact mk291 489 1 17 17 10 ⟨by norm_num, by decide, by decide, pr7⟩
  · exact mk291 490 3 22 22 1 ⟨by norm_num, by decide, by decide, pr20⟩
  · exact mk291 491 9 17 17 9 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 492 6 7 18 12 ⟨by norm_num, by decide, by decide, pr27⟩
  · exact mk291 493 3 17 17 10 ⟨by norm_num, by decide, by decide, pr19⟩
  · exact mk291 494 2 2 9 15 ⟨by norm_num, by decide, by decide, pr9⟩
  · exact mk291 495 13 17 23 1 ⟨by norm_num, by decide, by decide, pr55⟩

private theorem block496 (n : ℕ) (hl : 496 ≤ n) (hu : n ≤ 510) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 496 15 16 16 8 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 497 7 21 21 4 ⟨by norm_num, by decide, by decide, pr34⟩
  · exact mk291 498 12 12 15 11 ⟨by norm_num, by decide, by decide, pr51⟩
  · exact mk291 499 9 19 19 7 ⟨by norm_num, by decide, by decide, pr41⟩
  · exact mk291 500 6 14 25 6 ⟨by norm_num, by decide, by decide, pr29⟩
  · exact mk291 501 3 15 25 6 ⟨by norm_num, by decide, by decide, pr18⟩
  · exact mk291 502 14 14 17 9 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 503 11 11 21 9 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 504 14 14 19 8 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 505 9 13 19 10 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 506 3 22 22 3 ⟨by norm_num, by decide, by decide, pr20⟩
  · exact mk291 507 7 11 13 13 ⟨by norm_num, by decide, by decide, pr31⟩
  · exact mk291 508 15 18 18 6 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 509 1 9 19 12 ⟨by norm_num, by decide, by decide, pr5⟩
  · exact mk291 510 2 2 23 11 ⟨by norm_num, by decide, by decide, pr10⟩

private theorem block511 (n : ℕ) (hl : 511 ≤ n) (hu : n ≤ 525) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 511 7 17 19 9 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 512 0 0 1 16 ⟨by norm_num, by decide, by decide, pr0⟩
  · exact mk291 513 13 13 17 10 ⟨by norm_num, by decide, by decide, pr52⟩
  · exact mk291 514 11 18 22 5 ⟨by norm_num, by decide, by decide, pr50⟩
  · exact mk291 515 3 13 23 9 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 516 11 16 16 10 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 517 5 13 21 10 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 518 3 8 8 15 ⟨by norm_num, by decide, by decide, pr16⟩
  · exact mk291 519 5 13 13 13 ⟨by norm_num, by decide, by decide, pr24⟩
  · exact mk291 520 3 22 22 4 ⟨by norm_num, by decide, by decide, pr20⟩
  · exact mk291 521 1 3 3 16 ⟨by norm_num, by decide, by decide, pr4⟩
  · exact mk291 522 13 14 14 11 ⟨by norm_num, by decide, by decide, pr54⟩
  · exact mk291 523 1 11 21 11 ⟨by norm_num, by decide, by decide, pr6⟩
  · exact mk291 524 10 15 18 10 ⟨by norm_num, by decide, by decide, pr44⟩
  · exact mk291 525 11 13 19 10 ⟨by norm_num, by decide, by decide, pr47⟩

private theorem block526 (n : ℕ) (hl : 526 ≤ n) (hu : n ≤ 540) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 526 6 14 25 7 ⟨by norm_num, by decide, by decide, pr29⟩
  · exact mk291 527 3 15 25 7 ⟨by norm_num, by decide, by decide, pr18⟩
  · exact mk291 528 2 13 22 10 ⟨by norm_num, by decide, by decide, pr14⟩
  · exact mk291 529 9 17 17 10 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 530 15 16 16 9 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 531 1 17 17 11 ⟨by norm_num, by decide, by decide, pr7⟩
  · exact mk291 532 10 10 17 12 ⟨by norm_num, by decide, by decide, pr42⟩
  · exact mk291 533 9 11 17 12 ⟨by norm_num, by decide, by decide, pr36⟩
  · exact mk291 534 15 18 18 7 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 535 3 17 17 11 ⟨by norm_num, by decide, by decide, pr19⟩
  · exact mk291 536 11 18 22 6 ⟨by norm_num, by decide, by decide, pr50⟩
  · exact mk291 537 7 21 21 6 ⟨by norm_num, by decide, by decide, pr34⟩
  · exact mk291 538 14 14 19 9 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 539 7 9 25 9 ⟨by norm_num, by decide, by decide, pr30⟩
  · exact mk291 540 14 14 17 10 ⟨by norm_num, by decide, by decide, pr57⟩

private theorem block541 (n : ℕ) (hl : 541 ≤ n) (hu : n ≤ 555) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 541 11 11 21 10 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 542 10 12 21 10 ⟨by norm_num, by decide, by decide, pr43⟩
  · exact mk291 543 11 11 13 13 ⟨by norm_num, by decide, by decide, pr45⟩
  · exact mk291 544 12 12 15 12 ⟨by norm_num, by decide, by decide, pr51⟩
  · exact mk291 545 15 19 21 4 ⟨by norm_num, by decide, by decide, pr61⟩
  · exact mk291 546 5 14 14 13 ⟨by norm_num, by decide, by decide, pr26⟩
  · exact mk291 547 9 13 19 11 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 548 11 16 24 6 ⟨by norm_num, by decide, by decide, pr49⟩
  · exact mk291 549 7 17 19 10 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 550 14 14 15 11 ⟨by norm_num, by decide, by decide, pr56⟩
  · exact mk291 551 9 13 23 9 ⟨by norm_num, by decide, by decide, pr39⟩
  · exact mk291 552 3 6 6 16 ⟨by norm_num, by decide, by decide, pr15⟩
  · exact mk291 553 3 13 23 10 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 554 4 7 12 15 ⟨by norm_num, by decide, by decide, pr22⟩
  · exact mk291 555 13 13 17 11 ⟨by norm_num, by decide, by decide, pr52⟩

private theorem block556 (n : ℕ) (hl : 556 ≤ n) (hu : n ≤ 570) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 556 2 2 23 12 ⟨by norm_num, by decide, by decide, pr10⟩
  · exact mk291 557 3 15 25 8 ⟨by norm_num, by decide, by decide, pr18⟩
  · exact mk291 558 11 16 16 11 ⟨by norm_num, by decide, by decide, pr48⟩
  · exact mk291 559 5 13 21 11 ⟨by norm_num, by decide, by decide, pr25⟩
  · exact mk291 560 3 22 22 6 ⟨by norm_num, by decide, by decide, pr20⟩
  · exact mk291 561 7 11 13 14 ⟨by norm_num, by decide, by decide, pr31⟩
  · exact mk291 562 11 18 22 7 ⟨by norm_num, by decide, by decide, pr50⟩
  · exact mk291 563 7 21 21 7 ⟨by norm_num, by decide, by decide, pr34⟩
  · exact mk291 564 15 18 18 8 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 565 13 17 23 6 ⟨by norm_num, by decide, by decide, pr55⟩
  · exact mk291 566 10 15 18 11 ⟨by norm_num, by decide, by decide, pr44⟩
  · exact mk291 567 11 13 19 11 ⟨by norm_num, by decide, by decide, pr47⟩
  · exact mk291 568 15 16 16 10 ⟨by norm_num, by decide, by decide, pr59⟩
  · exact mk291 569 1 11 21 12 ⟨by norm_num, by decide, by decide, pr6⟩
  · exact mk291 570 2 13 22 11 ⟨by norm_num, by decide, by decide, pr14⟩

private theorem block571 (n : ℕ) (hl : 571 ≤ n) (hu : n ≤ 585) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 571 9 17 17 11 ⟨by norm_num, by decide, by decide, pr40⟩
  · exact mk291 572 2 4 15 15 ⟨by norm_num, by decide, by decide, pr11⟩
  · exact mk291 573 5 13 13 14 ⟨by norm_num, by decide, by decide, pr24⟩
  · exact mk291 574 11 16 24 7 ⟨by norm_num, by decide, by decide, pr49⟩
  · exact mk291 575 9 11 25 9 ⟨by norm_num, by decide, by decide, pr37⟩
  · exact mk291 576 14 14 19 10 ⟨by norm_num, by decide, by decide, pr58⟩
  · exact mk291 577 1 17 17 12 ⟨by norm_num, by decide, by decide, pr7⟩
  · exact mk291 578 4 4 15 15 ⟨by norm_num, by decide, by decide, pr21⟩
  · exact mk291 579 1 1 1 17 ⟨by norm_num, by decide, by decide, pr2⟩
  · exact mk291 580 3 8 8 16 ⟨by norm_num, by decide, by decide, pr16⟩
  · exact mk291 581 3 17 17 12 ⟨by norm_num, by decide, by decide, pr19⟩
  · exact mk291 582 14 14 17 11 ⟨by norm_num, by decide, by decide, pr57⟩
  · exact mk291 583 11 11 21 11 ⟨by norm_num, by decide, by decide, pr46⟩
  · exact mk291 584 10 12 21 11 ⟨by norm_num, by decide, by decide, pr43⟩
  · exact mk291 585 15 19 21 6 ⟨by norm_num, by decide, by decide, pr61⟩

private theorem block586 (n : ℕ) (hl : 586 ≤ n) (hu : n ≤ 600) : 0 < OMA.S_oeis_a291150.a n := by
  interval_cases n
  · exact mk291 586 3 22 22 7 ⟨by norm_num, by decide, by decide, pr20⟩
  · exact mk291 587 1 3 3 17 ⟨by norm_num, by decide, by decide, pr4⟩
  · exact mk291 588 1 2 4 17 ⟨by norm_num, by decide, by decide, pr3⟩
  · exact mk291 589 9 13 23 10 ⟨by norm_num, by decide, by decide, pr39⟩
  · exact mk291 590 6 14 25 9 ⟨by norm_num, by decide, by decide, pr29⟩
  · exact mk291 591 7 17 19 11 ⟨by norm_num, by decide, by decide, pr33⟩
  · exact mk291 592 11 18 22 8 ⟨by norm_num, by decide, by decide, pr50⟩
  · exact mk291 593 9 13 19 12 ⟨by norm_num, by decide, by decide, pr38⟩
  · exact mk291 594 12 12 15 13 ⟨by norm_num, by decide, by decide, pr51⟩
  · exact mk291 595 3 13 23 11 ⟨by norm_num, by decide, by decide, pr17⟩
  · exact mk291 596 2 8 15 15 ⟨by norm_num, by decide, by decide, pr13⟩
  · exact mk291 597 11 11 13 14 ⟨by norm_num, by decide, by decide, pr45⟩
  · exact mk291 598 15 18 18 9 ⟨by norm_num, by decide, by decide, pr60⟩
  · exact mk291 599 9 9 19 13 ⟨by norm_num, by decide, by decide, pr35⟩
  · exact mk291 600 5 14 14 14 ⟨by norm_num, by decide, by decide, pr26⟩

theorem OMA.solution : OMA.R_oeis_a291150_R1_H1_R1_H2_R1.H1 := by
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
