import OMAStatements.S_oeis_a266839_c2

open OMA.S_oeis_a266839_c2 List

private def E := [false,false,true,false,true,true,true,false,false]
private def O := [true,true,true,false,false,false,false,true,false,true,true]

private theorem bg (k : ℕ) : background (2*k+4) = false ∧ background (2*k+5) = true := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+4 = 2*k+5+1 by omega, show 2*(k+1)+5 = 2*k+5+1+1 by omega]
    constructor
    · rw [background, ih.2]; rfl
    rw [background, background, ih.2]
    decide

private theorem pad (b : Bool) (k : ℕ) (l : List Bool) :
    scan b b (replicate k b ++ l) = replicate k (!b) ++ scan b b l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [replicate_succ, cons_append, scan, ih, replicate_succ, cons_append]
    cases b <;> rfl

private theorem tailPad (b : Bool) (k : ℕ) :
    scan b b (replicate k b) = replicate k (!b) := by
  simpa [scan] using pad b k []

private theorem rotateTail (b : Bool) (k : ℕ) :
    replicate k b ++ [b,b] = [b,b] ++ replicate k b := by
  change replicate k b ++ replicate 2 b = replicate 2 b ++ replicate k b
  rw [← replicate_add, ← replicate_add, Nat.add_comm]

private theorem eo (k : ℕ) :
    scan false false ((replicate k false ++ E ++ replicate (3*k) false) ++ [false,false]) =
      replicate k true ++ O ++ replicate (3*k) true := by
  simp only [append_assoc, rotateTail, pad]
  change replicate k true ++ (O ++ scan false false (replicate (3*k) false)) = _
  rw [tailPad]
  rfl

private theorem oe (k : ℕ) :
    scan true true ((replicate k true ++ O ++ replicate (3*k) true) ++ [true,true]) =
      replicate (k+1) false ++ E ++ replicate (3*(k+1)) false := by
  rw [replicate_add k 1, show 3*(k+1) = 3+3*k by omega, replicate_add 3]
  simp only [append_assoc, rotateTail, pad]
  change replicate k false ++ ([false] ++ (E ++ ([false,false,false] ++
    scan true true (replicate (3*k) true)))) = _
  rw [tailPad]
  rfl

private theorem rows (k : ℕ) :
    row (2*k+4) = replicate k false ++ E ++ replicate (3*k) false ∧
    row (2*k+5) = replicate k true ++ O ++ replicate (3*k) true := by
  have ev : row (2*k+4) = replicate k false ++ E ++ replicate (3*k) false := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1)+4 = 2*k+5+1 by omega, row, (bg k).2, row, (bg k).1, ih, eo, oe]
  exact ⟨ev, by rw [row, (bg k).1, ev, eo]⟩

private theorem zeroBits (k : ℕ) : Nat.ofDigits 2 (replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ, Nat.ofDigits_cons, ih]

private theorem oneBits (k : ℕ) : ((Nat.ofDigits 2 (replicate k 1) : ℕ) : ℚ) = 2^k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [replicate_succ, Nat.ofDigits_cons, pow_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [ih]
    ring

private theorem evVal (k : ℕ) : (a (2*k+4) : ℚ) = 92 * 8^k := by
  unfold a
  rw [(rows k).1]
  simp only [map_append, map_replicate, reverse_append, reverse_replicate,
    Nat.ofDigits_append, length_replicate, Bool.toNat_false, zeroBits]
  rw [show Nat.ofDigits 2 (E.map Bool.toNat).reverse = 92 by decide]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_mul]
  ring

private theorem odVal (k : ℕ) : (a (2*k+5) : ℚ) = 2048 * 16^k - 244 * 8^k - 1 := by
  unfold a
  rw [(rows k).2]
  simp only [map_append, map_replicate, reverse_append, reverse_replicate,
    Nat.ofDigits_append, length_replicate, Bool.toNat_true]
  rw [show Nat.ofDigits 2 (O.map Bool.toNat).reverse = 1803 by decide,
    show (O.map Bool.toNat).reverse.length = 11 by decide]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [oneBits, oneBits, pow_mul, show (16:ℚ) = 2*8 by norm_num, mul_pow]
  ring

private theorem recurrence (n : ℕ) (hn : 9 < n) :
    (a n : ℚ) = 25 * a (n-2) - 152 * a (n-4) + 128 * a (n-6) := by
  obtain ⟨k,h|h⟩ : ∃ k : ℕ, n = 2*k+10 ∨ n = 2*k+11 := ⟨(n-10)/2, by omega⟩
  · rw [h, show 2*k+10-6 = 2*k+4 by omega, show 2*k+10-4 = 2*(k+1)+4 by omega,
      show 2*k+10-2 = 2*(k+2)+4 by omega, show 2*k+10 = 2*(k+3)+4 by omega]
    simp only [evVal, pow_add]
    ring
  · rw [h, show 2*k+11-6 = 2*k+5 by omega, show 2*k+11-4 = 2*(k+1)+5 by omega,
      show 2*k+11-2 = 2*(k+2)+5 by omega, show 2*k+11 = 2*(k+3)+5 by omega]
    simp only [odVal, pow_add]
    ring

open PowerSeries

private theorem gf (A : ℚ⟦X⟧) (ha : ∀ n, coeff n A = (a n : ℚ)) :
    A - 25 • (A*X^2) + 152 • (A*X^4) - 128 • (A*X^6) =
    X^0 + 4 • X^1 - 15 • X^2 - 3 • X^3 - 6 • X^4 - 14 • X^5 -
      172 • X^6 - 28 • X^7 + 192 • X^8 - 64 • X^9 := by
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', ha, coeff_X_pow]
  by_cases h : 9 < n
  · simp (disch := omega) only [if_neg, if_pos, nsmul_eq_mul]
    push_cast
    linarith [recurrence n h]
  have a0 : a 0 = 1 := by decide
  have a1 : a 1 = 4 := by decide
  have a2 : a 2 = 10 := by decide
  have a3 : a 3 = 97 := by decide
  have a4 := evVal 0
  have a5 := odVal 0
  have a6 := evVal 1
  have a7 := odVal 1
  have a8 := evVal 2
  have a9 := odVal 2
  norm_num at a4 a5 a6 a7 a8 a9
  interval_cases n <;> norm_num [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9]

theorem OMA.solution : type_of% @OMA.S_oeis_a266839_c2.main := by
  refine ⟨recurrence, ?_, ?_, ?_⟩
  · have h := gf (PowerSeries.mk (fun n => (a n : ℚ))) (fun n => coeff_mk n _)
    simp only [nsmul_eq_mul] at h
    push_cast at h
    linear_combination h
  · rintro n hn ⟨j,hj⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+5 := ⟨j-2, by omega⟩
    rw [odVal, show (2*k+5)/2=k+2 by omega, pow_add, pow_mul, pow_add]
    norm_num
    ring
  · rintro n hn ⟨j,hj⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+4 := ⟨j-2, by omega⟩
    rw [evVal, show (2*k+4)/2=k+2 by omega, pow_add]
    ring
