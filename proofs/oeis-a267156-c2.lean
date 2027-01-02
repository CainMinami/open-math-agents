import OMAStatements.S_oeis_a267156_c2

namespace OMA.P_oeis_a267156_c2

open OMA.S_oeis_a267156_c2 PowerSeries

/-- A row with background `b` and finitely many deviating cells `S`. -/
private def dev (b : Bool) (S : List ℤ) (i : ℤ) : Bool := xor b (decide (i ∈ S))

private lemma dev_far {b : Bool} {S : List ℤ} (hS : ∀ j ∈ S, -20 ≤ j ∧ j ≤ 20) {i : ℤ}
    (hi : i < -20 ∨ 20 < i) : dev b S i = b := by
  have : i ∉ S := fun h => by have := hS i h; omega
  simp [dev, this]

/-- One step of the automaton on rows of this form. -/
private lemma next (n : ℕ) {b b' : Bool} {S S' : List ℤ} (h : ∀ i, row n i = dev b S i)
    (hb : rule b b b = b') (hS : ∀ j ∈ S, -20 ≤ j ∧ j ≤ 20) (hS' : ∀ j ∈ S', -20 ≤ j ∧ j ≤ 20)
    (hin : ∀ j : Fin 43, rule (dev b S ((j : ℤ) - 21 - 1)) (dev b S ((j : ℤ) - 21))
      (dev b S ((j : ℤ) - 21 + 1)) = dev b' S' ((j : ℤ) - 21)) :
    ∀ i, row (n + 1) i = dev b' S' i := by
  intro i
  change rule (row n (i - 1)) (row n i) (row n (i + 1)) = _
  rw [h, h, h]
  by_cases hi : -21 ≤ i ∧ i ≤ 21
  · have := hin ⟨(i + 21).toNat, by omega⟩
    have e : ((((⟨(i + 21).toNat, by omega⟩ : Fin 43) : ℕ) : ℤ)) - 21 = i := by
      simp only []; omega
    rwa [e] at this
  · rw [dev_far hS (by omega), dev_far hS (by omega), dev_far hS (by omega),
      dev_far hS' (by omega), hb]

private lemma r0 : ∀ i, row 0 i = dev false [0] i := by
  intro i; simp [row, dev]
private lemma r1 : ∀ i, row 1 i = dev true [0, 1] i :=
  next 0 r0 (by decide) (by decide) (by decide) (by decide)
private lemma r2 : ∀ i, row 2 i = dev false [-1, 1, 2] i :=
  next 1 r1 (by decide) (by decide) (by decide) (by decide)
private lemma r3 : ∀ i, row 3 i = dev true [-1, 3] i :=
  next 2 r2 (by decide) (by decide) (by decide) (by decide)
private lemma r4 : ∀ i, row 4 i = dev false [-2, -1, 0, 2, 3, 4] i :=
  next 3 r3 (by decide) (by decide) (by decide) (by decide)
private lemma r5 : ∀ i, row 5 i = dev true [-1, 3, 5] i :=
  next 4 r4 (by decide) (by decide) (by decide) (by decide)
private lemma r6 : ∀ i, row 6 i = dev false [-2, -1, 0, 2, 3, 5, 6] i :=
  next 5 r5 (by decide) (by decide) (by decide) (by decide)
private lemma r7 : ∀ i, row 7 i = dev true [-1, 7] i :=
  next 6 r6 (by decide) (by decide) (by decide) (by decide)
private lemma r8 : ∀ i, row 8 i = dev false [-2, -1, 0, 6, 7, 8] i :=
  next 7 r7 (by decide) (by decide) (by decide) (by decide)
private lemma r9 : ∀ i, row 9 i = dev true [-1, 1, 7, 9] i :=
  next 8 r8 (by decide) (by decide) (by decide) (by decide)
private lemma r10 : ∀ i, row 10 i = dev false [-2, -1, 1, 2, 6, 7, 9, 10] i :=
  next 9 r9 (by decide) (by decide) (by decide) (by decide)
private lemma r11 : ∀ i, row 11 i = dev true [3, 11] i :=
  next 10 r10 (by decide) (by decide) (by decide) (by decide)
private lemma r12 : ∀ i, row 12 i = dev false [2, 3, 4, 10, 11, 12] i :=
  next 11 r11 (by decide) (by decide) (by decide) (by decide)

/-- After row 8 the picture repeats every four rows, moved four cells to the right. -/
private lemma shift (k : ℕ) : ∀ i, row (8 + k + 4) i = row (8 + k) (i - 4) := by
  induction k with
  | zero =>
    intro i
    rw [show 8 + 0 + 4 = 12 from rfl, show 8 + 0 = 8 from rfl, r12, r8]
    by_cases hi : -30 ≤ i ∧ i ≤ 30
    · have hd : ∀ j : Fin 61, dev false [2, 3, 4, 10, 11, 12] ((j : ℤ) - 30)
          = dev false [-2, -1, 0, 6, 7, 8] ((j : ℤ) - 30 - 4) := by decide
      have := hd ⟨(i + 30).toNat, by omega⟩
      have e : ((((⟨(i + 30).toNat, by omega⟩ : Fin 61) : ℕ) : ℤ)) - 30 = i := by
        simp only []; omega
      rwa [e] at this
    · rw [dev_far (by decide) (by omega), dev_far (by decide) (by omega)]
  | succ k ih =>
    intro i
    change rule (row (8 + k + 4) (i - 1)) (row (8 + k + 4) i) (row (8 + k + 4) (i + 1))
      = rule (row (8 + k) (i - 4 - 1)) (row (8 + k) (i - 4)) (row (8 + k) (i - 4 + 1))
    rw [ih, ih, ih, show i - 1 - 4 = i - 4 - 1 by ring, show i + 1 - 4 = i - 4 + 1 by ring]

private lemma dev_left {b : Bool} {S : List ℤ} (hS : ∀ j ∈ S, -4 < j) {i : ℤ}
    (hi : i ≤ -4) : dev b S i = b := by
  have : i ∉ S := fun h => by have := hS i h; omega
  simp [dev, this]

/-- Cells far enough to the left carry the alternating background. -/
private lemma left (k : ℕ) : ∀ i : ℤ, i ≤ -4 → row (8 + k) i = decide ((8 + k) % 2 = 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    rcases Nat.lt_or_ge k 4 with h | h
    · interval_cases k
      · exact (r8 i).trans (dev_left (by decide) hi)
      · exact (r9 i).trans (dev_left (by decide) hi)
      · exact (r10 i).trans (dev_left (by decide) hi)
      · exact (r11 i).trans (dev_left (by decide) hi)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [← add_assoc, shift, ih j (by omega) _ (by omega)]
      congr 1
      apply propext
      omega

private lemma c0 : row 0 0 = true := (r0 0).trans (by decide)
private lemma c1 : row 1 0 = false := (r1 0).trans (by decide)
private lemma c2 : row 2 0 = false := (r2 0).trans (by decide)
private lemma c3 : row 3 0 = true := (r3 0).trans (by decide)
private lemma c4 : row 4 0 = true := (r4 0).trans (by decide)
private lemma c5 : row 5 0 = true := (r5 0).trans (by decide)
private lemma c6 : row 6 0 = true := (r6 0).trans (by decide)
private lemma c7 : row 7 0 = true := (r7 0).trans (by decide)
private lemma c8 : row 8 0 = true := (r8 0).trans (by decide)
private lemma c9 : row 9 0 = true := (r9 0).trans (by decide)
private lemma c10 : row 10 0 = false := (r10 0).trans (by decide)
private lemma c11 : row 11 0 = true := (r11 0).trans (by decide)

/-- The middle column from row 9 on. -/
private lemma col (n : ℕ) (hn : 9 ≤ n) : row n 0 = decide (n % 2 = 1) := by
  rcases Nat.lt_or_ge n 12 with h | h
  · interval_cases n
    · rw [c9]; decide
    · rw [c10]; decide
    · rw [c11]; decide
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 12 + j = 8 + j + 4 by ring, shift, left j _ (by norm_num)]
    congr 1
    apply propext
    omega

private lemma astep (n : ℕ) : a (n + 1) = 10 * a n + (row (n + 1) 0).toNat := by
  unfold a
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ n := by simpa [Nat.lt_succ_iff] using ht
    rw [Nat.succ_sub ht', pow_succ]
    split_ifs <;> ring
  · cases row (n + 1) 0 <;> simp

private lemma a0 : a 0 = 1 := by decide
private lemma a1 : a 1 = 10 := by
  rw [astep 0, a0, c1]; decide
private lemma a2 : a 2 = 100 := by
  rw [astep 1, a1, c2]; decide
private lemma a3 : a 3 = 1001 := by
  rw [astep 2, a2, c3]; decide
private lemma a4 : a 4 = 10011 := by
  rw [astep 3, a3, c4]; decide
private lemma a5 : a 5 = 100111 := by
  rw [astep 4, a4, c5]; decide
private lemma a6 : a 6 = 1001111 := by
  rw [astep 5, a5, c6]; decide
private lemma a7 : a 7 = 10011111 := by
  rw [astep 6, a6, c7]; decide
private lemma a8 : a 8 = 100111111 := by
  rw [astep 7, a7, c8]; decide
private lemma a9 : a 9 = 1001111111 := by
  rw [astep 8, a8, c9]; decide
private lemma a10 : a 10 = 10011111110 := by
  rw [astep 9, a9, c10]; decide

private lemma stepZ (n : ℕ) (hn : 9 ≤ n + 1) :
    (a (n + 1) : ℤ) = 10 * a n + (if (n + 1) % 2 = 1 then 1 else 0) := by
  rw [astep, col _ hn]
  by_cases h : (n + 1) % 2 = 1 <;> simp [h]

private lemma recur (k : ℕ) :
    (a (k + 11) : ℤ) = 10 * a (k + 10) + a (k + 9) - 10 * a (k + 8) := by
  have h1 := stepZ (k + 10) (by omega)
  have h2 := stepZ (k + 8) (by omega)
  rw [show k + 10 + 1 = k + 11 by ring] at h1
  rw [show k + 8 + 1 = k + 9 by ring] at h2
  have h3 : (k + 11) % 2 = (k + 9) % 2 := by omega
  rw [h3] at h1
  linarith

private lemma cform (k : ℕ) : (a (k + 8) : ℚ) = (-9 * (-1) ^ (k + 8) + 9910999999 * (2 * 10 ^ k) - 11) / 198 := by
  induction k with
  | zero => rw [show 0 + 8 = 8 from rfl, a8]; norm_num
  | succ k ih =>
    have h := stepZ (k + 8) (by omega)
    have hq : (a (k + 8 + 1) : ℚ) = 10 * a (k + 8) + (if (k + 8 + 1) % 2 = 1 then 1 else 0) := by
      exact_mod_cast h
    rw [show k + 1 + 8 = k + 8 + 1 by ring, hq, ih, pow_succ (-1 : ℚ) (k + 8), pow_succ (10 : ℚ) k]
    rcases Nat.even_or_odd (k + 8) with he | ho
    · have : (k + 8 + 1) % 2 = 1 := by have := Nat.even_iff.1 he; omega
      rw [if_pos this, he.neg_one_pow]; ring
    · have : ¬ (k + 8 + 1) % 2 = 1 := by have := Nat.odd_iff.1 ho; omega
      rw [if_neg this, ho.neg_one_pow]; ring

private lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) =
    1 - X ^ 2 + X ^ 3 + X ^ 4 - X ^ 10 := by
  have hC : (10 : ℤ⟦X⟧) = C (10 : ℤ) := (map_ofNat (C (R := ℤ)) 10).symm
  have hf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X))
      = PowerSeries.mk (fun n => (a n : ℤ))
        - C (10 : ℤ) * (X ^ 1 * PowerSeries.mk (fun n => (a n : ℤ)))
        - X ^ 2 * PowerSeries.mk (fun n => (a n : ℤ))
        + C (10 : ℤ) * (X ^ 3 * PowerSeries.mk (fun n => (a n : ℤ))) := by
    rw [← hC]; ring
  rw [hf]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_one, coeff_X_pow]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hr := recur k
    have g1 : k + 11 - 1 = k + 10 := by omega
    have g2 : k + 11 - 2 = k + 9 := by omega
    have g3 : k + 11 - 3 = k + 8 := by omega
    have z : ∀ j, j ≤ 10 → k + 11 ≠ j := fun j hj => by omega
    rw [g1, g2, g3, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp only [z 0 (by omega), z 2 (by omega), z 3 (by omega), z 4 (by omega), z 10 (by omega),
      if_false]
    linarith

end OMA.P_oeis_a267156_c2

open OMA.P_oeis_a267156_c2 OMA.S_oeis_a267156_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267156_c2.main := by
  refine ⟨?_, ?_, gf⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ n from hn)
    have e : (2 : ℚ) ^ (k + 8 - 7) * 5 ^ (k + 8 - 8) = 2 * 10 ^ k := by
      rw [show k + 8 - 7 = k + 1 by omega, show k + 8 - 8 = k by omega, pow_succ,
        show (10 : ℚ) = 2 * 5 by norm_num, mul_pow]; ring
    rw [cform k, mul_assoc 9910999999, e]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 11 ≤ n from hn)
    exact recur k
