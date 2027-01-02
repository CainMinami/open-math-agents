import OMAStatements.S_oeis_a129366_c3

namespace OMA_oeis_a129366_c3

open OMA.S_oeis_a129366_c3

private def halfSum (g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n / 2 + 1), g (n - k)

private lemma a_eq_halfSum : a = halfSum (fun m => (catalan m : ℚ)) := rfl

private lemma b_eq_halfSum : b = halfSum (fun m => (Nat.centralBinom m : ℚ)) := rfl

private lemma halfSum_succ_even (g : ℕ → ℚ) (m : ℕ) :
    halfSum g (2 * m + 1) - halfSum g (2 * m) = g (2 * m + 1) - g m := by
  unfold halfSum
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [h1, h2, Finset.sum_range_succ', Finset.sum_range_succ]
  have hsum :
      ∑ k ∈ Finset.range m, g (2 * m + 1 - (k + 1)) =
      ∑ k ∈ Finset.range m, g (2 * m - k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; omega
  have hm : 2 * m - m = m := by omega
  rw [hsum, hm, Nat.sub_zero]
  ring

private lemma halfSum_succ_odd (g : ℕ → ℚ) (m : ℕ) :
    halfSum g (2 * m + 2) - halfSum g (2 * m + 1) = g (2 * m + 2) := by
  unfold halfSum
  have h1 : (2 * m + 2) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, Finset.sum_range_succ']
  have hsum :
      ∑ k ∈ Finset.range (m + 1), g (2 * m + 2 - (k + 1)) =
      ∑ k ∈ Finset.range (m + 1), g (2 * m + 1 - k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; omega
  rw [hsum, Nat.sub_zero]
  ring

private lemma centralBinom_succ_q (m : ℕ) :
    (Nat.centralBinom (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
  have hnat : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m :=
    Nat.succ_mul_centralBinom_succ m
  have hq : ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
    exact_mod_cast hnat
  have hne : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  linarith

private lemma catalan_mul_eq_centralBinom (m : ℕ) :
    (m + 1) * catalan m = Nat.centralBinom m := by
  rw [catalan_eq_centralBinom_div]
  exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom m)

private lemma catalan_succ_q (m : ℕ) :
    (catalan (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 2) * (catalan m : ℚ) := by
  have h1 : ((m : ℚ) + 1) * (catalan m : ℚ) = (Nat.centralBinom m : ℚ) := by
    exact_mod_cast catalan_mul_eq_centralBinom m
  have h2 : ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) = (Nat.centralBinom (m + 1) : ℚ) := by
    have := catalan_mul_eq_centralBinom (m + 1)
    have : ((m + 1 + 1 : ℕ) : ℚ) * (catalan (m + 1) : ℚ) = (Nat.centralBinom (m + 1) : ℚ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  have hcb := centralBinom_succ_q m
  have hne1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hne2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have h3 : ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (catalan m : ℚ) := by
    rw [h2, hcb, ← h1]
    field_simp [hne1]
  field_simp [hne2]
  linarith

private lemma catalan_pos_q (m : ℕ) : 0 < (catalan m : ℚ) := by
  have h : 0 < catalan m := by
    by_contra h0
    push Not at h0
    have hz : catalan m = 0 := Nat.eq_zero_of_le_zero h0
    have := catalan_mul_eq_centralBinom m
    rw [hz, mul_zero] at this
    have := Nat.centralBinom_pos m
    omega
  exact_mod_cast h

private lemma catalan_le_succ_q (m : ℕ) : (catalan m : ℚ) ≤ (catalan (m + 1) : ℚ) := by
  rw [catalan_succ_q m]
  have hpos : 0 < (catalan m : ℚ) := catalan_pos_q m
  have hfrac : (1 : ℚ) ≤ 2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 2) := by
    rw [one_le_div (by positivity)]
    linarith
  nlinarith

private lemma catalan_mono_q {i j : ℕ} (h : i ≤ j) : (catalan i : ℚ) ≤ (catalan j : ℚ) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (catalan_le_succ_q _)

private lemma printedRec_diff (f : ℕ → ℚ) (n : ℕ) :
    let x : ℚ := n
    printedRec f n =
      (x * (x - 1) * (12 * x + 35)) * (f n - f (n - 1)) +
      (6 * (x - 2) * (x - 1) * (4 * x - 103)) * (f (n - 1) - f (n - 2)) +
      (4 * (9 * x ^ 3 - 365 * x ^ 2 + 1618 * x - 2025)) * (f (n - 2) - f (n - 3)) +
      (-8 * (198 * x ^ 3 - 2474 * x ^ 2 + 9176 * x - 10575)) * (f (n - 3) - f (n - 4)) +
      (-48 * (x - 4) * (7 * x ^ 2 - 97 * x + 225)) * (f (n - 4) - f (n - 5)) +
      (32 * (x - 5) * (2 * x - 9) * (93 * x - 268)) * (f (n - 5) - f (n - 6)) := by
  dsimp only
  unfold printedRec
  ring

private lemma reconstructedRec_diff (f : ℕ → ℚ) (n : ℕ) :
    let x : ℚ := n
    reconstructedRec f n =
      (2 * x * (x + 1) * (6 * x - 77)) * (f n - f (n - 1)) +
      (6 * x * (x - 1) * (4 * x + 63)) * (f (n - 1) - f (n - 2)) +
      (4 * (9 * x ^ 3 - 161 * x ^ 2 + 952 * x - 942)) * (f (n - 2) - f (n - 3)) +
      (-8 * (198 * x ^ 3 - 1604 * x ^ 2 + 4438 * x - 4257)) * (f (n - 3) - f (n - 4)) +
      (-48 * (x - 4) * (7 * x ^ 2 - 106 * x + 314)) * (f (n - 4) - f (n - 5)) +
      (32 * (x - 5) * (2 * x - 9) * (93 * x - 268)) * (f (n - 5) - f (n - 6)) := by
  dsimp only
  unfold reconstructedRec
  ring

private lemma diffRec_eq (f : ℕ → ℚ) (n : ℕ) :
    let x : ℚ := n
    printedRec f n - reconstructedRec f n =
      (x * (165 * x + 119)) * (f n - f (n - 1)) +
      (-12 * (x - 1) * (87 * x - 103)) * (f (n - 1) - f (n - 2)) +
      (-12 * (68 * x ^ 2 - 222 * x + 361)) * (f (n - 2) - f (n - 3)) +
      (16 * (435 * x ^ 2 - 2369 * x + 3159)) * (f (n - 3) - f (n - 4)) +
      (-48 * (x - 4) * (9 * x - 89)) * (f (n - 4) - f (n - 5)) := by
  dsimp only
  rw [printedRec_diff f n, reconstructedRec_diff f n]
  ring

private lemma halfSum_step_even (g : ℕ → ℚ) (k m : ℕ) (h : k = 2 * m + 1) :
    halfSum g k - halfSum g (k - 1) = g (2 * m + 1) - g m := by
  subst h
  simpa using halfSum_succ_even g m

private lemma halfSum_step_odd (g : ℕ → ℚ) (k m : ℕ) (h : k = 2 * m + 2) :
    halfSum g k - halfSum g (k - 1) = g (2 * m + 2) := by
  subst h
  simpa using halfSum_succ_odd g m

private lemma nat_ge_six_cases {n : ℕ} (hn : 6 ≤ n) :
    (∃ t : ℕ, n = 2 * t + 6) ∨ (∃ t : ℕ, n = 2 * t + 7) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · left; refine ⟨m - 3, ?_⟩; omega
  · right; refine ⟨m - 3, ?_⟩; omega

private lemma part_b (n : ℕ) (hn : 6 ≤ n) : printedRec b n = 0 := by
  let g : ℕ → ℚ := fun m => (Nat.centralBinom m : ℚ)
  rw [printedRec_diff b n, b_eq_halfSum]
  rcases nat_ge_six_cases hn with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hd0 : halfSum g (2 * t + 6) - halfSum g (2 * t + 5) = g (2 * t + 6) :=
      halfSum_step_odd g (2 * t + 6) (t + 2) (by omega)
    have hd1 : halfSum g (2 * t + 5) - halfSum g (2 * t + 4) = g (2 * t + 5) - g (t + 2) :=
      halfSum_step_even g (2 * t + 5) (t + 2) (by omega)
    have hd2 : halfSum g (2 * t + 4) - halfSum g (2 * t + 3) = g (2 * t + 4) :=
      halfSum_step_odd g (2 * t + 4) (t + 1) (by omega)
    have hd3 : halfSum g (2 * t + 3) - halfSum g (2 * t + 2) = g (2 * t + 3) - g (t + 1) :=
      halfSum_step_even g (2 * t + 3) (t + 1) (by omega)
    have hd4 : halfSum g (2 * t + 2) - halfSum g (2 * t + 1) = g (2 * t + 2) :=
      halfSum_step_odd g (2 * t + 2) t (by omega)
    have hd5 : halfSum g (2 * t + 1) - halfSum g (2 * t) = g (2 * t + 1) - g t :=
      halfSum_step_even g (2 * t + 1) t (by omega)
    have s1 : 2 * t + 6 - 1 = 2 * t + 5 := by omega
    have s2 : 2 * t + 6 - 2 = 2 * t + 4 := by omega
    have s3 : 2 * t + 6 - 3 = 2 * t + 3 := by omega
    have s4 : 2 * t + 6 - 4 = 2 * t + 2 := by omega
    have s5 : 2 * t + 6 - 5 = 2 * t + 1 := by omega
    have s6 : 2 * t + 6 - 6 = 2 * t := by omega
    rw [s1, s2, s3, s4, s5, s6, hd0, hd1, hd2, hd3, hd4, hd5]
    have ht1 := centralBinom_succ_q (2 * t + 1)
    have ht2 := centralBinom_succ_q (2 * t + 2)
    have ht3 := centralBinom_succ_q (2 * t + 3)
    have ht4 := centralBinom_succ_q (2 * t + 4)
    have ht5 := centralBinom_succ_q (2 * t + 5)
    have hb1 := centralBinom_succ_q t
    have hb2 := centralBinom_succ_q (t + 1)
    change _ = 0
    dsimp only [g]
    rw [ht5, ht4, ht3, ht2, ht1, hb2, hb1]
    push_cast
    field_simp
    ring
  · have hd0 : halfSum g (2 * t + 7) - halfSum g (2 * t + 6) = g (2 * t + 7) - g (t + 3) :=
      halfSum_step_even g (2 * t + 7) (t + 3) (by omega)
    have hd1 : halfSum g (2 * t + 6) - halfSum g (2 * t + 5) = g (2 * t + 6) :=
      halfSum_step_odd g (2 * t + 6) (t + 2) (by omega)
    have hd2 : halfSum g (2 * t + 5) - halfSum g (2 * t + 4) = g (2 * t + 5) - g (t + 2) :=
      halfSum_step_even g (2 * t + 5) (t + 2) (by omega)
    have hd3 : halfSum g (2 * t + 4) - halfSum g (2 * t + 3) = g (2 * t + 4) :=
      halfSum_step_odd g (2 * t + 4) (t + 1) (by omega)
    have hd4 : halfSum g (2 * t + 3) - halfSum g (2 * t + 2) = g (2 * t + 3) - g (t + 1) :=
      halfSum_step_even g (2 * t + 3) (t + 1) (by omega)
    have hd5 : halfSum g (2 * t + 2) - halfSum g (2 * t + 1) = g (2 * t + 2) :=
      halfSum_step_odd g (2 * t + 2) t (by omega)
    have s1 : 2 * t + 7 - 1 = 2 * t + 6 := by omega
    have s2 : 2 * t + 7 - 2 = 2 * t + 5 := by omega
    have s3 : 2 * t + 7 - 3 = 2 * t + 4 := by omega
    have s4 : 2 * t + 7 - 4 = 2 * t + 3 := by omega
    have s5 : 2 * t + 7 - 5 = 2 * t + 2 := by omega
    have s6 : 2 * t + 7 - 6 = 2 * t + 1 := by omega
    rw [s1, s2, s3, s4, s5, s6, hd0, hd1, hd2, hd3, hd4, hd5]
    have ht1 := centralBinom_succ_q (2 * t + 2)
    have ht2 := centralBinom_succ_q (2 * t + 3)
    have ht3 := centralBinom_succ_q (2 * t + 4)
    have ht4 := centralBinom_succ_q (2 * t + 5)
    have ht5 := centralBinom_succ_q (2 * t + 6)
    have hb1 := centralBinom_succ_q (t + 1)
    have hb2 := centralBinom_succ_q (t + 2)
    dsimp only [g]
    rw [ht5, ht4, ht3, ht2, ht1, hb2, hb1]
    push_cast
    field_simp
    ring

private lemma part_c (n : ℕ) (hn : 6 ≤ n) : reconstructedRec a n = 0 := by
  let g : ℕ → ℚ := fun m => (catalan m : ℚ)
  rw [reconstructedRec_diff a n, a_eq_halfSum]
  rcases nat_ge_six_cases hn with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hd0 : halfSum g (2 * t + 6) - halfSum g (2 * t + 5) = g (2 * t + 6) :=
      halfSum_step_odd g (2 * t + 6) (t + 2) (by omega)
    have hd1 : halfSum g (2 * t + 5) - halfSum g (2 * t + 4) = g (2 * t + 5) - g (t + 2) :=
      halfSum_step_even g (2 * t + 5) (t + 2) (by omega)
    have hd2 : halfSum g (2 * t + 4) - halfSum g (2 * t + 3) = g (2 * t + 4) :=
      halfSum_step_odd g (2 * t + 4) (t + 1) (by omega)
    have hd3 : halfSum g (2 * t + 3) - halfSum g (2 * t + 2) = g (2 * t + 3) - g (t + 1) :=
      halfSum_step_even g (2 * t + 3) (t + 1) (by omega)
    have hd4 : halfSum g (2 * t + 2) - halfSum g (2 * t + 1) = g (2 * t + 2) :=
      halfSum_step_odd g (2 * t + 2) t (by omega)
    have hd5 : halfSum g (2 * t + 1) - halfSum g (2 * t) = g (2 * t + 1) - g t :=
      halfSum_step_even g (2 * t + 1) t (by omega)
    have s1 : 2 * t + 6 - 1 = 2 * t + 5 := by omega
    have s2 : 2 * t + 6 - 2 = 2 * t + 4 := by omega
    have s3 : 2 * t + 6 - 3 = 2 * t + 3 := by omega
    have s4 : 2 * t + 6 - 4 = 2 * t + 2 := by omega
    have s5 : 2 * t + 6 - 5 = 2 * t + 1 := by omega
    have s6 : 2 * t + 6 - 6 = 2 * t := by omega
    rw [s1, s2, s3, s4, s5, s6, hd0, hd1, hd2, hd3, hd4, hd5]
    have ht1 := catalan_succ_q (2 * t + 1)
    have ht2 := catalan_succ_q (2 * t + 2)
    have ht3 := catalan_succ_q (2 * t + 3)
    have ht4 := catalan_succ_q (2 * t + 4)
    have ht5 := catalan_succ_q (2 * t + 5)
    have hb1 := catalan_succ_q t
    have hb2 := catalan_succ_q (t + 1)
    dsimp only [g]
    rw [ht5, ht4, ht3, ht2, ht1, hb2, hb1]
    push_cast
    field_simp
    ring
  · have hd0 : halfSum g (2 * t + 7) - halfSum g (2 * t + 6) = g (2 * t + 7) - g (t + 3) :=
      halfSum_step_even g (2 * t + 7) (t + 3) (by omega)
    have hd1 : halfSum g (2 * t + 6) - halfSum g (2 * t + 5) = g (2 * t + 6) :=
      halfSum_step_odd g (2 * t + 6) (t + 2) (by omega)
    have hd2 : halfSum g (2 * t + 5) - halfSum g (2 * t + 4) = g (2 * t + 5) - g (t + 2) :=
      halfSum_step_even g (2 * t + 5) (t + 2) (by omega)
    have hd3 : halfSum g (2 * t + 4) - halfSum g (2 * t + 3) = g (2 * t + 4) :=
      halfSum_step_odd g (2 * t + 4) (t + 1) (by omega)
    have hd4 : halfSum g (2 * t + 3) - halfSum g (2 * t + 2) = g (2 * t + 3) - g (t + 1) :=
      halfSum_step_even g (2 * t + 3) (t + 1) (by omega)
    have hd5 : halfSum g (2 * t + 2) - halfSum g (2 * t + 1) = g (2 * t + 2) :=
      halfSum_step_odd g (2 * t + 2) t (by omega)
    have s1 : 2 * t + 7 - 1 = 2 * t + 6 := by omega
    have s2 : 2 * t + 7 - 2 = 2 * t + 5 := by omega
    have s3 : 2 * t + 7 - 3 = 2 * t + 4 := by omega
    have s4 : 2 * t + 7 - 4 = 2 * t + 3 := by omega
    have s5 : 2 * t + 7 - 5 = 2 * t + 2 := by omega
    have s6 : 2 * t + 7 - 6 = 2 * t + 1 := by omega
    rw [s1, s2, s3, s4, s5, s6, hd0, hd1, hd2, hd3, hd4, hd5]
    have ht1 := catalan_succ_q (2 * t + 2)
    have ht2 := catalan_succ_q (2 * t + 3)
    have ht3 := catalan_succ_q (2 * t + 4)
    have ht4 := catalan_succ_q (2 * t + 5)
    have ht5 := catalan_succ_q (2 * t + 6)
    have hb1 := catalan_succ_q (t + 1)
    have hb2 := catalan_succ_q (t + 2)
    dsimp only [g]
    rw [ht5, ht4, ht3, ht2, ht1, hb2, hb1]
    push_cast
    field_simp
    ring

private lemma part_a (n : ℕ) (hn : 6 ≤ n) : printedRec a n < 0 := by
  have hsub : printedRec a n = printedRec a n - reconstructedRec a n := by
    rw [part_c n hn, sub_zero]
  rw [hsub]
  let g : ℕ → ℚ := fun m => (catalan m : ℚ)
  rw [diffRec_eq a n, a_eq_halfSum]
  rcases nat_ge_six_cases hn with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hd0 : halfSum g (2 * t + 6) - halfSum g (2 * t + 5) = g (2 * t + 6) :=
      halfSum_step_odd g (2 * t + 6) (t + 2) (by omega)
    have hd1 : halfSum g (2 * t + 5) - halfSum g (2 * t + 4) = g (2 * t + 5) - g (t + 2) :=
      halfSum_step_even g (2 * t + 5) (t + 2) (by omega)
    have hd2 : halfSum g (2 * t + 4) - halfSum g (2 * t + 3) = g (2 * t + 4) :=
      halfSum_step_odd g (2 * t + 4) (t + 1) (by omega)
    have hd3 : halfSum g (2 * t + 3) - halfSum g (2 * t + 2) = g (2 * t + 3) - g (t + 1) :=
      halfSum_step_even g (2 * t + 3) (t + 1) (by omega)
    have hd4 : halfSum g (2 * t + 2) - halfSum g (2 * t + 1) = g (2 * t + 2) :=
      halfSum_step_odd g (2 * t + 2) t (by omega)
    have s1 : 2 * t + 6 - 1 = 2 * t + 5 := by omega
    have s2 : 2 * t + 6 - 2 = 2 * t + 4 := by omega
    have s3 : 2 * t + 6 - 3 = 2 * t + 3 := by omega
    have s4 : 2 * t + 6 - 4 = 2 * t + 2 := by omega
    have s5 : 2 * t + 6 - 5 = 2 * t + 1 := by omega
    rw [s1, s2, s3, s4, s5, hd0, hd1, hd2, hd3, hd4]
    have ht1 := catalan_succ_q (2 * t + 2)
    have ht2 := catalan_succ_q (2 * t + 3)
    have ht3 := catalan_succ_q (2 * t + 4)
    have ht4 := catalan_succ_q (2 * t + 5)
    have hb1 := catalan_succ_q (t + 1)
    have hgt : 0 < (catalan (2 * t + 2) : ℚ) := catalan_pos_q (2 * t + 2)
    have hgb : 0 < (catalan (t + 1) : ℚ) := catalan_pos_q (t + 1)
    dsimp only [g]
    rw [ht4, ht3, ht2, ht1, hb1]
    push_cast
    let x : ℚ := t
    have hx : 0 ≤ x := by positivity
    have hrew :
        (2 * x + 6) * (165 * (2 * x + 6) + 119) *
          (2 * (2 * (2 * x + 5) + 1) / (2 * x + 5 + 2) *
            (2 * (2 * (2 * x + 4) + 1) / (2 * x + 4 + 2) *
              (2 * (2 * (2 * x + 3) + 1) / (2 * x + 3 + 2) *
                (2 * (2 * (2 * x + 2) + 1) / (2 * x + 2 + 2) * (catalan (2 * t + 2) : ℚ))))) +
        -12 * (2 * x + 6 - 1) * (87 * (2 * x + 6) - 103) *
          (2 * (2 * (2 * x + 4) + 1) / (2 * x + 4 + 2) *
            (2 * (2 * (2 * x + 3) + 1) / (2 * x + 3 + 2) *
              (2 * (2 * (2 * x + 2) + 1) / (2 * x + 2 + 2) * (catalan (2 * t + 2) : ℚ))) -
            2 * (2 * (x + 1) + 1) / (x + 1 + 2) * (catalan (t + 1) : ℚ)) +
        -12 * (68 * (2 * x + 6) ^ 2 - 222 * (2 * x + 6) + 361) *
          (2 * (2 * (2 * x + 3) + 1) / (2 * x + 3 + 2) *
            (2 * (2 * (2 * x + 2) + 1) / (2 * x + 2 + 2) * (catalan (2 * t + 2) : ℚ))) +
        16 * (435 * (2 * x + 6) ^ 2 - 2369 * (2 * x + 6) + 3159) *
          (2 * (2 * (2 * x + 2) + 1) / (2 * x + 2 + 2) * (catalan (2 * t + 2) : ℚ) -
            (catalan (t + 1) : ℚ)) +
        -48 * (2 * x + 6 - 4) * (9 * (2 * x + 6) - 89) * (catalan (2 * t + 2) : ℚ) =
        -(24 * (6816 * x ^ 6 + 76528 * x ^ 5 + 342760 * x ^ 4 + 794172 * x ^ 3 +
            1026852 * x ^ 2 + 722398 * x + 221235)) /
          ((x + 2) * (x + 3) * (2 * x + 5) * (2 * x + 7)) * (catalan (2 * t + 2) : ℚ) +
        -(8 * (1392 * x ^ 3 + 8464 * x ^ 2 + 15480 * x + 8775)) /
          (x + 3) * (catalan (t + 1) : ℚ) := by
      field_simp
      ring
    rw [show (t : ℚ) = x from rfl]
    rw [hrew]
    have hp1 : 0 < (24 * (6816 * x ^ 6 + 76528 * x ^ 5 + 342760 * x ^ 4 + 794172 * x ^ 3 +
        1026852 * x ^ 2 + 722398 * x + 221235)) /
        ((x + 2) * (x + 3) * (2 * x + 5) * (2 * x + 7)) * (catalan (2 * t + 2) : ℚ) := by
      positivity
    have hp2 : 0 < (8 * (1392 * x ^ 3 + 8464 * x ^ 2 + 15480 * x + 8775)) /
        (x + 3) * (catalan (t + 1) : ℚ) := by
      positivity
    rw [neg_div, neg_div, neg_mul, neg_mul]
    linarith
  · have hd0 : halfSum g (2 * t + 7) - halfSum g (2 * t + 6) = g (2 * t + 7) - g (t + 3) :=
      halfSum_step_even g (2 * t + 7) (t + 3) (by omega)
    have hd1 : halfSum g (2 * t + 6) - halfSum g (2 * t + 5) = g (2 * t + 6) :=
      halfSum_step_odd g (2 * t + 6) (t + 2) (by omega)
    have hd2 : halfSum g (2 * t + 5) - halfSum g (2 * t + 4) = g (2 * t + 5) - g (t + 2) :=
      halfSum_step_even g (2 * t + 5) (t + 2) (by omega)
    have hd3 : halfSum g (2 * t + 4) - halfSum g (2 * t + 3) = g (2 * t + 4) :=
      halfSum_step_odd g (2 * t + 4) (t + 1) (by omega)
    have hd4 : halfSum g (2 * t + 3) - halfSum g (2 * t + 2) = g (2 * t + 3) - g (t + 1) :=
      halfSum_step_even g (2 * t + 3) (t + 1) (by omega)
    have s1 : 2 * t + 7 - 1 = 2 * t + 6 := by omega
    have s2 : 2 * t + 7 - 2 = 2 * t + 5 := by omega
    have s3 : 2 * t + 7 - 3 = 2 * t + 4 := by omega
    have s4 : 2 * t + 7 - 4 = 2 * t + 3 := by omega
    have s5 : 2 * t + 7 - 5 = 2 * t + 2 := by omega
    rw [s1, s2, s3, s4, s5, hd0, hd1, hd2, hd3, hd4]
    have ht1 := catalan_succ_q (2 * t + 3)
    have ht2 := catalan_succ_q (2 * t + 4)
    have ht3 := catalan_succ_q (2 * t + 5)
    have ht4 := catalan_succ_q (2 * t + 6)
    have hb1 := catalan_succ_q (t + 1)
    have hb2 := catalan_succ_q (t + 2)
    have hgt : 0 < (catalan (2 * t + 3) : ℚ) := catalan_pos_q (2 * t + 3)
    have hgb : 0 < (catalan (t + 1) : ℚ) := catalan_pos_q (t + 1)
    have hmono : (catalan (t + 1) : ℚ) ≤ (catalan (2 * t + 3) : ℚ) := catalan_mono_q (by omega)
    dsimp only [g]
    rw [ht4, ht3, ht2, ht1, hb2, hb1]
    push_cast
    let x : ℚ := t
    have hx : 0 ≤ x := by positivity
    let D : ℚ := (x + 3) * (x + 4) * (2 * x + 5) * (2 * x + 7)
    have hD : 0 < D := by positivity
    let num_bot : ℚ := 8 * (2 * x + 3) * (264 * x ^ 3 + 1736 * x ^ 2 + 3078 * x + 1501) * (2 * x + 5) * (2 * x + 7)
    let num_diff : ℚ := 146688 * x ^ 6 + 2089600 * x ^ 5 + 12101184 * x ^ 4 +
      36745888 * x ^ 3 + 62347872 * x ^ 2 + 56704192 * x + 21835296
    have hnb_pos : 0 < num_bot := by positivity
    have hnd_pos : 0 < num_diff := by positivity
    have hrew :
        (2 * x + 7) * (165 * (2 * x + 7) + 119) *
          (2 * (2 * (2 * x + 6) + 1) / (2 * x + 6 + 2) *
            (2 * (2 * (2 * x + 5) + 1) / (2 * x + 5 + 2) *
              (2 * (2 * (2 * x + 4) + 1) / (2 * x + 4 + 2) *
                (2 * (2 * (2 * x + 3) + 1) / (2 * x + 3 + 2) * (catalan (2 * t + 3) : ℚ)))) -
            2 * (2 * (x + 2) + 1) / (x + 2 + 2) *
              (2 * (2 * (x + 1) + 1) / (x + 1 + 2) * (catalan (t + 1) : ℚ))) +
        -12 * (2 * x + 7 - 1) * (87 * (2 * x + 7) - 103) *
          (2 * (2 * (2 * x + 5) + 1) / (2 * x + 5 + 2) *
            (2 * (2 * (2 * x + 4) + 1) / (2 * x + 4 + 2) *
              (2 * (2 * (2 * x + 3) + 1) / (2 * x + 3 + 2) * (catalan (2 * t + 3) : ℚ)))) +
        -12 * (68 * (2 * x + 7) ^ 2 - 222 * (2 * x + 7) + 361) *
          (2 * (2 * (2 * x + 4) + 1) / (2 * x + 4 + 2) *
            (2 * (2 * (2 * x + 3) + 1) / (2 * x + 3 + 2) * (catalan (2 * t + 3) : ℚ)) -
            2 * (2 * (x + 1) + 1) / (x + 1 + 2) * (catalan (t + 1) : ℚ)) +
        16 * (435 * (2 * x + 7) ^ 2 - 2369 * (2 * x + 7) + 3159) *
          (2 * (2 * (2 * x + 3) + 1) / (2 * x + 3 + 2) * (catalan (2 * t + 3) : ℚ)) +
        -48 * (2 * x + 7 - 4) * (9 * (2 * x + 7) - 89) *
          ((catalan (2 * t + 3) : ℚ) - (catalan (t + 1) : ℚ)) =
        (-(num_diff + num_bot) * (catalan (2 * t + 3) : ℚ) + num_bot * (catalan (t + 1) : ℚ)) / D := by
      dsimp only [D, num_bot, num_diff]
      field_simp
      ring
    rw [show (t : ℚ) = x from rfl]
    rw [hrew]
    refine div_neg_of_neg_of_pos ?_ hD
    have hmul : num_bot * (catalan (t + 1) : ℚ) ≤ num_bot * (catalan (2 * t + 3) : ℚ) :=
      mul_le_mul_of_nonneg_left hmono hnb_pos.le
    have hneg : 0 < num_diff * (catalan (2 * t + 3) : ℚ) := mul_pos hnd_pos hgt
    linarith

end OMA_oeis_a129366_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a129366_c3.main := by
  exact ⟨OMA_oeis_a129366_c3.part_a, OMA_oeis_a129366_c3.part_b, OMA_oeis_a129366_c3.part_c⟩
