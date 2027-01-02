import OMAStatements.S_oeis_a255162_c2
open OMA.S_oeis_a255162_c2 PowerSeries

private lemma rootSq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma existsNested : ∃ s r, Nested s r := by
  let q := 4 * Real.sqrt 3 - 6
  have hp : 0 < q := by
    unfold q
    nlinarith [rootSq, Real.sqrt_nonneg 3]
  have h : (2 + Real.sqrt 3) * q = 2 * Real.sqrt 3 := by
    unfold q
    nlinarith [rootSq]
  refine ⟨fun n => 4 * q ^ n, fun n => (2 + Real.sqrt 3) * q ^ n,
    by simp, fun n => ⟨by positivity, by positivity, by ring, ?_⟩⟩
  dsimp only
  rw [pow_succ' q n, ← mul_assoc, h]
  linear_combination 4 * (q ^ n) ^ 2 * rootSq

private lemma step (s r : ℕ → ℝ) (H : Nested s r) (n : ℕ) :
    r (n+1) = (4 * Real.sqrt 3 - 6) * r n := by
  obtain ⟨hs, _, he, ht⟩ := H.2 n
  have ha : r (n+1) = s n * Real.sqrt 3 / 2 := by
    have e : r (n+1)^2 = (s n * Real.sqrt 3 / 2)^2 := by
      linear_combination ht - (s n)^2 / 4 * rootSq
    nlinarith [(H.2 (n+1)).2.1, show 0 < s n * Real.sqrt 3 / 2 by positivity]
  rw [ha]
  linear_combination -(4 * Real.sqrt 3 - 6) / 4 * he - s n * rootSq

private lemma uniqueParts (u v a b : ℤ)
    (h : (u : ℝ) + v * Real.sqrt 3 = a + b * Real.sqrt 3) : u = a ∧ v = b := by
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  have hv : v = b := by
    by_contra hn
    apply hi
    refine ⟨((a : ℚ) - u) / (v - b), ?_⟩
    push_cast
    apply (div_eq_iff (sub_ne_zero.mpr (show (v : ℝ) ≠ b by exact_mod_cast hn))).2
    linarith
  subst v
  exact ⟨by exact_mod_cast (add_right_cancel h), rfl⟩

private lemma generating (a : ℕ → ℤ) (h0 : a 0 = 2) (h1 : a 1 = 0)
    (hr : ∀ n, a (n+2) = -12 * a (n+1) + 12 * a n) :
    PowerSeries.mk (fun n => (a n : ℚ)) * (12 * X ^ 2 - 12 * X - 1) =
      -2 * (12 * X + 1) := by
  let f := PowerSeries.mk (fun n => (a n : ℚ))
  suffices h : C (12 : ℚ) * (f * X ^ 2) - C (12 : ℚ) * (f * X ^ 1) - f =
      -(C (24 : ℚ) * X + C (2 : ℚ) * 1) by
    simp only [map_ofNat] at h
    change f * _ = _
    linear_combination h
  ext n
  simp only [map_sub, map_neg, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X,
    coeff_one, f, coeff_mk]
  match n with
  | 0 => norm_num [h0]
  | 1 => norm_num [h0,h1]
  | n+2 =>
    simp [hr n, show 2 ≤ n + 2 by omega]
    <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a255162_c2.main := by
  refine ⟨existsNested, ?_⟩
  intro s r H
  have h0 : r 0 = 2 + Real.sqrt 3 := by
    have e := (H.2 0).2.2.1
    rw [H.1] at e
    linarith
  have parts : ∀ n, ∃ a b : ℤ, r n = (a : ℝ) + b * Real.sqrt 3 := by
    intro n
    induction n with
    | zero => exact ⟨2, 1, by simpa using h0⟩
    | succ n ih =>
      obtain ⟨a,b,e⟩ := ih
      refine ⟨12*b - 6*a, 4*a - 6*b, ?_⟩
      rw [step s r H n, e]
      push_cast
      linear_combination 4 * (b : ℝ) * rootSq
  choose a b hab using parts
  have eqParts (n : ℕ) (u v : ℤ) (e : r n = (u : ℝ) + v * Real.sqrt 3) :=
    uniqueParts u v (a n) (b n) (e.symm.trans (hab n))
  have recA (n : ℕ) : a (n+2) = -12 * a (n+1) + 12 * a n := by
    have e : r (n+2) = -12 * r (n+1) + 12 * r n := by
      rw [step s r H (n+1), step s r H n]
      linear_combination 16 * r n * rootSq
    rw [hab (n+1), hab n] at e
    exact (eqParts (n+2) (-12 * a (n+1) + 12 * a n) (-12 * b (n+1) + 12 * b n)
      (by rw [e]; push_cast; ring)).1.symm
  refine ⟨a,b, ?_, recA, ?_⟩
  · intro n u v
    exact ⟨eqParts n u v, by rintro ⟨rfl,rfl⟩; exact hab n⟩
  · refine generating a ?_ ?_ recA
    · exact (eqParts 0 2 1 (by simpa using h0)).1.symm
    · exact (eqParts 1 0 2 (by rw [step s r H 0, h0]; push_cast; nlinarith [rootSq])).1.symm
