import FormalConjectures.ErdosProblems.«264»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @philipsaint)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos264.erdos_264.variants.example.lean

/-!
Shorter proof with the same integers as in the accepted proof, here defined by the recursion
`Z (n + 1) = X n * Z n - r.den * P n` with `X n = 2 ^ 2 ^ n + b n` and `P n = ∏ k < n, X k`, so that `Z n = r.den * P n * t n` for the tail
`t n` of the series.

What is different: only the bound `|Z n| ≤ 4 * r.den * (1 + B) ^ n` is needed (`k`), which is far below `y n = 2 ^ 2 ^ n`, and no limits or
products of the `y n` are computed. Two steps of the recursion, read modulo `y n`, give two integers that are divisible by
`y n` and smaller than `y n`, so both are zero (`w'`, `v`). This gives `Z (n + 1) = Z n` and `Z n * (1 - 2 * b n) = 0`, hence `P n = 0`,
a contradiction.
-/

open Finset

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @Erdos264.erdos_264.variants.example := by
  intro b ⟨u, hu⟩ ⟨l, hl⟩ x _ ⟨r, s⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ n, |b n| ≤ B := ⟨(max u (-l)).toNat, fun n => by
    have := hu ⟨n, rfl⟩
    have := hl ⟨n, rfl⟩
    exact abs_le.2 ⟨by omega, by omega⟩⟩
  obtain ⟨y, w⟩ : ∃ y : ℕ → ℤ, ∀ n, y n = 2 ^ 2 ^ n := ⟨_, fun _ => rfl⟩
  let X n := y n + b n
  let P n := ∏ k ∈ range n, X k
  let t n := ∑' k, (1 : ℝ) / X (k + n)
  have X0 n : X n ≠ 0 := fun h => x ⟨n, by simpa [X, w] using h⟩
  have y0 n : 1 ≤ y n := w n ▸ one_le_pow₀ one_le_two
  have y1 n k : y n * 2 ^ k ≤ y (k + n) := by
    simp only [w, ← pow_add]
    gcongr
    · norm_num
    · rw [pow_add]
      nlinarith [Nat.lt_two_pow_self (n := k), Nat.one_le_two_pow (n := n)]
  have p n : |P n| ≤ (1 + B) ^ n * y n := by
    induction n with
    | zero => simp [P, w]
    | succ n i =>
      have a : |X n| ≤ (1 + B) * y n := by
        have := abs_le.1 (hB n)
        exact abs_le.2 ⟨by nlinarith [y0 n], by nlinarith [y0 n]⟩
      have : 0 ≤ y n := by linarith [y0 n]
      calc |P (n + 1)| = |P n| * |X n| := by rw [← abs_mul, ← prod_range_succ]
        _ ≤ (1 + B) ^ n * y n * ((1 + B) * y n) := by gcongr
        _ = _ := by simp only [w]; ring
  have T n (h : 2 * B ≤ y n) : Summable (fun k => (1 : ℝ) / X (k + n)) ∧ |t n| ≤ 4 / y n := by
    have j k : ‖(1 : ℝ) / X (k + n)‖ ≤ 2 / y n * (1 / 2) ^ k := by
      have a : y n * 2 ^ k ≤ 2 * |X (k + n)| := by
        have := y1 n k
        have := y1 n 0
        have := abs_le.1 (hB (k + n))
        have := le_abs_self (X (k + n))
        have : y n ≤ y n * 2 ^ k := le_mul_of_one_le_right (by linarith [y0 n]) (one_le_pow₀ one_le_two)
        simp only [X] at *
        linarith
      have a : (y n * 2 ^ k : ℝ) ≤ 2 * |(X (k + n) : ℝ)| := by exact_mod_cast a
      have c : (0 : ℝ) < y n := by exact_mod_cast y0 n
      rw [norm_div, norm_one, Real.norm_eq_abs, one_div_pow, div_mul_div_comm, mul_one,
        div_le_div_iff₀ (by exact_mod_cast abs_pos.2 (X0 _)) (by positivity)]
      linarith
    exact ⟨.of_norm_bounded (summable_geometric_two.mul_left _) j,
      (tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) j).trans_eq (by ring)⟩
  have Y n (h : 2 * B ≤ n) : 2 * B ≤ y n := by
    have := y1 n 0
    have : n < 2 ^ 2 ^ n := Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
    rw [w]
    exact_mod_cast h.trans this.le
  obtain ⟨Z, Z0, z⟩ : ∃ Z : ℕ → ℤ, Z 0 = r.num ∧ ∀ n, Z (n + 1) = X n * Z n - r.den * P n :=
    ⟨Nat.rec r.num fun n z => X n * z - r.den * P n, rfl, fun _ => rfl⟩
  have S := (summable_nat_add_iff (f := fun n => (1 : ℝ) / X n) _).1 (T _ (Y _ le_rfl)).1
  have c (n : ℕ) : (Z n : ℝ) = r.den * P n * t n := by
    induction n with
    | zero =>
      have : t 0 = r := by simp [t, X, w, s]
      have := Rat.den_mul_eq_num r
      simp only [‹t 0 = r›, Z0, P, range_zero, prod_empty, Int.cast_one, mul_one]
      exact_mod_cast this.symm
    | succ n i =>
      have a : t n = 1 / X n + t (n + 1) := by
        have := ((summable_nat_add_iff n).2 S).tsum_eq_zero_add
        simpa only [zero_add, add_right_comm _ 1, add_assoc] using this
      have := X0 n
      have e : P (n + 1) = P n * X n := prod_range_succ ..
      rw [z, e]
      push_cast
      rw [i, a]
      field_simp
      ring
  have k n (h : 2 * B ≤ n) : |Z n| ≤ 4 * r.den * (1 + B) ^ n := by
    have a : (0 : ℝ) < y n := by exact_mod_cast y0 n
    have b : |(P n : ℝ)| ≤ (1 + B) ^ n * y n := by exact_mod_cast p n
    have : |(Z n : ℝ)| ≤ 4 * r.den * (1 + B) ^ n := calc
      _ = r.den * |(P n : ℝ)| * |t n| := by rw [c, abs_mul, abs_mul, Nat.abs_cast]
      _ ≤ r.den * ((1 + B) ^ n * y n) * (4 / y n) := by gcongr; exact (T n (Y n h)).2
      _ = _ := by field_simp
    exact_mod_cast this
  have a : ∀ n ≥ 9, n + n * (n + 4) ≤ 2 ^ n := fun n h => by
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n h i => rw [pow_succ]; nlinarith
  obtain ⟨n, h⟩ : ∃ n, n = 8 * r.den + 2 * (1 + B) + 9 := ⟨_, rfl⟩
  have L : 8 * r.den * (1 + B) ^ (n + 4) < y n := by
    have : 8 * r.den * (1 + B) ^ (n + 4) < 2 ^ 2 ^ n := calc
      _ < 2 ^ (8 * r.den) * (2 ^ (1 + B)) ^ (n + 4) := by
        gcongr
        · exact Nat.lt_two_pow_self
        · exact Nat.lt_two_pow_self
      _ = 2 ^ (8 * r.den + (1 + B) * (n + 4)) := by rw [← pow_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [a n (by omega)])
    rw [w]
    exact_mod_cast this
  let M : ℤ := 4 * r.den * (1 + B) ^ (n + 2)
  have m j (h : j ≤ 2) : |Z (n + j)| ≤ M := (k _ (by omega)).trans (by
    simp only [M]
    gcongr
    omega)
  have q {a c A : ℤ} (h : |a| ≤ A) (i : |c| ≤ M) : |a * c| ≤ A * M :=
    (abs_mul a c).trans_le (mul_le_mul h i (abs_nonneg _) ((abs_nonneg _).trans h))
  have m0 := m 0 (by omega)
  have m1 := m 1 (by omega)
  have m2 := m 2 (by omega)
  have b0 := hB n
  have b1 := hB (n + 1)
  have L : 2 * (1 + B) ^ 2 * M < y n := lt_of_eq_of_lt (by simp only [M]; ring) L
  have e : y (n + 1) = y n ^ 2 := by simp only [w]; ring
  have f := z (n + 1)
  rw [show P (n + 1) = P n * X n from prod_range_succ ..] at f
  have g := z n
  simp only [X, e] at f g
  have q0 := abs_le.1 (q b0 m0)
  have q1 := abs_le.1 (q b0 m1)
  have q2 := abs_le.1 (q b1 m1)
  have q3 := abs_le.1 (q ((abs_mul _ _).trans_le (mul_le_mul b0 b0 (abs_nonneg _) (by positivity))) m0)
  rw [abs_le] at m0 m1 m2
  simp only [add_zero] at *
  have N : 0 ≤ B * M := by positivity
  have w' := Int.eq_zero_of_abs_lt_dvd (m := y n)
    (x := (b (n + 1) + b n) * Z (n + 1) - b n * b n * Z n - Z (n + 2))
    ⟨-(y n * (Z (n + 1) - Z n) + Z (n + 1) - 2 * b n * Z n), by linear_combination -f + (y n + b n) * g⟩
    (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
  have V : Z (n + 1) - 2 * (b n * Z n) = y n * (Z n - Z (n + 1)) := by
    refine mul_left_cancel₀ (by linarith [y0 n] : y n ≠ 0) ?_
    linear_combination -f + (y n + b n) * g - w'
  have v := Int.eq_zero_of_abs_lt_dvd ⟨_, V⟩ (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
  have o := sub_eq_zero.1 ((mul_eq_zero.1 (V.symm.trans v)).resolve_left (by linarith [y0 n]))
  have : Z n * (1 - 2 * b n) = 0 := by rw [← o] at v; linarith
  have o' := (mul_eq_zero.1 this).resolve_right (by omega)
  rw [← o, o'] at g
  have : r.den * P n = 0 := by linarith
  simp [P, prod_eq_zero_iff, X0] at this
