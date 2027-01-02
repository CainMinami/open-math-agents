import OMAStatements.S_oeis_a327138_c2

open Real OMA.S_oeis_a327138_c2

private lemma diff (x : ℝ) :
    cos x - cos (x + 2) = sin (x + 1) * (2 * sin 1) := by
  rw [cos_sub_cos, show (x + (x + 2)) / 2 = x + 1 by ring,
    show (x - (x + 2)) / 2 = -1 by ring, sin_neg]
  ring

private lemma signs (k : ℕ) :
    valley k ↔ 0 < k ∧ 0 < sin (2 * (k : ℝ) + 1) ∧ sin (2 * k + 3) < 0 := by
  have h : 0 < 2 * sin 1 :=
    mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_d2]))
  have negRight (x : ℝ) : x * (2 * sin 1) < 0 ↔ x < 0 := by
    constructor
    · intro hx
      by_contra! e
      exact (not_lt_of_ge (mul_nonneg e h.le)) hx
    · intro hx
      exact mul_neg_of_neg_of_pos hx h
  unfold valley
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨u,v⟩
  · change cos (2 * (k : ℝ) + 2) < cos (2 * k) at u
    rw [← sub_pos, diff, mul_pos_iff_of_pos_right h] at u
    rw [show 2 * (k : ℝ) + 4 = 2 * k + 2 + 2 by ring, ← sub_neg, diff,
      show 2 * (k : ℝ) + 2 + 1 = 2 * k + 3 by ring, negRight] at v
    exact ⟨u,v⟩
  · constructor
    · rw [gt_iff_lt, ← sub_pos, diff, mul_pos_iff_of_pos_right h]
      exact u
    · rw [show 2 * (k : ℝ) + 4 = 2 * k + 2 + 2 by ring, ← sub_neg, diff,
        show 2 * (k : ℝ) + 2 + 1 = 2 * k + 3 by ring, negRight]
      exact v

private noncomputable def point (i : ℕ) : ℝ := i * π + π / 2 - 1 / 2

private lemma base (i : ℕ) : 1 ≤ point i := by
  unfold point
  linarith [pi_gt_d2, show 0 ≤ (i : ℝ) * π by positivity]

private lemma entry (i k : ℕ) :
    ⌊point i⌋₊ = k ↔ 2 * (k : ℝ) + 1 < 2 * i * π + π ∧
      2 * i * π + π < 2 * k + 3 := by
  rw [Nat.floor_eq_iff (by linarith [base i] : 0 ≤ point i)]
  have hn := (irrational_pi.natCast_mul (show 2 * i + 1 ≠ 0 by omega)).ne_int
    (2 * (k : ℤ) + 1)
  push_cast at hn
  unfold point
  constructor
  · rintro ⟨h,g⟩
    exact ⟨lt_of_le_of_ne (by linarith) (by intro e; apply hn; linarith), by linarith⟩
  · rintro ⟨h,g⟩
    constructor <;> linarith

private lemma shift (x : ℝ) (i : ℕ) :
    sin (x - 2 * i * π) = sin x := by
  convert (sin_add_nat_mul_two_pi (x - 2 * i * π) i).symm using 2; ring

private lemma enumeration (k : ℕ) : valley k ↔ ∃ i, ⌊point i⌋₊ = k := by
  rw [signs]
  constructor
  · rintro ⟨_, h, g⟩
    let x : ℝ := 2 * k + 1
    let i := ⌊x / (2 * π)⌋₊
    have hp : 0 < 2 * π := by positivity
    have lo : (i : ℝ) * (2 * π) ≤ x :=
      (le_div_iff₀ hp).mp (Nat.floor_le (by unfold x; positivity))
    have hi : x < ((i : ℝ) + 1) * (2 * π) :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    unfold x at lo hi
    refine ⟨i, (entry i k).mpr ⟨?_, ?_⟩⟩
    · by_contra! e
      rw [← shift _ i, ← sin_pi_sub] at h
      exact (not_lt_of_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))) h
    · by_contra! e
      rw [← shift _ i] at g
      exact (not_lt_of_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) g
  · rintro ⟨i, rfl⟩
    have ⟨h,g⟩ := (entry i ⌊point i⌋₊).mp rfl
    refine ⟨Nat.floor_pos.mpr (base i), ?_, ?_⟩
    · rw [← shift _ i]
      apply sin_pos_of_pos_of_lt_pi <;> linarith [pi_gt_d2]
    · rw [← shift _ i, ← sin_pi_sub]
      apply sin_neg_of_neg_of_neg_pi_lt <;> linarith [pi_gt_d2]

theorem OMA.solution : type_of% @OMA.S_oeis_a327138_c2.main := by
  refine ⟨fun i => ⌊point i⌋₊, strictMono_nat_of_lt_succ ?_, enumeration, ?_⟩
  · intro i
    have h := Nat.floor_le (show 0 ≤ point i by linarith [base i])
    have g := Nat.lt_floor_add_one (point (i+1))
    change ⌊point i⌋₊ < ⌊point (i+1)⌋₊
    apply Nat.cast_lt (α := ℝ) |>.mp
    unfold point at *
    push_cast at *
    linarith [pi_gt_d2]
  · intro i
    have ⟨h,g⟩ := (entry i ⌊point i⌋₊).mp rfl
    constructor <;> linarith [pi_gt_d2, pi_lt_d2]
