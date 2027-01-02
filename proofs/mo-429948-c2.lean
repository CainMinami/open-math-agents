import OMAStatements.S_mo_429948_c2

namespace OMA.S_mo_429948_c2

private lemma decimalScale (i : ℕ) :
    ∃ k : ℕ, 2 ^ (i + 2) ≤ (10 : ℕ) ^ k ∧ 10 ^ k < 10 * 2 ^ (i + 2) := by
  have h : 1 ≤ (2 : ℕ) ^ (i + 2) - 1 := by
    rw [pow_add]
    have : 0 < (2 : ℕ) ^ i := by positivity
    norm_num
    omega
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near h (show 1 < (10 : ℕ) by decide)
  refine ⟨j + 1, by omega, ?_⟩
  rw [pow_succ]
  omega

private lemma nearFloors {a b : ℝ} (h : |a - b| < 1) :
    |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  have ht : |⌊a⌋ - ⌊b⌋| < 2 := by
    have hr : |(⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)| < 2 := by
      rw [abs_lt] at h ⊢
      constructor <;> linarith [Int.floor_le a, Int.floor_le b,
        Int.lt_floor_add_one a, Int.lt_floor_add_one b]
    exact_mod_cast hr
  omega

private lemma ofNearFloors {a b : ℝ} (h : |⌊a⌋ - ⌊b⌋| ≤ 1) :
    |a - b| < 2 := by
  have hr : |(⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)| ≤ 1 := by exact_mod_cast h
  rw [abs_le] at hr
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le a, Int.floor_le b,
    Int.lt_floor_add_one a, Int.lt_floor_add_one b]

private lemma intervalTest (x y : ℝ) (i n : ℕ) :
    x ∈ Set.Ioo (y - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
      (y + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1))) ↔
    (2 ^ (i + 2) * |x - y|) * ((n : ℝ) + 1) < 1 := by
  rw [mul_assoc, mul_left_comm, ← lt_div_iff₀ (by positivity), abs_lt, Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith

end OMA.S_mo_429948_c2

open OMA.S_mo_429948_c2

theorem OMA.solution : type_of% @OMA.S_mo_429948_c2.main := by
  intro q _ G x
  constructor
  · rintro ⟨hx, hirr⟩
    refine ⟨hirr, ?_⟩
    intro m
    let D := fun i : ℕ => (2 : ℝ) ^ (i + 2) * |x - (q i : ℝ)|
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.range (m + 1)) D
      ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hp : 0 < D j := by
      have hne : x ≠ (q j : ℝ) := fun e => hirr ⟨q j, e.symm⟩
      exact mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / D j) (10 * 10 ^ m))
    obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx n)
    have hit : D i * ((n : ℝ) + 1) < 1 := (intervalTest x (q i) i n).mp hi
    have hlate : m ≤ i := by
      by_contra! he
      have hmin := hj i (Finset.mem_range.mpr (by omega))
      have hlow := (div_lt_iff₀ hp).mp hn₁
      nlinarith [mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg (α := ℝ) n)]
    obtain ⟨k, hk, hk'⟩ := decimalScale i
    refine ⟨i, hlate, k, hk, hk', nearFloors ?_⟩
    have hu : (10 : ℝ) ^ k < 10 * 2 ^ (i + 2) := by exact_mod_cast hk'
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ (k + m)), pow_add]
    calc
      _ ≤ (10 * 2 ^ (i + 2) * 10 ^ m) * |x - (q i : ℝ)| := by gcongr
      _ = D i * (10 * 10 ^ m) := by unfold D; ring
      _ ≤ D i * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by unfold D; positivity)
      _ < 1 := hit
  · rintro ⟨hirr, h⟩
    refine ⟨Set.mem_iInter.mpr ?_, hirr⟩
    intro n
    obtain ⟨j, _, hj⟩ := exists_nat_pow_near
      (show 1 ≤ 2 * ((n : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) n])
      (show (1 : ℝ) < 10 by norm_num)
    obtain ⟨i, _, k, hk, _, hi⟩ := h (j + 1)
    refine Set.mem_iUnion.mpr ⟨i, (intervalTest x (q i) i n).mpr ?_⟩
    have hl : (2 : ℝ) ^ (i + 2) ≤ 10 ^ k := by exact_mod_cast hk
    have ht := ofNearFloors hi
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ (k + (j + 1))),
      pow_add] at ht
    apply lt_of_mul_lt_mul_left _ (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ = 2 ^ (i + 2) * (2 * ((n : ℝ) + 1)) * |x - (q i : ℝ)| := by ring
      _ ≤ 10 ^ k * 10 ^ (j + 1) * |x - (q i : ℝ)| := by gcongr
      _ < 2 * 1 := by simpa using ht
