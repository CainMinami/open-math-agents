import OMAStatements.S_mo_514757_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_514757_c2
open scoped ENNReal

namespace Corner
variable {n : ℕ}

private lemma stuck (ε : ℝ) (s : Fin n → Bool)
    (hf : s ≠ fun _ => false) (ht : s ≠ fun _ => true)
    (g : Point n) (u : ℝ) :
    move (cell ε 0) 0 (direction s g) u = 0 := by
  have hi : ∃ i, s i = true := by
    by_contra! h
    exact hf (funext fun i => by simpa using h i)
  have hj : ∃ j, s j = false := by
    by_contra! h
    exact ht (funext fun j => by simpa using h j)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  have hp : 0 < direction s g i := by
    simp only [direction, hi, ↓reduceIte]
    split <;> first | exact zero_lt_one | exact abs_pos.mpr (by assumption)
  have hm : direction s g j < 0 := by
    simp [direction, hj]
    split <;> first | exact zero_lt_one | exact abs_pos.mpr (by assumption)
  have line : {r : ℝ | (0 : Point n) + r • direction s g ∈ cell ε 0} = {0} := by
    ext r
    constructor
    · intro hr
      have a := (hr.1 i).1
      have b := (hr.1 j).1
      simp only [zero_add, Pi.smul_apply, smul_eq_mul] at a b
      exact le_antisymm (le_of_not_gt fun h => (mul_neg_of_pos_of_neg h hm).not_ge b)
        (le_of_not_gt fun h => (mul_neg_of_neg_of_pos h hp).not_ge a)
    · rintro (rfl : r = 0)
      simp [cell, cube]
  simp only [move, line]
  simp

private lemma survive (ε : ℝ) (hn : 0 < n) (k : ℕ) :
    ENNReal.ofReal (1 - 2 * k / 2 ^ n) ≤
      walk (cell ε (0 : Point n)) {0} k 0 := by
  classical
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    let S := ((Finset.univ : Finset (Fin n → Bool)).erase (fun _ => false)).erase
      (fun _ => true)
    have hmem : (fun _ : Fin n => true) ∈
        (Finset.univ : Finset (Fin n → Bool)).erase (fun _ => false) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      have := congrFun h ⟨0, hn⟩
      contradiction
    have hc : (S.card : ℝ) = 2 ^ n - 2 := by
      have ha := Finset.card_erase_add_one hmem
      have hb := Finset.card_erase_add_one
        (Finset.mem_univ (fun _ : Fin n => false))
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hb
      have he : S.card + 2 = 2 ^ n := by unfold S; omega
      have he' : (S.card : ℝ) + 2 = 2 ^ n := by exact_mod_cast he
      linarith
    rw [walk, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    calc
      _ ≤ ∑ _s ∈ S, ENNReal.ofReal (1 - 2 * (k : ℝ) / 2 ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
        have hpow : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hpow, mul_comm, ← ENNReal.ofReal_mul (by positivity), hc]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        have hz : (0 : ℝ) < 2 ^ n := by positivity
        field_simp
        nlinarith
      _ ≤ _ := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ S) (fun _ _ _ => bot_le))
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨ht, hs⟩ := Finset.mem_erase.mp hs
        have hf := (Finset.mem_erase.mp hs).1
        have hu : unitDraw Set.univ = 1 := by simp [unitDraw, Real.volume_Icc]
        have hg : gaussians n Set.univ = 1 := by unfold gaussians; exact measure_univ
        simp only [stuck ε s hf ht, lintegral_const, hu, hg, mul_one]
        exact ih

end Corner

theorem OMA.solution : type_of% @OMA.S_mo_514757_c2.main := by
  intro n hn
  let K := cell (1/2) (0 : Point n)
  have low : Set.Icc (0 : Point n) (fun _ => 1/2) ⊆ K := by
    intro y hy
    constructor
    · exact fun i => ⟨hy.1 i, (hy.2 i).trans (by norm_num)⟩
    intro i j
    have hi : 0 ≤ y i ∧ y i ≤ 1/2 := ⟨hy.1 i, hy.2 i⟩
    have hj : 0 ≤ y j ∧ y j ≤ 1/2 := ⟨hy.1 j, hy.2 j⟩
    norm_num [OMA.S_mo_514757_c2.cmp, show ¬ y i - y j < -(1/2 : ℝ) by linarith,
      show ¬ (1/2 : ℝ) < y i - y j by linarith]
  have high : K ⊆ Set.Icc (0 : Point n) (fun _ => 1) :=
    fun _ h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩
  refine ⟨1/2, 0, by norm_num, by simp [cube], lt_of_lt_of_le ?_ (measure_mono low),
    lt_of_le_of_lt (measure_mono high) ?_, {0}, measurableSet_singleton _, ?_⟩
  · rw [Real.volume_Icc_pi]
    simp only [Pi.zero_apply, sub_zero, Finset.prod_const]
    positivity
  · simp [Real.volume_Icc_pi]
  intro t ht
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hzero : volume (K ∩ {0}) = 0 :=
    measure_mono_null Set.inter_subset_right (measure_singleton _)
  change uniformMass K {0} + 1 / 2 ≤ _
  rw [uniformMass, hzero, ENNReal.zero_div, zero_add]
  refine le_trans ?_ (Corner.survive (1/2) hn t)
  have bound : (4 : ℝ) * t ≤ 2 ^ n := by exact_mod_cast ht
  have half : (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [half]
  apply ENNReal.ofReal_le_ofReal
  have hz : (0 : ℝ) < 2 ^ n := by positivity
  field_simp
  linarith
