import OMAStatements.S_mo_120545_c2

open OMA.S_mo_120545_c2

namespace SixTerms

private def A : Fin 6 → ℚ := ![3, 3, 4, 4, 5, 5]
private def B : Fin 6 → ℚ := ![-1, 1, -1, 1, -1, 1]
private def C (t : ℚ) : Fin 6 → ℚ := ![80 + t, 80 - t, -375, -375, 336, 336]

private noncomputable def realVec (v : Fin 6 → ℚ) : Fin 6 → ℝ := fun i => v i

private def root (t : ℚ) (x : ℝ) : Prop :=
  IsRoot 1 (realVec A) (realVec B) (realVec (C t)) (-2) 2 x

/- 六个极点均在区间外。去掉正分母后，未扰动的分子有两个二重根。 -/
private noncomputable def num (t x : ℝ) : ℝ :=
  840 * (x ^ 2 - 1) ^ 2 + 2 * t * x * (16 - x ^ 2) * (25 - x ^ 2)

set_option maxHeartbeats 1000000 in
private lemma root_iff (t : ℚ) (x : ℝ) :
    root t x ↔ x ∈ Set.Icc (-2 : ℝ) 2 ∧ num t x = 0 := by
  unfold root IsRoot
  rw [Rat.cast_neg, Rat.cast_ofNat]
  refine and_congr_right fun hx => ?_
  obtain ⟨hl, hr⟩ := hx
  have hd : ∀ i, realVec A i + realVec B i * x ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [realVec, A, B] <;> linarith
  rw [and_iff_right hd]
  have h3 : 0 < 3 - x := by linarith
  have h3' : 0 < 3 + x := by linarith
  have h4 : 0 < 4 - x := by linarith
  have h4' : 0 < 4 + x := by linarith
  have h5 : 0 < 5 - x := by linarith
  have h5' : 0 < 5 + x := by linarith
  norm_num [Fin.sum_univ_succ, realVec, A, B, C, ← sub_eq_add_neg]
  unfold num
  field_simp
  ring_nf

private lemma reflect (t : ℚ) (x : ℝ) : root (-t) x ↔ root t (-x) := by
  rw [root_iff, root_iff, Rat.cast_neg, show num (-(t : ℝ)) x = num t (-x) by
    unfold num
    ring]
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨⟨hl, hr⟩, he⟩ <;> exact ⟨⟨by linarith, by linarith⟩, he⟩

private lemma exists_root (t : ℚ) (ht : 0 ≤ t) : ∃ x, root t x := by
  have ht' : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  have hc : Continuous (num t) := by unfold num; fun_prop
  have h : (0 : ℝ) ∈ Set.Icc (num t (-1)) (num t 0) := by
    constructor <;> norm_num [num]
    linarith
  obtain ⟨x, ⟨hx, hy⟩, he⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hc.continuousOn h
  exact ⟨x, (root_iff t x).mpr ⟨⟨by linarith, by linarith⟩, he⟩⟩

/- 正扰动使所有根落在 -1/2 左侧。反射即得负扰动的情形。 -/
private lemma left_of_half {t : ℚ} (ht : 0 < t) (hu : t ≤ 1) {x : ℝ}
    (hx : root t x) : x < -(1 / 2) := by
  obtain ⟨⟨hl, hr⟩, he⟩ := (root_iff t x).mp hx
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hu' : (t : ℝ) ≤ 1 := by exact_mod_cast hu
  have h4 : x ^ 2 ≤ 4 := by nlinarith
  have ha : 0 < 16 - x ^ 2 := by linarith
  have hb : 0 < 25 - x ^ 2 := by linarith
  unfold num at he
  by_contra! h
  by_cases hp : 0 < x
  · have hn : 0 < 2 * (t : ℝ) * x * (16 - x ^ 2) * (25 - x ^ 2) := by positivity
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hs : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq : 9 / 16 ≤ (x ^ 2 - 1) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 1 / 4)]
  have h1 : -1 ≤ 2 * (t : ℝ) * x := by nlinarith
  have h2 : -16 ≤ 2 * (t : ℝ) * x * (16 - x ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right h1 ha.le, sq_nonneg x]
  linarith [mul_le_mul_of_nonneg_right h2 hb.le, sq_nonneg x]

private lemma exact_reads (v : Fin 6 → ℚ) : Reads (fun _ => v) (realVec v) := by
  intro k i
  simp only [realVec, sub_self, abs_zero]
  positivity

/- 精度 0 到 N 的读数与未扰动数据完全相同，之后给出精确值。 -/
private def perturbed (N : ℕ) (t : ℚ) (k : ℕ) : Fin 6 → ℚ :=
  if k ≤ N then C 0 else C t

private lemma perturbed_reads (N : ℕ) (t : ℚ) (ht : |t| ≤ (1 / 2 : ℚ) ^ N) :
    Reads (perturbed N t) (realVec (C t)) := by
  intro k i
  unfold perturbed
  split
  next hk =>
    have hb : |(t : ℝ)| ≤ (1 / 2 : ℝ) ^ k := by
      have hN : ((|t| : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) ^ N : ℚ) : ℝ) := Rat.cast_le.mpr ht
      push_cast at hN
      exact hN.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
    fin_cases i <;> norm_num [realVec, C] <;> simpa using hb
  next => exact exact_reads (C t) k i

end SixTerms

open SixTerms

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120545_c2.main) := by
  intro h
  obtain ⟨solve, good⟩ := h 6 1 (by decide) (by decide) (-2) 2 (1 / 2)
    (by norm_num) (by norm_num)
  have run (s : ℚ) (q : ℕ → Fin 6 → ℚ) (hq : Reads q (realVec (C s)))
      (hex : ∃ x, root s x) :=
    good (realVec A) (realVec B) (realVec (C s)) (fun _ => A) (fun _ => B) q
      (exact_reads A) (exact_reads B) hq hex
  obtain ⟨N, fixed⟩ :=
    (run 0 (fun _ => C 0) (exact_reads (C 0)) (exists_root 0 le_rfl)).2
  let t : ℚ := (1 / 2 : ℚ) ^ N
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have common (s : ℚ) (hs : |s| ≤ t) (hex : ∃ x, root s x) :
      ∃ x, root s x ∧
        |(solve (fun _ => A) (fun _ => B) (fun _ => C 0) : ℝ) - x| ≤ 1 / 2 := by
    obtain ⟨x, hx, he⟩ :=
      (run s (perturbed N s) (perturbed_reads N s hs) hex).1
    rw [fixed (fun _ => A) (fun _ => B) (perturbed N s)
      (fun k hk => ⟨rfl, rfl, if_pos hk⟩)] at he
    exact ⟨x, hx, by norm_num at he; exact he⟩
  have hp := exists_root t ht.le
  have hm : ∃ x, root (-t) x := by
    obtain ⟨x, hx⟩ := hp
    exact ⟨-x, (reflect t (-x)).mpr (by simpa using hx)⟩
  obtain ⟨x, hx, ex⟩ := common t (abs_of_pos ht).le hp
  obtain ⟨y, hy, ey⟩ := common (-t) (by rw [abs_neg, abs_of_pos ht]) hm
  linarith [left_of_half ht hu hx, left_of_half ht hu ((reflect t y).mp hy),
    (abs_le.mp ex).2, (abs_le.mp ey).1]
