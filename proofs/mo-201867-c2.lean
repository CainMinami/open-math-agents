import OMAStatements.S_mo_201867_c2

open OMA.S_mo_201867_c2 Matrix

namespace ToeplitzObstruction

noncomputable def data (x y : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![x, y; 0, 1; -1, 0]

lemma exactFit {D T : Matrix (Fin 3) (Fin 2) ℝ} (h : Optimal D T)
    (V : Matrix (Fin 2) (Fin 2) ℝ) (hv : Orthogonal V) (hf : Toeplitz (D * V)) :
    ∃ Q, Orthogonal Q ∧ Toeplitz (D * Q) ∧ T = D * Q := by
  obtain ⟨ht, Q, hq, hmin⟩ := h
  have hzero := hmin _ _ hf hv
  simp only [loss, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at hzero
  have heq : T = D * Q := by
    ext i j
    have hij : (T i j - (D * Q) i j)^2 ≤ 0 :=
      le_trans (Finset.single_le_sum (f := fun b => (T i b - (D * Q) i b)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        (le_trans (Finset.single_le_sum (f := fun a => ∑ b, (T a b - (D * Q) a b)^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hzero)
    nlinarith [sq_nonneg (T i j - (D * Q) i j)]
  exact ⟨Q, hq, heq ▸ ht, heq⟩

/- 对 Q 的第一列 (a,c)，第二条对角线给出 Q₀₁ = -c。
正交性和 x > 0 排除 Q₁₁ ≠ a，于是第一条对角线给出 (x-1)a + yc = 0。 -/
lemma constraints {x y : ℝ} (hx : 0 < x) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hq : Orthogonal Q) (ht : Toeplitz (data x y * Q)) :
    Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 ∧
    x * Q 0 0 + y * Q 1 0 = Q 0 0 ∧
    (data x y * Q) 0 0 = Q 0 0 := by
  have h₁ := ht 0 0 1 1 (by decide)
  have h₂ := ht 1 0 2 1 (by decide)
  unfold Orthogonal at hq
  have u := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hq
  have v := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hq
  have w := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hq
  simp [data, mul_apply, Fin.sum_univ_two] at h₁ h₂ u v w
  have hd : Q 1 1 = Q 0 0 := by
    have hp : Q 1 0 * (Q 1 1 - Q 0 0) = 0 := by
      rw [h₂] at w ⊢
      linarith
    rcases mul_eq_zero.mp hp with hc | hd
    · have hb : Q 0 1 = 0 := by linarith
      rw [hc, mul_zero, add_zero] at h₁
      have he : (Q 1 1 - Q 0 0) * (Q 1 1 + Q 0 0) = 0 := by
        rw [hb] at v
        rw [hc] at u
        nlinarith
      rcases mul_eq_zero.mp he with he | he
      · exact sub_eq_zero.mp he
      · have hz : (x + 1) * Q 0 0 = 0 := by linarith
        have ha := (mul_eq_zero.mp hz).resolve_left (by linarith)
        linarith
    · exact sub_eq_zero.mp hd
  rw [hd] at h₁
  exact ⟨by simpa [sq] using u, h₁, by simpa [data, mul_apply, Fin.sum_univ_two] using h₁⟩

lemma diagonalForm (a b c d : ℝ) : Toeplitz !![a, b; c, a; d, c] := by
  intro i j i' j' h
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

lemma horizontal {t : ℝ} (ht : 0 < t) {T : Matrix (Fin 3) (Fin 2) ℝ}
    (h : Optimal (data (1+t) 0) T) : T 0 0 = 0 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have hv : Orthogonal V := by
    unfold Orthogonal
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [V, mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hf : Toeplitz (data (1+t) 0 * V) := by
    convert diagonalForm 0 (1+t) (-1) 0 using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [data, V, mul_apply, Fin.sum_univ_two]
  obtain ⟨Q, hq, htoe, rfl⟩ := exactFit h V hv hf
  obtain ⟨_, he, he'⟩ := constraints (by linarith) hq htoe
  rw [he']
  exact (mul_eq_zero.mp (show t * Q 0 0 = 0 by linarith)).resolve_left ht.ne'

lemma vertical {t : ℝ} (ht : 0 < t) {T : Matrix (Fin 3) (Fin 2) ℝ}
    (h : Optimal (data 1 t) T) : T 0 0 = 1 ∨ T 0 0 = -1 := by
  have hf : Toeplitz (data 1 t * (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Matrix.mul_one]
    exact diagonalForm 1 t 0 (-1)
  obtain ⟨Q, hq, htoe, rfl⟩ := exactFit h 1 (by simp [Orthogonal]) hf
  obtain ⟨hu, he, he'⟩ := constraints (by norm_num) hq htoe
  have hc := (mul_eq_zero.mp (show t * Q 1 0 = 0 by linarith)).resolve_left ht.ne'
  rw [hc] at hu
  rw [he']
  have hz : (Q 0 0 - 1) * (Q 0 0 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with hz | hz
  · left; linarith
  · right; linarith

def sample (a b : RatCode) : Block 3 2 :=
  !![a, b; (0,0,0), (1,0,0); (0,1,0), (0,0,0)]

def base : Block 3 2 := sample (1,0,0) (0,0,0)

lemma err_pos (m : ℕ) : 0 < err m := by
  unfold err
  positivity

lemma sample_ok {m : ℕ} {x y : ℝ} {a b : RatCode}
    (ha : |value a - x| ≤ err m) (hb : |value b - y| ≤ err m) :
    Approx m (sample a b) (data x y) := by
  intro i j
  have h := (err_pos m).le
  fin_cases i <;> fin_cases j <;> first
    | exact ha
    | exact hb
    | norm_num [sample, data, value]; exact h

lemma base_ok {m : ℕ} {x y : ℝ} (hx : |1 - x| ≤ err m) (hy : |0 - y| ≤ err m) :
    Approx m base (data x y) := by
  apply sample_ok
  · simpa [value] using hx
  · simpa [value] using hy

/- 保留算法已读取的 L 项，其后改用扰动矩阵的精确有理数值。
前 L 项仍满足误差界，因此同一份输出也必须适用于扰动后的输入。 -/
lemma sharedAnswer {A : ℕ × List (Block 3 2) → Option (Block 3 2)}
    (hA : Solves 3 2 A) {L : ℕ} {B : Block 3 2}
    (hr : A (3, inputPrefix (fun _ => base) L) = some B)
    (a b : RatCode) {x y : ℝ} (ha : value a = x) (hb : value b = y)
    (hx : |1 - x| ≤ err L) (hy : |0 - y| ≤ err L) :
    ∃ T, Optimal (data x y) T ∧ |value (B 0 0) - T 0 0| ≤ err 3 := by
  let s := fun m : ℕ => if m < L then base else sample a b
  have hs : ∀ m, Approx m (s m) (data x y) := by
    intro m
    dsimp [s]
    split
    · rename_i h
      have hle : err L ≤ err m := by
        unfold err
        exact one_div_le_one_div_of_le (by positivity)
          (add_le_add_left (by exact_mod_cast h.le : (m : ℝ) ≤ (L : ℝ)) 1)
      exact base_ok (hx.trans hle) (hy.trans hle)
    · apply sample_ok <;> simp [ha, hb, (err_pos m).le]
  have hp : inputPrefix s L = inputPrefix (fun _ => base) L := by
    unfold inputPrefix
    apply congrArg List.ofFn
    funext i
    exact if_pos i.isLt
  obtain ⟨T, ht, hout⟩ := hA _ _ hs
  exact ⟨T, ht, (hout 3).2 L B (by rw [hp]; exact hr) 0 0⟩

end ToeplitzObstruction

open ToeplitzObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201867_c2.main) := by
  intro h
  obtain ⟨A, _, hA⟩ := h 3 2 (by decide)
  have hs : ∀ m, Approx m base (data 1 0) := by
    intro m
    apply base_ok <;> simp [(err_pos m).le]
  obtain ⟨_, _, hout⟩ := hA _ (fun _ => base) hs
  obtain ⟨L, B, hr⟩ := (hout 3).1
  have hp := err_pos L
  have hval : value (L+2,0,L) = 1 + err L := by
    simp [value, err]
    field_simp
    ring
  obtain ⟨U, hu, eu⟩ := sharedAnswer hA hr (L+2,0,L) (0,0,0) hval
    (show value (0,0,0) = 0 by norm_num [value])
    (by rw [show 1 - (1 + err L) = -err L by ring, abs_neg, abs_of_pos hp])
    (by simpa using hp.le)
  obtain ⟨V, hv, ev⟩ := sharedAnswer hA hr (1,0,0) (1,0,L)
    (show value (1,0,0) = 1 by norm_num [value])
    (show value (1,0,L) = err L by simp [value, err])
    (by simpa using hp.le)
    (by rw [zero_sub, abs_neg, abs_of_pos hp])
  rw [horizontal hp hu] at eu
  have h₀ := abs_le.mp eu
  have h₁ := abs_le.mp ev
  norm_num [err] at h₀ h₁
  rcases vertical hp hv with hv' | hv' <;> linarith
