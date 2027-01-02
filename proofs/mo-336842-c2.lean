import OMAStatements.S_mo_336842_c2

def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

noncomputable def H (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (2 / (n : ℝ)) • J n - 1

lemma JJ (n : ℕ) : J n * J n = (n : ℝ) • J n := by
  ext i j; simp [J, Matrix.mul_apply]

lemma HT (n : ℕ) : (H n).transpose = H n := by
  ext i j; simp [H, J, Matrix.one_apply, eq_comm]

lemma HH (n : ℕ) (hn : 3 ≤ n) : H n * H n = 1 := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, JJ, smul_smul]
  ext i j
  simp [J, Matrix.one_apply]
  field_simp [n0]
  split_ifs <;> ring

lemma HJH (n : ℕ) (hn : 3 ≤ n) : H n * J n * (H n).transpose = J n := by
  rw [HT]
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : H n * J n = J n := by
    simp only [H, sub_mul, one_mul, Matrix.smul_mul, JJ, smul_smul]
    ext i j; simp [J]; field_simp [n0]; ring
  rw [h1]
  simp only [H, mul_sub, mul_one, Matrix.mul_smul, JJ, smul_smul]
  ext i j; simp [J]; field_simp [n0]; ring

theorem OMA.solution : type_of% @OMA.S_mo_336842_c2.main := by
  intro n hn
  refine ⟨J n, J n, H n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; exact Or.inr rfl
  · intro i j; exact Or.inr rfl
  · intro i j; exact ⟨1, one_pos, by simp [J]⟩
  · intro i j; exact ⟨1, one_pos, by simp [J]⟩
  · rw [HT]; exact HH n hn
  · exact (HJH n hn).symm
  · rintro ⟨σ, ε, hε, hS⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have e : H n i0 i1 = 2 / (n : ℝ) := by simp [H, J, hne]
    have hs := hS i0 i1
    rw [e] at hs
    have hlt : 2 / (n : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (show 2 < n by omega)
    have hpos : 0 < 2 / (n : ℝ) := by positivity
    split_ifs at hs
    · rcases hε i0 with h | h <;> linarith
    · linarith
