import OMAStatements.S_mo_336842_c2

namespace OMA.P_mo_336842_c2

open OMA.S_mo_336842_c2

private def J (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

private noncomputable def H (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (2 / (n : ℝ)) • J n - 1

private lemma J_mul_J (n : ℕ) : J n * J n = (n : ℝ) • J n := by
  ext i j
  simp [J, Matrix.mul_apply]

private lemma H_transpose (n : ℕ) : (H n).transpose = H n := by
  ext i j
  simp [H, J, Matrix.one_apply, eq_comm]

private lemma H_mul_H (n : ℕ) (hn : 3 ≤ n) : H n * H n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, J_mul_J,
    smul_smul]
  have hc : 2 / (n : ℝ) * (2 / (n : ℝ) * (n : ℝ)) = 4 / (n : ℝ) := by field_simp; ring
  have hc2 : (4 / (n : ℝ)) • J n - (2 / (n : ℝ)) • J n - (2 / (n : ℝ)) • J n = 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  rw [hc]
  ext i j
  have h0 := congr_fun (congr_fun hc2 i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0 ⊢
  linarith

private lemma H_mul_J_mul_H (n : ℕ) (hn : 3 ≤ n) : H n * J n * (H n).transpose = J n := by
  rw [H_transpose]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : H n * J n = J n := by
    simp only [H, sub_mul, one_mul, Matrix.smul_mul, J_mul_J, smul_smul]
    have hc : 2 / (n : ℝ) * (n : ℝ) = 2 := by field_simp
    rw [hc]
    ext i j
    simp [J]
    ring
  rw [h1]
  simp only [H, mul_sub, mul_one, Matrix.mul_smul, J_mul_J, smul_smul]
  have hc : 2 / (n : ℝ) * (n : ℝ) = 2 := by field_simp
  rw [hc]
  ext i j
  simp [J]
  ring

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ A₁ A₂ S : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, A₁ i j = 0 ∨ A₁ i j = 1) ∧
        (∀ i j, A₂ i j = 0 ∨ A₂ i j = 1) ∧
        IsIrreducible A₁ ∧
        IsIrreducible A₂ ∧
        S * S.transpose = 1 ∧
        A₁ = S * A₂ * S.transpose ∧
        ¬ IsSignedPermMatrix S := by
  intro n hn
  refine ⟨J n, J n, H n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; exact Or.inr rfl
  · intro i j; exact Or.inr rfl
  · intro i j; exact ⟨1, one_pos, by simp [J]⟩
  · intro i j; exact ⟨1, one_pos, by simp [J]⟩
  · rw [H_transpose]; exact H_mul_H n hn
  · exact (H_mul_J_mul_H n hn).symm
  · rintro ⟨σ, ε, hε, hS⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hentry : H n i0 i1 = 2 / (n : ℝ) := by
      simp [H, J, Matrix.one_apply, hne]
    have hsp := hS i0 i1
    rw [hentry] at hsp
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt1 : 2 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hpos : 0 < 2 / (n : ℝ) := by positivity
    split_ifs at hsp
    · rcases hε i0 with h1 | h1 <;> linarith
    · linarith

end OMA.P_mo_336842_c2

theorem OMA.solution : type_of% @OMA.S_mo_336842_c2.main :=
  OMA.P_mo_336842_c2.main
