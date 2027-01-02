import OMAStatements.S_mo_288972_c2
import Mathlib

namespace W9_288972
open Matrix OMA.S_mo_288972_c2

theorem iff_had (n : ℕ) :
    Orthostochastic (fun _ _ : Fin n => (1 / n : ℝ)) ↔ ∃ H : Matrix (Fin n) (Fin n) ℝ, SignHadamard H := by
  constructor
  · rintro ⟨O, hO, hsq⟩
    refine ⟨Real.sqrt n • O, ?_, ?_⟩
    · intro i j
      have hn : (n : ℝ) ≠ 0 := by
        have : 0 < n := Fin.pos i
        exact_mod_cast this.ne'
      have h1 : (Real.sqrt n * O i j) ^ 2 = 1 := by
        rw [mul_pow, hsq, Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp
        try simp
      have : (Real.sqrt n * O i j - 1) * (Real.sqrt n * O i j + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; simp [Matrix.smul_apply]; linarith
      · right; simp [Matrix.smul_apply]; linarith
    · rw [transpose_smul, smul_mul_smul_comm, hO, ← mul_smul_one, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      simp
  · rintro ⟨H, hpm, hH⟩
    refine ⟨(Real.sqrt n)⁻¹ • H, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; ext i; exact i.elim0
      · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
        rw [transpose_smul, smul_mul_smul_comm, hH, smul_smul]
        have : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ * (n : ℝ) = 1 := by
          rw [← mul_inv, Real.mul_self_sqrt hn.le, inv_mul_cancel₀ hn.ne']
        rw [this, one_smul]
    · intro i j
      have h1 : H i j ^ 2 = 1 := by rcases hpm i j with h | h <;> rw [h] <;> norm_num
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, h1, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      simp

theorem no_odd (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) :
    ¬ ∃ H : Matrix (Fin n) (Fin n) ℝ, SignHadamard H := by
  rintro ⟨H, hpm, hH⟩
  have i0 : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hsum : ∑ k, H a k * H b k = 0 := by
    have := congrFun (congrFun hH a) b
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hab] using this
  let g : Fin n → ℤ := fun k => if H a k * H b k = 1 then 1 else -1
  have hg : ∀ k, ((g k : ℤ) : ℝ) = H a k * H b k := by
    intro k
    simp only [g]
    rcases hpm a k with h1 | h1 <;> rcases hpm b k with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hz : ∑ k, g k = 0 := by
    have : ((∑ k, g k : ℤ) : ℝ) = 0 := by push_cast; simp only [hg]; exact hsum
    exact_mod_cast this
  have hz2 : ((∑ k, g k : ℤ) : ZMod 2) = (n : ZMod 2) := by
    push_cast
    have : ∀ k, ((g k : ℤ) : ZMod 2) = 1 := by
      intro k; simp only [g]; split_ifs <;> decide
    simp [this]
  rw [hz] at hz2
  have : (n : ZMod 2) = 0 := by simpa using hz2.symm
  rw [ZMod.natCast_eq_zero_iff_even] at this
  exact (Nat.not_even_iff_odd.mpr hodd) this

end W9_288972

theorem OMA.solution : type_of% @OMA.S_mo_288972_c2.main := by
  intro n
  exact ⟨W9_288972.iff_had n, fun ho h3 h => W9_288972.no_odd n ho h3 ((W9_288972.iff_had n).mp h)⟩
