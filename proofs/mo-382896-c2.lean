import OMAStatements.S_mo_382896_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382896_c2.main := by
  intro a b c hg P hd
  obtain ⟨p, q, r, s, rfl⟩ : ∃ p q r s : ℤ, P = !![p, q; r, s] :=
    ⟨_, _, _, _, Matrix.eta_fin_two P⟩
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at hd ⊢
  have ent : ∀ i j, ((!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℤ).transpose *
      !![2 * a, b; b, 2 * c] * !![p, q; r, s]) i j =
      ∑ k : Fin 2, ∑ l : Fin 2, (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℤ) k i *
        !![2 * a, b; b, 2 * c] k l * (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℤ) l j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  constructor
  · intro h
    have e00 := (ent 0 0).symm.trans (congrFun (congrFun h 0) 0)
    have e01 := (ent 0 1).symm.trans (congrFun (congrFun h 0) 1)
    have e10 := (ent 1 0).symm.trans (congrFun (congrFun h 1) 0)
    have e11 := (ent 1 1).symm.trans (congrFun (congrFun h 1) 1)
    simp [Fin.sum_univ_two] at e00 e01 e10 e11
    have two : (2 : ℤ) ≠ 0 := by norm_num
    have L1 : b * r = a * (s - p) := mul_left_cancel₀ two (by
      linear_combination s * e00 - r * e10 - (2 * a * p + b * r) * hd)
    have L2 : a * q = -(c * r) := mul_left_cancel₀ two (by
      linear_combination s * e01 - r * e11 - (2 * a * q + b * s) * hd)
    have L3 : b * q = c * (p - s) := mul_left_cancel₀ two (by
      linear_combination -q * e01 + p * e11 - (b * q + 2 * c * s) * hd)
    obtain ⟨x, y, z, hxyz⟩ : ∃ x y z : ℤ, x * a + y * b + z * c = 1 := by
      have h1 := Int.gcd_eq_gcd_ab a (Int.gcd b c)
      have h2 := Int.gcd_eq_gcd_ab b c
      rw [hg] at h1
      refine ⟨a.gcdA (Int.gcd b c), a.gcdB (Int.gcd b c) * b.gcdA c,
        a.gcdB (Int.gcd b c) * b.gcdB c, ?_⟩
      push_cast at h1
      linear_combination -h1 - a.gcdB (Int.gcd b c) * h2
    set σ := x * r + y * (s - p) + z * (-q)
    have hr : r = a * σ := by linear_combination (-r) * hxyz + y * L1 + z * L2
    have hsp : s - p = b * σ := by linear_combination (-(s - p)) * hxyz - x * L1 + z * L3
    have hq : q = -(c * σ) := by linear_combination (-q) * hxyz + x * L2 + y * L3
    refine ⟨p + s, σ, ?_, by linear_combination -hsp, hq, hr, by linear_combination hsp⟩
    linear_combination 4 * hd + (s - p + b * σ) * hsp - 4 * c * σ * hr + 4 * r * hq
  · rintro ⟨τ, σ, hpell, h1, h2, h3, h4⟩
    subst h2 h3
    obtain rfl : τ = 2 * p + b * σ := by omega
    obtain rfl : s = p + b * σ := by omega
    ext i j
    rw [ent]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;>
      first
      | linear_combination 2 * a * hd
      | linear_combination b * hd
      | linear_combination 2 * c * hd
