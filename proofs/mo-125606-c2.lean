import OMAStatements.S_mo_125606_c2
import Mathlib

namespace OMA.S_mo_125606_c2

private theorem vn {n : ℕ} {t : ℕ → ℚ} {a : Fin n → ℕ}
    (ht : StrictMono t) (ha : StrictMono a) : V t a ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr (ht.comp ha).injective

private theorem dn {n : ℕ} {t : ℕ → ℚ} {a : Fin n → ℕ}
    (ht : StrictMono t) (ha : StrictMono a) : dim t a ≠ 0 :=
  div_ne_zero (vn ht ha) (vn ht (fun _ _ h => h))

private theorem pzero (t : ℕ → ℚ) {x k : ℕ} (h : x < k) : power t x k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

-- The expansion and induction adapt @pankajarm's proof for mo-125606.
private theorem expand {t : ℕ → ℚ} (ht : StrictMono t) (n : ℕ)
    (a b : Fin (n+1) → ℕ) (ha : StrictMono a) :
    F t a b = (dim t (a ∘ Fin.succ) / dim t a) *
      ∑ j : Fin (n+1), (-1 : ℚ)^j.val * power t (a 0) (b j) *
        F t (a ∘ Fin.succ) (b ∘ j.succAbove) := by
  have hd := dn ht (ha.comp Fin.strictMono_succ)
  unfold F
  rw [Matrix.det_succ_row_zero, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : (alt t a b).submatrix Fin.succ j.succAbove =
      alt t (a ∘ Fin.succ) (b ∘ j.succAbove) := rfl
  rw [hm]
  simp only [alt, Matrix.of_apply]
  field_simp

private theorem vanish {t : ℕ → ℚ} (ht : StrictMono t) :
    ∀ (n : ℕ) (a b : Fin n → ℕ), StrictMono a → StrictMono b →
    (∃ i, a i < b i) → F t a b = 0 := by
  intro n
  induction n with
  | zero =>
    rintro a b _ _ ⟨i, _⟩
    exact i.elim0
  | succ n ih =>
    rintro a b ha hb ⟨i, hi⟩
    rw [expand ht n a b ha]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    cases i using Fin.cases with
    | zero =>
      simp [pzero t (hi.trans_le (hb.monotone (Fin.zero_le j)))]
    | succ k =>
      by_cases hjk : j ≤ k.castSucc
      · rw [ih _ _ (ha.comp Fin.strictMono_succ) (hb.comp (Fin.strictMono_succAbove j))
          ⟨k, ?_⟩, mul_zero]
        simp only [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ hjk]
        exact hi
      · have h1 : a 0 < b j := by
          calc a 0 ≤ a k.succ := ha.monotone (Fin.zero_le _)
            _ < b k.succ := hi
            _ ≤ b j := hb.monotone (Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hjk))
        simp [pzero t h1]

private theorem diag {n : ℕ} {t : ℕ → ℚ} {b : Fin n → ℕ}
    (ht : StrictMono t) (hb : StrictMono b) : F t b b ≠ 0 := by
  apply div_ne_zero _ (dn ht hb)
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [alt, Matrix.of_apply, power]
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    exact sub_ne_zero.mpr (ht (Finset.mem_range.mp hr)).ne'
  · intro i j hij
    exact pzero t (hb hij)

private theorem pgrid (x k : ℕ) : power grid x k = (x.descFactorial k : ℚ) := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    by_cases h : k ≤ x
    · unfold power at *
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
      exact mul_comm _ _
    · rw [pzero grid (by omega), Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]

end OMA.S_mo_125606_c2
open OMA.S_mo_125606_c2

theorem OMA.solution : type_of% @OMA.S_mo_125606_c2.main := by
  have hg : StrictMono grid := by intro i j h; exact Nat.cast_lt.mpr h
  refine ⟨fun t ht => ⟨fun n a b ha hb => ⟨vanish ht n a b ha hb, diag ht hb⟩,
    fun n a b ha _ => expand ht n a b ha⟩, fun n => vn hg (fun _ _ h => h), ?_, ?_, ?_⟩
  · norm_num [g, V, Matrix.det_fin_three, Matrix.vandermonde_apply, grid]
  · intro n a b _ _
    simp only [F, alt, pgrid, dim, shifted, g, div_div_eq_mul_div]
    ring
  · rintro ⟨c, hc⟩
    have h1 := hc 1
    have h2 := hc 2
    norm_num [F, alt, dim, V, shifted, Matrix.det_fin_one, Matrix.vandermonde_apply,
      power, grid, Nat.descFactorial] at h1 h2
    linarith
