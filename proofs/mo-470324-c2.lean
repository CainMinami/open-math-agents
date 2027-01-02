import OMAStatements.S_mo_470324_c2
import Mathlib

namespace X5_470324
open OMA.S_mo_470324_c2 Matrix

variable (p : ℕ) [hp : Fact p.Prime]

lemma skew (h3 : p % 4 = 3) : (chapmanMatrix p).transpose = -chapmanMatrix p := by
  ext i j
  simp only [chapmanMatrix, transpose_apply, of_apply, neg_apply]
  have hp2 : p ≠ 2 := by omega
  rw [show (j : ℤ) - i = -1 * ((i : ℤ) - j) by ring, legendreSym.mul, legendreSym.at_neg_one hp2,
    ZMod.χ₄_nat_three_mod_four h3]
  ring

lemma offdiag (i j : Fin ((p - 3) / 2)) (h : i ≠ j) : (((i : ℤ) - j : ℤ) : ZMod p) ≠ 0 := by
  intro h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨k, hk⟩ := h1
  have hi := i.2; have hj := j.2
  have hne : ((i : ℤ) - j) ≠ 0 := by
    intro e; apply h; ext; omega
  have hpk : (p : ℤ) = ((p : ℕ) : ℤ) := rfl
  have hlt : (i : ℤ) - j < p ∧ -(p : ℤ) < (i : ℤ) - j := by constructor <;> omega
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (p : ℤ) * k ≤ -p := by nlinarith
    omega
  · rw [hk0, mul_zero] at hk; exact hne hk
  · have : (p : ℤ) ≤ p * k := by nlinarith
    omega

lemma entry_mod2 (i j : Fin ((p - 3) / 2)) :
    ((legendreSym p ((i : ℤ) - j) : ℤ) : ZMod 2) = if i = j then 0 else 1 := by
  split_ifs with h
  · subst h; simp [legendreSym.at_zero]
  · rcases legendreSym.eq_one_or_neg_one p (offdiag p i j h) with e | e <;> rw [e] <;> decide

lemma rank1 {n R : Type} [Fintype n] [CommRing R] (u v : n → R) (i j : n) :
    (replicateCol (Fin 1) u * replicateRow (Fin 1) v) i j = u i * v j := by
  simp [Matrix.mul_apply, replicateCol_apply, replicateRow_apply]

lemma odd_det (h4 : 3 < p) (h3 : p % 4 = 3) : Odd (chapmanMatrix p).det := by
  have hmap : (chapmanMatrix p).map (Int.castRingHom (ZMod 2)) =
      1 + replicateCol (Fin 1) (fun _ : Fin ((p - 3) / 2) => (1 : ZMod 2)) * replicateRow (Fin 1) (fun _ : Fin ((p - 3) / 2) => (1 : ZMod 2)) := by
    ext i j
    rw [map_apply, chapmanMatrix, of_apply, eq_intCast, entry_mod2, Matrix.add_apply, one_apply, rank1]
    split_ifs <;> decide
  have hd := (Int.castRingHom (ZMod 2)).map_det (chapmanMatrix p)
  rw [RingHom.mapMatrix_apply, hmap] at hd
  erw [det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)] at hd
  rw [← ZMod.intCast_eq_one_iff_odd, ← eq_intCast (Int.castRingHom (ZMod 2)), hd]
  have hn : Even ((p - 3) / 2) := ⟨(p - 3) / 4, by omega⟩
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [(ZMod.natCast_eq_zero_iff_even).2 hn, add_zero]

lemma skew_sum {n : Type} [Fintype n] (C : Matrix n n ℚ) (h : C.transpose = -C) :
    ∑ i, ∑ j, C i j = 0 := by
  have h1 : ∑ i, ∑ j, C i j = ∑ i, ∑ j, C j i := Finset.sum_comm
  have h2 : ∀ i j, C j i = - C i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa using this
  have h3 : ∑ i, ∑ j, C j i = -∑ i, ∑ j, C i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h2 i j
  linarith

lemma shift (h4 : 3 < p) (h3 : p % 4 = 3) (x : ℤ) : (shifted p x).det = (chapmanMatrix p).det := by
  set B := (chapmanMatrix p).map (Int.castRingHom ℚ)
  have hB : B.det ≠ 0 := by
    have hd := (Int.castRingHom ℚ).map_det (chapmanMatrix p)
    rw [RingHom.mapMatrix_apply] at hd
    have ho := odd_det p h4 h3
    rw [← hd, eq_intCast, Int.cast_ne_zero]
    rintro h0
    rw [h0] at ho
    exact absurd ho (by decide)
  have hBt : B.transpose = -B := by
    rw [show B.transpose = ((chapmanMatrix p).transpose).map (Int.castRingHom ℚ) from rfl, skew p h3]
    ext i j; simp [B]
  have hBi : (B⁻¹).transpose = -B⁻¹ := by
    rw [transpose_nonsing_inv, hBt]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB)]
  have hsh : (shifted p x).map (Int.castRingHom ℚ) =
      B + replicateCol (Fin 1) (fun _ : Fin ((p - 3) / 2) => (x : ℚ)) * replicateRow (Fin 1) (fun _ : Fin ((p - 3) / 2) => (1 : ℚ)) := by
    ext i j
    rw [Matrix.add_apply, rank1]
    simp [B, shifted, chapmanMatrix, add_comm]
  apply Int.cast_injective (α := ℚ)
  have e1 := (Int.castRingHom ℚ).map_det (shifted p x)
  have e2 := (Int.castRingHom ℚ).map_det (chapmanMatrix p)
  rw [RingHom.mapMatrix_apply] at e1 e2
  simp only [eq_intCast] at e1 e2
  have hdl := det_add_replicateCol_mul_replicateRow (ι := Fin 1) (isUnit_iff_ne_zero.2 hB)
    (fun _ : Fin ((p - 3) / 2) => (x : ℚ)) (fun _ : Fin ((p - 3) / 2) => (1 : ℚ))
  rw [e1, e2, hsh]
  erw [hdl, det_fin_one]
  have : (replicateRow (Fin 1) (fun _ : Fin ((p - 3) / 2) => (1 : ℚ)) * B⁻¹ * replicateCol (Fin 1) (fun _ : Fin ((p - 3) / 2) => (x : ℚ)))
      0 0 = (∑ i, ∑ j, B⁻¹ i j) * x := by
    simp [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [Matrix.add_apply, this, skew_sum _ hBi, zero_mul, add_zero]
  simp [B]

end X5_470324

theorem OMA.solution : type_of% @OMA.S_mo_470324_c2.main :=
  fun p _ h4 h3 => ⟨X5_470324.skew p h3, X5_470324.odd_det p h4 h3, X5_470324.shift p h4 h3⟩
