import OMAStatements.S_mo_463379_c2

namespace OMA.S_mo_463379_c2
open Finset Matrix

variable {n : ℕ} {w : M n} {l : ℝ}

private lemma lap_apply (w : M n) (x : Fin n → ℝ) (i : Fin n) :
    (lap w *ᵥ x) i = ∑ j, w i j * (x i - x j) := by
  simp [lap, sub_mul, mulVec, dotProduct, diagonal_apply, ite_mul,
    mul_sub, sum_sub_distrib, sum_mul]

private lemma lap_sum (hw : ConnectedGraph w) (x : Fin n → ℝ) :
    (∑ i, (lap w *ᵥ x) i) = 0 := by
  simp_rw [lap_apply, mul_sub, sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hw.1 j i]

private lemma shift_sum (hn : 2 ≤ n) (hw : ConnectedGraph w) (x : Fin n → ℝ) :
    (∑ i, ((lap w + J n) *ᵥ x) i) = ∑ i, x i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [add_mulVec, Pi.add_apply, sum_add_distrib, lap_sum hw, zero_add]
  simp [J, mulVec, dotProduct, ← mul_sum, hn0]

private lemma shift_unit (hn : 2 ≤ n) (hw : ConnectedGraph w) (hl : 0 < l)
    (hf : Fiedler w l) : IsUnit (lap w + J n).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hs := (shift_sum hn hw x).symm
  rw [he] at hs
  simp only [Pi.zero_apply, sum_const_zero] at hs
  have hj : J n *ᵥ x = 0 := by
    ext i
    simp [mulVec, dotProduct, J, ← mul_sum, hs]
  rw [add_mulVec, hj, add_zero] at he
  have hb := hf.1 x hs
  rw [he] at hb
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hb
  apply hx
  ext i
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  change x i = 0
  by_contra hxi
  exact (not_lt_of_ge hb) (mul_pos hl (lt_of_lt_of_le (sq_pos_of_ne_zero hxi) hi))

private lemma column (hn : 2 ≤ n) (hw : ConnectedGraph w) (hl : 0 < l)
    (hf : Fiedler w l) (j : Fin n) :
    (∑ i, green w i j) = 0 ∧
    ∀ i, (lap w *ᵥ (fun k => green w k j)) i =
      (if i = j then 1 else 0) - (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let y : Fin n → ℝ := fun i => (lap w + J n)⁻¹ i j
  have he (i : Fin n) : ((lap w + J n) *ᵥ y) i = if i = j then 1 else 0 := by
    change ((lap w + J n) * (lap w + J n)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ (shift_unit hn hw hl hf), Matrix.one_apply]
  have hy : ∑ i, y i = 1 := by
    rw [← shift_sum hn hw y]
    simp [he]
  have hg (i : Fin n) : green w i j = y i - (n : ℝ)⁻¹ := rfl
  constructor
  · simp [hg, sum_sub_distrib, hy, hn0]
  intro i
  have hi := he i
  rw [add_mulVec, Pi.add_apply] at hi
  have hj : (J n *ᵥ y) i = (n : ℝ)⁻¹ := by
    simp [J, mulVec, dotProduct, ← mul_sum, hy]
  rw [hj] at hi
  rw [← hi, add_sub_cancel_right, lap_apply, lap_apply]
  simp only [hg, sub_sub_sub_cancel_right]

/-- 在去掉第 i 项的和上应用 Cauchy–Schwarz。 -/
private lemma coord (hn : 2 ≤ n) (x : Fin n → ℝ) (hs : ∑ k, x k = 0) (i : Fin n) :
    (n : ℝ) * x i ^ 2 ≤ (n - 1 : ℝ) * ∑ k, x k ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := x)
  have hc : ((univ.erase i).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hc, sum_erase_eq_sub (mem_univ i), hs, sum_erase_eq_sub (mem_univ i)] at h
  linarith

private lemma bound (hn : 2 ≤ n) (hw : ConnectedGraph w) (hl : 0 < l)
    (hf : Fiedler w l) :
    entryNorm hn (green w) ≤ ((n : ℝ) - 1) / (n * l) := by
  let z : Fin n := ⟨0, by omega⟩
  refine Finset.sup'_le ⟨(z, z), mem_univ _⟩
    (fun p : Fin n × Fin n => |green w p.1 p.2|) ?_
  rintro ⟨i, j⟩ _
  let x : Fin n → ℝ := fun k => green w k j
  obtain ⟨hs, he⟩ := column hn hw hl hf j
  have hen : l * (∑ k, x k ^ 2) ≤ x j := by
    refine (hf.1 x hs).trans_eq ?_
    change (∑ k, green w k j * (lap w *ᵥ (fun t => green w t j)) k) = green w j j
    simp [he, mul_sub, sum_sub_distrib, ← sum_mul, hs]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  let b := ((n : ℝ) - 1) / (n * l)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hn1) (mul_pos hn0 hl).le
  have hc (k : Fin n) : x k ^ 2 ≤ b * x j := by
    unfold b
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hn0 hl)]
    linarith only [mul_le_mul_of_nonneg_left (coord hn x hs k) hl.le,
      mul_le_mul_of_nonneg_left hen (sub_nonneg.mpr hn1)]
  have hj : x j ≤ b := by
    by_contra! h
    have hpos := mul_lt_mul_of_pos_right h (hb.trans_lt h)
    linarith [hc j]
  change |x i| ≤ b
  apply le_of_sq_le_sq _ hb
  rw [sq_abs, sq b]
  exact (hc i).trans (mul_le_mul_of_nonneg_left hj hb)

/-- 完全图的边权取 l/n，使得零和子空间上 Laplacian 恰为标量 l。 -/
private noncomputable def clique (n : ℕ) (l : ℝ) : M n :=
  fun i j => if i = j then 0 else l / n

private lemma clique_connected (hn : 2 ≤ n) (hl : 0 < l) :
    ConnectedGraph (clique n l) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp := div_pos hl hn0
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_, ?_⟩
  · simp only [clique, eq_comm]
  · simp [clique]
  · unfold clique
    split
    · exact le_rfl
    · exact hp.le
  · rintro S ⟨i, hi⟩ hS
    obtain ⟨j, hj⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hS)
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    exact ⟨i, hi, j, hj, by simpa [clique, hij] using hp⟩

private lemma clique_action (hn : 2 ≤ n) (l : ℝ) (x : Fin n → ℝ)
    (hs : ∑ i, x i = 0) : lap (clique n l) *ᵥ x = l • x := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  ext i
  rw [lap_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ j, (l / n) * (x i - x j) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [clique, h]
    _ = l * x i := by
      rw [← mul_sum, sum_sub_distrib, hs, sub_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hn0]

private lemma clique_fiedler (hn : 2 ≤ n) (l : ℝ) : Fiedler (clique n l) l := by
  constructor
  · intro x hs
    rw [clique_action hn l x hs, mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    let x : Fin n → ℝ := fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)
    have hs : ∑ i, x i = 0 := by simp [x, sum_sub_distrib]
    refine ⟨x, ?_, hs, clique_action hn l x hs⟩
    intro he
    simpa [x, hab] using congrFun he a

private lemma attained (hn : 2 ≤ n) (hl : 0 < l) :
    entryNorm hn (green (clique n l)) = ((n : ℝ) - 1) / (n * l) := by
  have hw := clique_connected hn hl
  have hf := clique_fiedler hn l
  refine le_antisymm (bound hn hw hl hf) ?_
  let j : Fin n := ⟨0, by omega⟩
  obtain ⟨hs, he⟩ := column hn hw hl hf j
  have hj := he j
  rw [clique_action hn l _ hs, Pi.smul_apply, smul_eq_mul, if_pos rfl] at hj
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = green (clique n l) j j := by
      apply (div_eq_iff (mul_ne_zero hn0 hl.ne')).mpr
      rw [mul_comm, mul_assoc, hj]
      field_simp
    _ ≤ |green (clique n l) j j| := le_abs_self _
    _ ≤ entryNorm hn (green (clique n l)) :=
      Finset.le_sup' (fun p : Fin n × Fin n => |green (clique n l) p.1 p.2|) (mem_univ (j, j))

end OMA.S_mo_463379_c2

open OMA.S_mo_463379_c2

theorem OMA.solution : type_of% @OMA.S_mo_463379_c2.main := by
  intro n hn l hl
  refine ⟨((n : ℝ) - 1) / (n * l), ?_, ?_, ?_⟩
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_lt_div_iff₀ (mul_pos hn0 hl) hl]
    linarith
  · exact ⟨clique n l, clique_connected hn hl, clique_fiedler hn l, attained hn hl⟩
  · rintro r ⟨w, hw, hf, rfl⟩
    exact bound hn hw hl hf
