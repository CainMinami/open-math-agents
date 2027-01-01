import OMAStatements.S_mo_225395_c2

open OMA.S_mo_225395_c2 Finset
namespace Reflection225395
variable {m : ℕ}

noncomputable def R (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - v i * v j

lemma orth (v : Fin m → ℝ) (hv : ∑ i, v i ^ 2 = 2) :
    (R v).transpose * R v = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, R, Matrix.of_apply, Matrix.one_apply]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, zero_mul,
    mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e : ∑ x, v x * v i * (v x * v j) = 2 * (v i * v j) := by
    rw [← hv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  simp only [eq_comm (a := j) (b := i)]
  ring

lemma normRow (v : Fin m → ℝ) (k : ℕ)
    (hv : ∑ j : Fin m, (if k ≤ j.val then v j ^ 2 else 0) = 1)
    (i : Fin m) (hi : k ≤ i.val) :
    tailNormSq (R v) k i = 1 - v i ^ 2 := by
  unfold tailNormSq
  calc
    _ = ∑ j : Fin m, ((if i = j then 1 - 2 * v i ^ 2 else 0) +
        v i ^ 2 * (if k ≤ j.val then v j ^ 2 else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp [R, hi]
        ring
      · by_cases hj : k ≤ j.val <;> simp [R, hij, hj]; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv]; simp; ring

lemma distinct (v : Fin m → ℝ) (k : ℕ) (hk : k + 2 ≤ m)
    (hn : ∀ i, v i ≠ 0) (α : ℝ) : tailRowsDistinct (R v) k α := by
  intro β _ _ hp g h _ _ hg hh
  let a : Fin ⌊β * (m : ℝ)⌋₊ := ⟨0, hp⟩
  have sep (c : ℝ) (hc : c ≠ 0)
      (e : ∀ j : Fin m, k ≤ j.val → R v (g a) j = c * R v (h a) j) : False := by
    obtain ⟨j, hj, hd⟩ : ∃ j : Fin m, k ≤ j.val ∧ h a ≠ j := by
      by_cases b : (h a).val = k
      · exact ⟨⟨k+1, by omega⟩, by simp, fun eq => by have := congrArg Fin.val eq; simp [b] at this⟩
      · exact ⟨⟨k, by omega⟩, le_rfl, fun eq => b (congrArg Fin.val eq)⟩
    have ne (x : Fin m) (hx : k ≤ x.val) : g a ≠ x :=
      fun eq => (hg a).not_ge (eq ▸ hx)
    have off := e j hj
    have diag := e (h a) (hh a)
    simp only [R, Matrix.of_apply, if_neg (ne j hj), if_neg hd] at off
    simp only [R, Matrix.of_apply, if_neg (ne (h a) (hh a)), if_true] at diag
    have d : v (g a) = c * v (h a) := by
      apply mul_right_cancel₀ (hn j)
      linarith
    rw [d] at diag
    exact hc (by linarith)
  constructor
  · intro e
    exact sep 1 one_ne_zero fun j hj => by simpa using e a j hj
  · intro e
    exact sep (-1) (by norm_num) fun j hj => by simpa using e a j hj

lemma construct (k : ℕ) (hk : 2 ≤ k) (hm : k + 2 ≤ m) :
    ∃ v : Fin m → ℝ, (∑ i, v i ^ 2) = 2 ∧
      (∑ j : Fin m, (if k ≤ j.val then v j ^ 2 else 0)) = 1 ∧
      (∀ i, v i ≠ 0) ∧ (∀ i, v i ^ 2 ≤ 1/2) ∧
      ∃ i : Fin m, k ≤ i.val ∧ v i ^ 2 = 1/2 := by
  let s : Fin m := ⟨k, by omega⟩
  let A := univ.filter fun i : Fin m => i.val < k
  let B := univ.filter fun i : Fin m => k < i.val
  have ha : 1 < A.card := by
    apply one_lt_card.mpr
    refine ⟨⟨0, by omega⟩, ?_, ⟨1, by omega⟩, ?_, ?_⟩
    · simp [A]; omega
    · simp [A]; omega
    · intro e
      have := congrArg Fin.val e
      simp at this
  have hb : 0 < B.card := card_pos.mpr ⟨⟨k+1, by omega⟩, by simp [B]⟩
  have ar : (2 : ℝ) ≤ A.card := by exact_mod_cast (show 2 ≤ A.card from ha)
  have br : (1 : ℝ) ≤ B.card := by exact_mod_cast (show 1 ≤ B.card from hb)
  let w (i : Fin m) : ℝ := (if i ∈ A then 1 / (A.card : ℝ) else 0) +
    (if i = s then 1/2 else 0) + (if i ∈ B then 1 / (2 * (B.card : ℝ)) else 0)
  have bounds (i : Fin m) : 0 < w i ∧ w i ≤ 1/2 := by
    rcases lt_trichotomy i.val k with h|h|h
    · have ne : i ≠ s := fun e => h.ne (congrArg Fin.val e)
      simp only [w, A, B, mem_filter, mem_univ, true_and, if_pos h, if_neg ne,
        if_neg (not_lt.mpr h.le), add_zero]
      exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) ar⟩
    · have e : i = s := Fin.ext h
      subst i
      norm_num [w, A, B, s]
    · have ne : i ≠ s := fun e => h.ne' (congrArg Fin.val e)
      simp only [w, A, B, mem_filter, mem_univ, true_and, if_pos h, if_neg ne,
        if_neg (not_lt.mpr h.le), zero_add]
      exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  let v (i : Fin m) := Real.sqrt (w i)
  have sq (i : Fin m) : v i ^ 2 = w i := Real.sq_sqrt (bounds i).1.le
  have asum : (∑ i : Fin m, if i ∈ A then 1 / (A.card : ℝ) else 0) = 1 := by
    rw [← sum_filter, show univ.filter (fun i => i ∈ A) = A by ext; simp]
    simp only [sum_const, nsmul_eq_mul]
    field_simp
  have bsum : (∑ i : Fin m, if i ∈ B then 1 / (2 * (B.card : ℝ)) else 0) = 1/2 := by
    rw [← sum_filter, show univ.filter (fun i => i ∈ B) = B by ext; simp]
    simp only [sum_const, nsmul_eq_mul]
    field_simp
  have total : ∑ i, v i ^ 2 = 2 := by
    simp only [sq, w, sum_add_distrib, asum, bsum]
    norm_num
  refine ⟨v, total, ?_, fun i => (Real.sqrt_pos.2 (bounds i).1).ne',
    fun i => (sq i).trans_le (bounds i).2, s, le_rfl, by rw [sq]; simp [w, A, B, s]⟩
  have split : (∑ i : Fin m, if k ≤ i.val then v i ^ 2 else 0) +
      (∑ i : Fin m, if i ∈ A then 1 / (A.card : ℝ) else 0) = 2 := by
    rw [← sum_add_distrib, ← total]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : k ≤ i.val
    · simp [A, h, not_lt.mpr h]
    · have ne : i ≠ s := fun e => h (by rw [e])
      simp [h, sq, w, A, B, ne, lt_of_not_ge h, not_lt.mpr (lt_of_not_ge h).le]
  rw [asum] at split
  linarith

end Reflection225395

open Reflection225395

theorem OMA.solution : type_of% @OMA.S_mo_225395_c2.main := by
  intro ε α he ha
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / α)
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / (1 - α))
  refine ⟨max N L, ?_⟩
  intro m hm _ _
  let k := ⌊α * (m : ℝ)⌋₊
  have hα := ha.1
  have hk : 2 ≤ k := by
    apply Nat.le_floor
    push_cast
    rw [mul_comm]
    exact ((div_lt_iff₀ hα).mp (hN.trans_le (by exact_mod_cast (le_max_left N L).trans hm))).le
  have hkm : k + 2 ≤ m := by
    have ht := (div_lt_iff₀ (sub_pos.mpr ha.2)).mp
      (hL.trans_le (show (L : ℝ) ≤ m by exact_mod_cast (le_max_right N L).trans hm))
    have hf : (k : ℝ) ≤ α * m := Nat.floor_le (by positivity)
    have : (k : ℝ) + 2 ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨v, ht, hv, hn, hb, i, hi, hs⟩ := construct k hk hkm
  refine ⟨R v, orth v ht, ?_, ⟨i, hi, ?_, ?_, ?_⟩, distinct v k hkm hn α⟩
  · intro x y _
    by_cases e : x = y
    · subst y
      simp only [R, Matrix.of_apply, if_true]
      nlinarith [hb x]
    · simp [R, e, hn x, hn y]
  · rw [normRow v k hv i hi, hs]
    linarith [he.2]
  · rw [normRow v k hv i hi, hs]
    linarith [he.2]
  · intro r hr
    rw [normRow v k hv i hi, normRow v k hv r hr, hs]
    linarith [hb r]
