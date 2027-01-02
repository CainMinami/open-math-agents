import OMAStatements.S_mo_448610_c2

open Finset OMA.S_mo_448610_c2

namespace QuadraticSum
noncomputable section

/- 令 r = q²。用 (1 − r^(k+1)) ⋯ (1 − r^(k+j)) 加权得到第 j 个和。
当 r 的阶为 d 时，在首个长度为 d 的区间中，第 d − 1 个和仅保留 k = 0，
第 d 个和则完全消失。利用这两个边界值和递推关系即可求出第 0 个和。 -/
def weight (q : ℂ) (j k : ℕ) : ℂ :=
  ∏ i ∈ range j, (1 - (q ^ 2) ^ (k + (i + 1)))

def moment (q : ℂ) (n j : ℕ) : ℂ :=
  ∑ k ∈ range n, q ^ (k ^ 2) * weight q j k

lemma last_factor (q : ℂ) (j k : ℕ) :
    weight q (j + 1) k =
      weight q j k * (1 - (q ^ 2) ^ k * (q ^ 2) ^ (j + 1)) := by
  unfold weight
  rw [prod_range_succ, pow_add]

lemma first_factor (q : ℂ) (j k : ℕ) :
    weight q (j + 1) k =
      weight q j (k + 1) * (1 - (q ^ 2) ^ (k + 1)) := by
  unfold weight
  rw [prod_range_succ']
  simp only [Nat.add_assoc, Nat.add_comm 1]

/- 相邻两项的差在求和后只留下两个端点，二者均为零。 -/
lemma recurrence {q : ℂ} {n : ℕ} (hn : q ^ n = 1) (j : ℕ) :
    moment q n (j + 2) - (1 - q) * moment q n (j + 1) -
      q * (1 - (q ^ 2) ^ (j + 1)) * moment q n j = 0 := by
  let g := fun k : ℕ => q ^ (k ^ 2) * (1 - (q ^ 2) ^ k) * weight q j k
  have h : (q ^ 2) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]
  unfold moment
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  trans q * (q ^ 2) ^ (j + 1) * ∑ k ∈ range n, (g k - g (k + 1))
  · rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hs : q ^ ((k + 1) ^ 2) = q ^ (k ^ 2) * (q ^ 2) ^ k * q := by
      rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring, pow_add, pow_add, pow_mul, pow_one]
    have hg : g (k + 1) = q ^ (k ^ 2) * (q ^ 2) ^ k * q * weight q (j + 1) k := by
      dsimp only [g]
      rw [hs, first_factor]
      ring
    rw [hg, last_factor q (j + 1), last_factor q j k, pow_succ (q ^ 2) (j + 1)]
    dsimp only [g]
    ring
  · rw [sum_range_sub']
    simp [g, h]

lemma factors_succ (q : ℂ) (j : ℕ) :
    factors q (j + 1) = factors q j *
      !![1 - q⁻¹, q⁻¹; 1 - (q ^ 2) ^ (j + 1), 0] := by
  simp [factors, List.range_succ]

/- 矩阵乘积的第一行把相邻两个加权和还原成原和乘以权重。 -/
lemma transfer {q : ℂ} {n : ℕ} (hq : q ≠ 0) (hn : q ^ n = 1) (j : ℕ) :
    weight q j 0 * moment q n 0 =
      factors q j 0 0 * moment q n j + factors q j 0 1 * moment q n (j + 1) := by
  induction j with
  | zero => simp [weight, factors]
  | succ j ih =>
    rw [last_factor, pow_zero, one_mul, mul_right_comm, ih, factors_succ,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    change _ = (factors q j 0 0 * (1 - q⁻¹) +
      factors q j 0 1 * (1 - (q ^ 2) ^ (j + 1))) * moment q n (j + 1) +
      (factors q j 0 0 * q⁻¹ + factors q j 0 1 * 0) * moment q n (j + 2)
    field_simp
    linear_combination -(factors q j 0 0) * recurrence hn j

lemma shift_square {q : ℂ} {d : ℕ} (hd : (q ^ 2) ^ d = 1) (a b : ℕ) :
    q ^ ((d * a + b) ^ 2) = q ^ ((d * a) ^ 2) * q ^ (b ^ 2) := by
  rw [show (d * a + b) ^ 2 = (d * a) ^ 2 + b ^ 2 + 2 * d * (a * b) by ring,
    pow_add, pow_add, pow_mul q (2 * d), pow_mul q 2, hd, one_pow, mul_one]

lemma at_multiple {q : ℂ} {d : ℕ} (hd : (q ^ 2) ^ d = 1) (a : ℕ) :
    q ^ ((d * a) ^ 2) = (q ^ (d ^ 2)) ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, shift_square hd, ih, pow_succ (q ^ (d ^ 2)) a]

lemma shift_weight {q : ℂ} {d : ℕ} (hd : (q ^ 2) ^ d = 1) (a b j : ℕ) :
    weight q j (d * a + b) = weight q j b := by
  unfold weight
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.add_assoc, pow_add, pow_mul (q ^ 2) d, hd, one_pow, one_mul]

/- 每个长度为 d 的区间只相差一个固定的相位因子。 -/
lemma blocks {q : ℂ} {d : ℕ} (hd : (q ^ 2) ^ d = 1) (g j : ℕ) :
    moment q (d * g) j = (∑ a ∈ range g, (q ^ (d ^ 2)) ^ a) * moment q d j := by
  induction g with
  | zero => simp [moment]
  | succ g ih =>
    rw [Nat.mul_succ, sum_range_succ, add_mul, ← ih]
    unfold moment
    rw [sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [shift_square hd, at_multiple hd, shift_weight hd, mul_assoc]

lemma terminal {q : ℂ} {t : ℕ} (hd : (q ^ 2) ^ (t + 1) = 1) :
    moment q (t + 1) t = weight q t 0 ∧ moment q (t + 1) (t + 1) = 0 := by
  have vanishes (j b : ℕ) (hb : b < t + 1) (hj : t - b < j) :
      q ^ (b ^ 2) * weight q j b = 0 := by
    have hw : weight q j b = 0 := by
      unfold weight
      apply prod_eq_zero (mem_range.mpr hj)
      rw [show b + (t - b + 1) = t + 1 by omega, hd, sub_self]
    rw [hw, mul_zero]
  constructor
  · unfold moment
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos t))]
    · simp
    · intro b hb hne
      have hbt := mem_range.mp hb
      exact vanishes t b hbt (by omega)
  · exact sum_eq_zero fun b hb => vanishes (t + 1) b (mem_range.mp hb) (by omega)

lemma geom_value {q : ℂ} {d g : ℕ} (hn : q ^ (d * g) = 1) :
    (∑ a ∈ range g, (q ^ (d ^ 2)) ^ a) =
      if q ^ (d ^ 2) = 1 then (g : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have hp : (q ^ (d ^ 2)) ^ g = 1 := by
      rw [← pow_mul, show d ^ 2 * g = d * g * d by ring, pow_mul, hn, one_pow]
    exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (by rw [hp, sub_self]))).resolve_right
      (sub_ne_zero.mpr h)

lemma evaluate {q : ℂ} {d g : ℕ} (hd : 0 < d) (hr : IsPrimitiveRoot (q ^ 2) d)
    (hq : q ≠ 0) (hn : q ^ (d * g) = 1) :
    moment q (d * g) 0 = if q ^ (d ^ 2) = 1 then
      (g : ℂ) * factors q (d - 1) 0 0 else 0 := by
  obtain _ | t := d
  · omega
  have hw : weight q t 0 ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    rw [zero_add]
    exact sub_ne_zero.mpr (Ne.symm (hr.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i)
      (Nat.succ_lt_succ (mem_range.mp hi))))
  have h := transfer hq hn t
  obtain ⟨h₁, h₂⟩ := terminal hr.pow_eq_one
  rw [blocks hr.pow_eq_one g t, blocks hr.pow_eq_one g (t + 1), h₁, h₂, geom_value hn] at h
  apply mul_left_cancel₀ hw
  rw [h, Nat.add_sub_cancel]
  split_ifs <;> ring

end
end QuadraticSum

open QuadraticSum

theorem OMA.solution : type_of% @OMA.S_mo_448610_c2.main := by
  intro n hn ε hε
  let d := n / n.gcd 4
  have hd : 0 < d :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 4)) (Nat.gcd_pos_of_pos_left 4 hn)
  have he : d * n.gcd 4 = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n 4)
  have hr : IsPrimitiveRoot ((ε ^ 2) ^ 2) d := by
    rw [← pow_mul, IsPrimitiveRoot.iff_orderOf, orderOf_pow' ε (by decide),
      IsPrimitiveRoot.iff_orderOf.mp hε]
  have hp : (ε ^ 2) ^ (d * n.gcd 4) = 1 := by
    rw [he, ← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
  have h := evaluate hd hr (pow_ne_zero 2 (hε.ne_zero hn.ne')) hp
  rw [he] at h
  refine Eq.trans ?_ h
  simp only [moment, weight, range_zero, prod_empty, mul_one, pow_mul]
