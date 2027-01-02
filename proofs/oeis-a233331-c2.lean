import OMAStatements.S_oeis_a233331_c2

namespace OMA.S_oeis_a233331_c2

open Finset PowerSeries

/- 先按四元群的轨道分组求和。每个轨道的稳定子大小之和为 4。 -/

private def weight (p : Candidate) : ℕ :=
  1 + (if halfTurn p = p then 1 else 0) + (if mirror p = p then 1 else 0) +
    (if halfTurn (mirror p) = p then 1 else 0)

private lemma invariant {p q : Candidate} (h : q ∈ fourImages p) :
    fourImages q = fourImages p ∧ weight q = weight p := by
  simp only [fourImages, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    exact ⟨by ext; simp [fourImages, halfTurn, mirror, or_assoc, or_comm, or_left_comm],
      by simp [weight, halfTurn, mirror, Prod.ext_iff, eq_comm, and_comm]⟩

private lemma mass (p : Candidate) : ∑ q ∈ fourImages p, weight q = 4 := by
  rw [sum_const_nat fun q h => (invariant h).2]
  simp only [fourImages, weight, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton]
  split_ifs <;> grind [halfTurn, mirror, Prod.swap]

private lemma closed {n k : ℕ} {p q : Candidate}
    (hp : p ∈ cores n k) (hq : q ∈ fourImages p) : q ∈ cores n k := by
  simp only [fourImages, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp [cores, halfTurn, mirror] at * <;> omega

private lemma burnside (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    4 * T n k = (cores n k).card +
      ((cores n k).filter fun p => halfTurn p = p).card +
      ((cores n k).filter fun p => mirror p = p).card +
      ((cores n k).filter fun p => halfTurn (mirror p) = p).card := by
  have h : ∑ p ∈ cores n k, weight p = ((cores n k).image fourImages).card * 4 := by
    rw [← sum_fiberwise_of_maps_to fun p => mem_image_of_mem fourImages]
    refine sum_const_nat fun u hu => ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [← mass p]
    congr 1
    ext q
    rw [mem_filter]
    exact ⟨fun h => h.2 ▸ by simp [fourImages], fun hq => ⟨closed hp hq, (invariant hq).1⟩⟩
  rw [T, if_pos ⟨hk, hn.le⟩, show orbit n k = fourImages from funext fun _ => if_neg hn.ne',
    mul_comm, ← h]
  simp [weight, sum_add_distrib]

/- 在边长为 m+1 的整数点方阵中切去一个角。 -/

private def box (t m : ℕ) := Icc t m ×ˢ Icc t m

private def triangle (h : ℕ) := (range h).biUnion antidiagonal

private def cut (m k t : ℕ) :=
  (box t m).filter fun p => p.1 + p.2 ≤ m + k

private lemma box_card (t m : ℕ) : (box t m).card = (m+1-t)^2 := by
  simp [box, sq]

private lemma triangle_card (h : ℕ) : (triangle h).card * 2 = h * (h+1) := by
  induction h with
  | zero => rfl
  | succ n ih =>
    rw [show triangle (n+1) = antidiagonal n ∪ triangle n by simp [triangle, range_add_one],
      card_union_of_disjoint, Nat.card_antidiagonal]
    · linarith
    · refine disjoint_left.2 fun p h h' => ?_
      simp [triangle] at h h'
      omega

private lemma cut_card (m k t : ℕ) (ht : t ≤ k) :
    (cut m k t).card + (triangle (m-k)).card = (m+1-t)^2 := by
  rw [← box_card, ← card_filter_add_card_filter_not (s := box t m) fun p => p.1+p.2 ≤ m+k, cut]
  congr 1
  apply card_nbij' (fun p => (m-p.1, m-p.2)) (fun p => (m-p.1, m-p.2))
  all_goals
    rintro ⟨a,b⟩ hp
    simp [box, triangle] at *
    omega

/- 先对两个 (n-k) 角分别计数，再容斥排除两个 k 角的重叠。
若某个小角不合法，其两侧坐标之和小于 k-2，另外两坐标可自由选取。 -/

private def base (m k : ℕ) := cut m k 0 ×ˢ cut m k 0
private def badA (m k : ℕ) := (base m k).filter fun p => p.1.2 + p.2.1 < k-2
private def badB (m k : ℕ) := (base m k).filter fun p => p.2.2 + p.1.1 < k-2

private def cross : Candidate ≃ Candidate :=
  ⟨fun p => ((p.1.2,p.2.1),(p.2.2,p.1.1)), fun p => ((p.2.2,p.1.1),(p.1.2,p.2.1)),
    fun _ => rfl, fun _ => rfl⟩

private lemma count_all (m k : ℕ) (hm : k ≤ m) :
    (cores (m+2) k).card + 2 * ((triangle (k-2)).card * (m+1)^2) =
      (cut m k 0).card^2 + (triangle (k-2)).card^2 := by
  obtain ⟨ha, hb, hi⟩ : (badA m k).card = (triangle (k-2) ×ˢ box 0 m).card ∧
      (badB m k).card = (box 0 m ×ˢ triangle (k-2)).card ∧
      (badA m k ∩ badB m k).card = (triangle (k-2) ×ˢ triangle (k-2)).card := by
    refine ⟨card_equiv cross ?_, card_equiv cross ?_, card_equiv cross ?_⟩
    all_goals
      intro p
      simp [badA, badB, base, cut, box, triangle, cross]
      omega
  have hd := card_sdiff_add_card_eq_card
    (union_subset (filter_subset _ _) (filter_subset _ _) : badA m k ∪ badB m k ⊆ base m k)
  have hu := card_union_add_card_inter (badA m k) (badB m k)
  rw [show base m k \ (badA m k ∪ badB m k) = cores (m+2) k by
    ext p
    simp [cores, badA, badB, base, cut, box]
    omega] at hd
  simp only [hi, ha, hb, base, card_product, box_card, Nat.sub_zero] at hd hu
  linarith

/- 三个非恒等变换的固定点，各由两个自由坐标确定。 -/
private lemma count_half (m k : ℕ) (hm : k ≤ m) :
    ((cores (m+2) k).filter fun p => halfTurn p = p).card +
      (triangle (k-2)).card = (cut m k 0).card := by
  have hs : triangle (k-2) ⊆ cut m k 0 := by
    rintro ⟨a,b⟩ hp
    simp [triangle, cut, box] at hp ⊢
    omega
  rw [← card_sdiff_add_card_eq_card hs]
  congr 1
  apply card_nbij' Prod.fst (fun p => (p,p))
  all_goals
    intro p hp
    simp [cores, halfTurn, triangle, cut, box, Prod.ext_iff] at hp ⊢ <;> omega

private lemma count_mirror (m k : ℕ) (hm : k ≤ m) :
    ((cores (m+2) k).filter fun p => mirror p = p).card +
      (triangle (k-2)).card = ((m+2+k)/2)^2 := by
  have hs : triangle (k-2) ⊆ box 0 ((m+k)/2) := by
    rintro ⟨a,b⟩ hp
    simp [triangle, box] at hp ⊢
    omega
  rw [show (m+2+k)/2 = (m+k)/2+1-0 by omega, ← box_card, ← card_sdiff_add_card_eq_card hs]
  congr 1
  apply card_nbij' (fun p => (p.1.1,p.2.1)) (fun p => ((p.1,p.1),(p.2,p.2)))
  all_goals
    rintro ⟨_,_⟩ hp
    simp [cores, mirror, triangle, box, Prod.ext_iff] at hp ⊢ <;> omega

private lemma count_other (m k : ℕ) :
    ((cores (m+2) k).filter fun p => halfTurn (mirror p) = p).card =
      (cut m k ((k-1)/2)).card := by
  apply card_nbij' Prod.fst (fun p => (p,p.swap))
  all_goals
    intro p hp
    simp [cores, halfTurn, mirror, cut, box, Prod.ext_iff] at hp ⊢ <;> omega

/- 合并四种计数。唯一涉及 n 的取整项为 ⌊(n+k)/2⌋ 的平方。 -/
private def shape (k : ℕ) (x r : ℚ) : ℚ :=
  let q : ℚ := (triangle (k-2)).card
  let t : ℚ := ((k-1)/2 : ℕ)
  let u := (x-2-k)*(x-1-k)/2
  let p := (x-1)^2-u
  (p^2 + q^2 - 2*(q*(x-1)^2) + (p-q) + (r^2-q) + ((x-1-t)^2-u))/4

private def value (k n : ℕ) := shape k n ((n+k)/2 : ℕ)

private lemma count_large (k n : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    (T n k : ℚ) = value k n := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have hm : k ≤ m := by omega
  have hb := burnside (m+2) k hk hn
  rw [count_other] at hb
  have ha := count_all m k hm
  have hr := count_half m k hm
  have hs := count_mirror m k hm
  have hc := cut_card m k 0 k.zero_le
  have ht := cut_card m k ((k-1)/2) (by omega)
  have hu := triangle_card (m-k)
  rw [← Nat.cast_inj (R := ℚ)] at hb ha hr hs hc ht hu
  push_cast [Nat.cast_sub hm, Nat.cast_sub (show (k-1)/2 ≤ m+1 by omega), Nat.sub_zero]
    at hb ha hr hs hc ht hu
  rw [eq_sub_of_add_eq hc] at ha hr
  rw [eq_div_of_mul_eq two_ne_zero hu] at ha hr ht
  push_cast [value, shape]
  linear_combination (hb + ha + hr + hs + ht) / 4

private lemma count_first (n : ℕ) : (T n 1 : ℚ) = value 1 n := by
  by_cases hn : 2 < n
  · exact count_large 1 n le_rfl hn
  interval_cases n <;> norm_num [value, shape, triangle] <;> rfl

/- 同一奇偶类中每前进两行，取整后的参数增加 1。
代入分母的七阶差分时，两类的常数余项也相消。 -/
private lemma recurrence (k n : ℕ) :
    value k (n+7) - 3*value k (n+6) + value k (n+5) + 5*value k (n+4) -
      5*value k (n+3) - value k (n+2) + 3*value k (n+1) - value k n = 0 := by
  simp only [value, show ∀ i, (n+(i+2)+k)/2 = (n+i+k)/2+1 from fun _ => by omega, add_zero]
  push_cast [shape]
  ring

private lemma high_coeff (k n : ℕ) (hk : 1 ≤ k) (h : k = 1 ∨ 2*k < n) :
    coeff (n+7) (column k * denominator) = 0 := by
  have he : ∀ i, n ≤ i → (T i k : ℚ) = value k i := by
    intro i hi
    rcases h with rfl | hn
    · exact count_first i
    · exact count_large k i hk (by omega)
  simp only [denominator, pow_succ, pow_zero, one_mul, ← mul_assoc, mul_add, mul_sub, mul_one,
    map_add, map_sub, coeff_succ_mul_X, column, coeff_mk]
  simp (disch := omega) only [he]
  linear_combination recurrence k n

private lemma first_series :
    column 1 * denominator = X^2 * (1 + 4*X + X^2) := by
  rw [show (X^2 * (1 + 4*X + X^2) : PowerSeries ℚ) = X^2 + C 4 * X^3 + X^4 by
    rw [map_ofNat]; ring]
  ext d
  simp only [map_add, coeff_C_mul, coeff_X_pow]
  by_cases hd : 7 ≤ d
  · obtain ⟨n,rfl⟩ := le_iff_exists_add'.1 hd
    simp [high_coeff 1 n le_rfl (Or.inl rfl)]
  · interval_cases d <;>
      simp [denominator, pow_succ, ← mul_assoc, mul_add, mul_sub, column, count_first] <;>
      norm_num [value, shape, triangle]

private lemma first_offset (i : ℕ) : (T (i+2) 1 : ℚ) = A233329 i := by
  simpa only [mul_assoc, PowerSeries.mul_inv_cancel denominator (by simp [denominator]), mul_one,
    coeff_X_pow_mul, column, coeff_mk, A233329] using
    congrArg (coeff (i+2) <| · * denominator⁻¹) first_series

private lemma all_columns (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : Polynomial ℚ, column k * denominator = (G : PowerSeries ℚ) := by
  refine ⟨trunc (2*k+8) (column k * denominator), ?_⟩
  ext d
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · obtain ⟨n,rfl⟩ : ∃ n, d = n+7 := ⟨d-7, by omega⟩
    exact high_coeff k n hk (Or.inr (by omega))

end OMA.S_oeis_a233331_c2

open OMA.S_oeis_a233331_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233331_c2.main :=
  ⟨first_series, first_offset, all_columns⟩
