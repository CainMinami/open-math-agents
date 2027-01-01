import OMAStatements.S_mo_510424_c2

open Finset OMA.S_mo_510424_c2

private lemma diagonal {a j x : ℕ} (hj : 2 ≤ j) (hx : x < (a+2).choose 2) :
    x < (a+j).choose j := by
  have h (i : ℕ) : (a+i).choose i = (a+i).choose a := by
    simpa using Nat.choose_symm (show a ≤ a+i by omega)
  rw [h] at hx ⊢
  exact hx.trans_le (Nat.choose_le_choose a (by omega))

private lemma descend {a M x : ℕ} (hm : M ≤ a) (hx : x < (a+2).choose 2)
    (hx' : 1 < x) (j : ℕ) :
    walk M (a+(j+1)) (j+1) x = walk M (a+1) 1 x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := diagonal (j := j+1+1) (by omega) hx
    rw [← Nat.add_assoc] at h
    rw [← Nat.add_assoc, walk, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ih

private lemma units (m b : ℕ) (hb : 1 < b) (i : ℕ) :
    walk (m+1) (m+i) 0 (b+i) = b := by
  induction i with
  | zero =>
    cases m <;> simp [walk]
  | succ i ih =>
    rw [← Nat.add_assoc m i 1, walk, if_neg (by omega), if_neg (by omega), if_pos (by simp; omega)]
    simpa using ih

/- 在第 N-k+1 行取第 1 列，余下 k。下一行跳到第 0 列，
再扣除 N-k-M 个单位项，恰好到达第 M-1 行。 -/
private lemma computeR {t k : ℕ} (ht : 3 ≤ t) (lo : 4*t ≤ k) (hi : k ≤ 6*t) :
    12*t+2 < (12*t+1).choose k ∧
    remainder (12*t+1) k (5*t) (12*t+2) = 2*k+5*t-(12*t+1) := by
  let a := 12*t+1-k
  have ha : 6*t+1 ≤ a := by unfold a; omega
  have hx : 12*t+2 < (a+2).choose 2 := by
    rw [Nat.choose_two_right, show a+2-1 = a+1 by omega]
    have : 2*(12*t+3) ≤ (a+2)*(a+1) := by nlinarith
    omega
  constructor
  · simpa [show a+k = 12*t+1 by unfold a; omega] using
      diagonal (j := k) (by omega) hx
  unfold remainder
  rw [show 12*t+1-1 = a+(k-2+1) by unfold a; omega,
      show k-1 = k-2+1 by omega, descend (by omega) hx (by omega)]
  have hak : a+k = 12*t+1 := by unfold a; omega
  rw [walk, if_neg (by omega), if_neg (by omega), Nat.choose_one_right,
    if_pos (by omega), show 12*t+2-(a+1) = k by omega]
  obtain ⟨n, hn⟩ : ∃ n, a = n+1 := ⟨a-1, by omega⟩
  rw [hn, walk, if_neg (by omega), if_neg (by omega), Nat.choose_one_right,
      if_neg (by omega)]
  let b := 2*k+5*t-(12*t+1)
  have hu := units (5*t-1) b (by unfold b; omega) (a-5*t)
  rw [show 5*t-1+1 = 5*t by omega, show 5*t-1+(a-5*t) = n by omega,
      show b+(a-5*t) = k by unfold b; omega] at hu
  exact hu

private lemma advance {n : ℕ} (i : Fin (n+1)) (hi : i.val < n) :
    (Equiv.addRight (1 : Fin (n+1)) i).val = i.val+1 := by
  change (i+1).val = _
  rw [Fin.val_add_one, if_neg]
  intro e
  rw [e, Fin.val_last] at hi
  omega

private lemma ratio {n k c : ℕ} (h : c*(k+1) ≤ n-k) :
    c*n.choose k ≤ n.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, Nat.mul_comm c, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

/- L 只保留左半边，G 只保留区间 [4t,6t)。左尾的权重每步至少翻倍，
中点权重至多为前一项的两倍。对逐点不等式求和时，循环移位保持总和。 -/
private lemma bulk {t n : ℕ} (ht : 3 ≤ t) (hn : n = 12*t+1) :
    2^n ≤ 12 * ∑ i : Fin (n+1) with 4*t ≤ i.val ∧ i.val < 6*t, n.choose i.val := by
  let w (i : Fin (n+1)) := n.choose i.val
  let L (i : Fin (n+1)) := if i.val ≤ 6*t then w i else 0
  let G (i : Fin (n+1)) := if 4*t ≤ i.val ∧ i.val < 6*t then w i else 0
  let e := Equiv.addRight (1 : Fin (n+1))
  have sym : ∑ i, w i ≤ (∑ i, L i) + ∑ i, L i := by
    conv_rhs => rhs; rw [← Equiv.sum_comp Fin.revPerm L]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i.val ≤ 6*t
    · simp [L, hi]
    change w i ≤ L i + L i.rev
    have hr : i.rev.val ≤ 6*t := by rw [Fin.val_rev]; omega
    have he : w i.rev = w i := by
      unfold w
      rw [Fin.val_rev, show n+1-(i.val+1) = n-i.val by omega, Nat.choose_symm (by omega)]
    simp only [L, if_neg hi, if_pos hr, he, zero_add, le_refl]
  have pt (i : Fin (n+1)) :
      2*L i ≤ L (e i) + 2*G i + 4*G (e.symm i) := by
    by_cases hi : i.val ≤ 6*t
    · rw [show L i = w i by simp [L, hi]]
      by_cases h : i.val < 4*t
      · have hv : (e i).val = i.val+1 := advance i (by omega)
        have H : 2*w i ≤ L (e i) := by
          simp only [L, w, hv, if_pos (show i.val+1 ≤ 6*t by omega)]
          exact ratio (by omega)
        omega
      by_cases h' : i.val < 6*t
      · rw [show G i = w i by simp [G, h', show 4*t ≤ i.val by omega]]
        omega
      let j : Fin (n+1) := ⟨i.val-1, by omega⟩
      have hj : j.val = i.val-1 := rfl
      have ej : e.symm i = j := by
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext ((advance j (by omega)).trans (by omega)).symm
      rw [ej, show G j = w j by simp [G, show 4*t ≤ j.val by omega, show j.val < 6*t by omega]]
      have H : w i ≤ 2*w j := by
        unfold w
        rw [show i.val = j.val+1 by omega]
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j.val)
        rw [Nat.choose_succ_right_eq, Nat.mul_comm 2, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    · simp [L, hi]
  have H := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      Equiv.sum_comp e L, Equiv.sum_comp e.symm G] at H
  have total : ∑ i, w i = 2^n := by
    unfold w
    rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]
  rw [sum_filter]
  change 2^n ≤ 12 * ∑ i, G i
  omega

private lemma selectParity {t n : ℕ} (ht : 3 ≤ t) (hn : n = 12*t+1) :
    ∃ (K : Finset (Fin (n+1))) (p : ℕ),
      (∀ i ∈ K, 4*t ≤ i.val ∧ i.val < 6*t ∧ i.val % 2 = p) ∧
      2^n ≤ 24 * ∑ i ∈ K, n.choose i.val := by
  let S := univ.filter (fun i : Fin (n+1) => 4*t ≤ i.val ∧ i.val < 6*t)
  let P := fun i : Fin (n+1) => i.val % 2 = 0
  let w := fun i : Fin (n+1) => n.choose i.val
  have H : 2^n ≤ 12 * ∑ i ∈ S, w i := bulk ht hn
  rw [← sum_filter_add_sum_filter_not S P w] at H
  have splitBound {a b c : ℕ} (h : c ≤ 12*(a+b)) : c ≤ 24*a ∨ c ≤ 24*b := by omega
  rcases splitBound H with h | h
  · refine ⟨S.filter P, 0, ?_, h⟩
    intro i hi
    simp only [S, P, mem_filter, mem_univ, true_and] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  · refine ⟨S.filter (fun i => ¬ P i), 1, ?_, h⟩
    intro i hi
    simp only [S, P, mem_filter, mem_univ, true_and] at hi
    exact ⟨hi.1.1, hi.1.2, by omega⟩

private lemma large {n : ℕ} (K : Finset (Fin (n+1)))
    (h : 2^n ≤ 24 * ∑ i ∈ K, n.choose i.val) : 1/25 < mass n K := by
  have H : (2:ℝ)^n ≤ 24 * ∑ i ∈ K, (n.choose i.val : ℝ) := by exact_mod_cast h
  unfold mass
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).2
  linarith [show (0:ℝ) < 2^n by positivity]

theorem OMA.solution : type_of% @OMA.S_mo_510424_c2.main := by
  refine ⟨1/25, 3, by norm_num, by norm_num, Set.infinite_of_forall_exists_gt ?_⟩
  intro a
  let t := a+3
  have ht : 3 ≤ t := by unfold t; omega
  let n := 12*t+1
  obtain ⟨K, p, hk, hw⟩ := selectParity (n := n) ht rfl
  let e := Equiv.addRight (1 : Fin (n+1))
  have hn : n = 12*t+1 := rfl
  have he (i) (hi : i ∈ K) : (e i).val = i.val+1 :=
    advance i (by have := hk i hi; omega)
  refine ⟨5*t, ⟨by omega, n, 12*t+2, by omega, by omega, e, K, ?_, ?_, ?_⟩,
    by unfold t; omega⟩
  · rw [disjoint_left]
    intro i hi him
    obtain ⟨j, hj, rfl⟩ := mem_image.mp him
    have h₁ := hk _ hi
    have h₂ := hk j hj
    rw [he j hj] at h₁
    omega
  · refine lt_min (large K hw) (large _ ?_)
    rw [sum_image e.injective.injOn]
    apply hw.trans
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro i hi
    rw [he i hi]
    have h := hk i hi
    simpa using ratio (n := n) (k := i.val) (c := 1) (by omega)
  · intro i hi
    obtain ⟨lo, up, _⟩ := hk i hi
    rw [he i hi]
    obtain ⟨hx, hr⟩ := computeR ht lo (by omega)
    obtain ⟨hx', hr'⟩ := computeR (k := i.val+1) ht (by omega) (by omega)
    refine ⟨hx, hx', ?_, -1, 1, by decide, by decide, by norm_num, ?_⟩
    · push_cast
      rw [add_sub_cancel_left]
      norm_num
    · have hd : remainder n (i.val+1) (5*t) (12*t+2) =
          remainder n i.val (5*t) (12*t+2) + 2 := by
        unfold n
        rw [hr, hr']
        omega
      rw [hd]
      push_cast
      constructor <;> linarith
