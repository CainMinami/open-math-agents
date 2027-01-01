import OMAStatements.S_oeis_a270923
import Mathlib.Tactic

open OMA.S_oeis_a270923 Filter Topology Finset

namespace IntegerPartGrowth

private lemma cubeBound (r : ℕ) : r^3 ≤ 3^r := by
  match r with
  | 0 | 1 | 2 => decide
  | k+3 =>
    induction k with
    | zero => decide
    | succ k ih =>
      change (k+4)^3 ≤ 3^(k+3+1)
      rw [pow_succ (3:ℕ) (k+3)]
      nlinarith only [ih,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]

private lemma multiBound (t m : ℕ) : Nat.multichoose t m ≤ t^m := by
  induction m generalizing t with
  | zero => simp
  | succ m hm =>
    induction t with
    | zero => simp
    | succ t ht =>
      rw [Nat.multichoose_succ_succ]
      calc
        _ ≤ t^(m+1)+(t+1)^m := Nat.add_le_add ht (hm (t+1))
        _ ≤ (t+1)^m*t+(t+1)^m := by
          rw [pow_succ]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by omega) m)) _
        _ = _ := by rw [pow_succ]; ring

private lemma factorBound (t m n : ℕ) (hm : m≤n) : factor t m ≤ (n+1)*t^m := by
  unfold factor
  calc
    _ ≤ ∑ _j ∈ range (m+1), t^m := by
      apply sum_le_sum
      intro j hj
      have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
      calc
        _ ≤ t^j*t^(m-j) := Nat.mul_le_mul (Nat.choose_le_pow t j) (multiBound t (m-j))
        _ = t^m := by rw [←pow_add,show j+(m-j)=m by omega]
    _ = (m+1)*t^m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private lemma sizeBound (k n m : ℕ) :
    ((k:ℝ)^n)^m ≤ (3:ℝ)^(((k*m:ℕ):ℝ)*(n:ℝ)/3) := by
  have intMax : (k:ℝ) ≤ 3^((k:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3)]
    rw [show (k:ℝ)/3*((3:ℕ):ℝ)=k by ring,Real.rpow_natCast]
    exact_mod_cast cubeBound k
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (by positivity) intMax (n*m)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3)]
  push_cast
  congr 1
  ring

private lemma productBound {n : ℕ} (m : Fin n → Fin (n+1)) (hm : m ∈ multiplicities n) :
    (∏ i : Fin n, (factor ((i.val+1)^n) (m i).val:ℝ)) ≤
      ((n:ℝ)+1)^n * 3^((n:ℝ)^2/3) := by
  let deg (i : Fin n) : ℝ := ((i.val+1)*(m i).val:ℕ)
  have total : (∑ i, deg i) = (n:ℝ) := by
    dsimp [deg]
    exact_mod_cast (mem_filter.mp hm).2
  refine (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (g := fun i => ((n:ℝ)+1)*3^(deg i*n/3)) ?_).trans_eq ?_
  · intro i _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sizeBound (i.val+1) n (m i).val) (by positivity : (0:ℝ)≤n+1))
    exact_mod_cast factorBound ((i.val+1)^n) (m i).val n (by omega)
  · rw [prod_mul_distrib, ←Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<3)]
    simp [←sum_div, ←sum_mul, total, sq]

private lemma upper (n : ℕ) :
    (term n:ℝ) ≤ ((n:ℝ)+1)^(2*n)*3^((n:ℝ)^2/3) := by
  unfold term
  push_cast
  refine (sum_le_card_nsmul _ _ _ fun m hm => productBound m hm).trans ?_
  rw [nsmul_eq_mul, two_mul, pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := card_le_univ (multiplicities n)
  simp [Fintype.card_fun] at h
  exact_mod_cast h

private lemma strictGap : (3:ℝ)^((1:ℝ)/3) < Real.exp (Real.exp (-1)) := by
  have h : 1 < 3 / Real.exp 1 := (lt_div_iff₀ (Real.exp_pos 1)).mpr (by simpa using Real.exp_one_lt_three)
  have lg := Real.log_lt_sub_one_of_pos (by positivity : 0 < 3 / Real.exp 1) (ne_of_gt h)
  rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne',Real.log_exp] at lg
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),Real.exp_lt_exp,Real.exp_neg]
  rw [div_eq_mul_inv] at lg
  linarith only [lg]

end IntegerPartGrowth

open IntegerPartGrowth

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270923.main) := by
  intro proposed
  have high : Tendsto (fun n : ℕ => ((n:ℝ)^(1/(n:ℝ)))^4 * (3:ℝ)^((1:ℝ)/3))
      atTop (𝓝 ((3:ℝ)^((1:ℝ)/3))) := by
    simpa [Function.comp_def] using ((tendsto_rpow_div.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 4).mul_const ((3:ℝ)^((1:ℝ)/3))
  apply strictGap.not_ge
  refine le_of_tendsto_of_tendsto proposed high ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ)<n := by linarith
  have h : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith
  refine (Real.rpow_le_rpow (by positivity) (upper n) (by positivity : (0:ℝ)≤1/(n:ℝ)^2)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ←Real.rpow_mul (by norm_num : (0:ℝ)≤3),
    show (n:ℝ)^2/3*(1/(n:ℝ)^2)=1/3 by field_simp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  grw [h]
  rw [←pow_mul, ←Real.rpow_natCast_mul p.le, ←Real.rpow_mul_natCast p.le]
  congr 1
  push_cast
  field_simp
  norm_num
