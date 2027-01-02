import OMAReductions.R_mo_370047_R1_H2_R1

/-!
Eliminate all 13 odd non-square, non-squarefree inputs x <= 200 by explicit prime-power
evaluation of sigma 1 (sigma 1 (x ^ 2)), and split x > 200 by divisibility by 3.
-/

namespace OMA.R_mo_370047_R1_H2_R1_H1_R1

open ArithmeticFunction

private lemma sigma_pp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 < p := hp.one_lt
  have hgeom : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) = p ^ (e + 1) - 1 := by
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ (e + 1) by exact Nat.one_le_pow _ _ (by omega)]
    induction e with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  exact Nat.eq_div_of_mul_eq_left (by omega : p - 1 ≠ 0) hgeom

private def isSqFreeB (n : ℕ) : Bool :=
  (List.range 15).all (fun d => d < 2 || n % (d * d) != 0)

private lemma squarefree_of_isSqFreeB {n : ℕ} (hn : 0 < n) (hle : n ≤ 200)
    (h : isSqFreeB n = true) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp_lt : p < 15 := by
    by_contra hge
    have h15 : 15 ≤ p := by omega
    have hsq : 15 * 15 ≤ p * p := Nat.mul_le_mul h15 h15
    have hle_n : p * p ≤ n := Nat.le_of_dvd hn hdvd
    omega
  have hall := List.all_eq_true.mp h p (List.mem_range.mpr hp_lt)
  have hmod : n % (p * p) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp [show ¬ (p < 2) by omega, hmod] at hall

private def badSet : List ℕ := [27, 45, 63, 75, 99, 117, 125, 135, 147, 153, 171, 175, 189]
private def sqSet : List ℕ := [9, 25, 49, 81, 121, 169]

private lemma check_le_200 :
    (List.range 201).all (fun x =>
      x % 2 == 0 || x ≤ 1 || x ∈ sqSet || x ∈ badSet || isSqFreeB x) = true := by
  decide +kernel

private lemma case_27 : sigma 1 (sigma 1 (27 ^ 2)) ≠ 2 * 27 * sigma 1 27 := by
  have hsx : sigma 1 27 = 40 := by
    have h : 27 = 3 ^ 3 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 3)]; norm_num
  have hy : sigma 1 (27 ^ 2) = 1093 := by
    have h : 27 ^ 2 = 3 ^ 6 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 3)]; norm_num
  have hsy : sigma 1 1093 = 1094 := by
    have h : 1093 = 1093 ^ 1 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 1093)]; norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_45 : sigma 1 (sigma 1 (45 ^ 2)) ≠ 2 * 45 * sigma 1 45 := by
  have hsx : sigma 1 45 = 78 := by
    have h : 45 = 3 ^ 2 * (5 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (5 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    norm_num
  have hy : sigma 1 (45 ^ 2) = 3751 := by
    have h : 45 ^ 2 = 3 ^ 4 * (5 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (5 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    norm_num
  have hsy : sigma 1 3751 = 4256 := by
    have h : 3751 = 11 ^ 2 * (31 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 2) (31 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [sigma_pp (by norm_num : Nat.Prime 31)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_63 : sigma 1 (sigma 1 (63 ^ 2)) ≠ 2 * 63 * sigma 1 63 := by
  have hsx : sigma 1 63 = 104 := by
    have h : 63 = 3 ^ 2 * (7 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (7 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hy : sigma 1 (63 ^ 2) = 6897 := by
    have h : 63 ^ 2 = 3 ^ 4 * (7 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (7 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hsy : sigma 1 6897 = 10640 := by
    have h : 6897 = 3 ^ 1 * (11 ^ 2 * (19 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (11 ^ 2 * (19 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 2) (19 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_75 : sigma 1 (sigma 1 (75 ^ 2)) ≠ 2 * 75 * sigma 1 75 := by
  have hsx : sigma 1 75 = 124 := by
    have h : 75 = 3 ^ 1 * (5 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (5 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    norm_num
  have hy : sigma 1 (75 ^ 2) = 10153 := by
    have h : 75 ^ 2 = 3 ^ 2 * (5 ^ 4) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (5 ^ 4))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    norm_num
  have hsy : sigma 1 10153 = 12096 := by
    have h : 10153 = 11 ^ 1 * (13 ^ 1 * (71 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 1) (13 ^ 1 * (71 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13 ^ 1) (71 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    rw [sigma_pp (by norm_num : Nat.Prime 71)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_99 : sigma 1 (sigma 1 (99 ^ 2)) ≠ 2 * 99 * sigma 1 99 := by
  have hsx : sigma 1 99 = 156 := by
    have h : 99 = 3 ^ 2 * (11 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (11 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    norm_num
  have hy : sigma 1 (99 ^ 2) = 16093 := by
    have h : 99 ^ 2 = 3 ^ 4 * (11 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (11 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    norm_num
  have hsy : sigma 1 16093 = 21280 := by
    have h : 16093 = 7 ^ 1 * (11 ^ 2 * (19 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) (11 ^ 2 * (19 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 2) (19 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_117 : sigma 1 (sigma 1 (117 ^ 2)) ≠ 2 * 117 * sigma 1 117 := by
  have hsx : sigma 1 117 = 182 := by
    have h : 117 = 3 ^ 2 * (13 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (13 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    norm_num
  have hy : sigma 1 (117 ^ 2) = 22143 := by
    have h : 117 ^ 2 = 3 ^ 4 * (13 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (13 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    norm_num
  have hsy : sigma 1 22143 = 32984 := by
    have h : 22143 = 3 ^ 1 * (11 ^ 2 * (61 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (11 ^ 2 * (61 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 2) (61 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [sigma_pp (by norm_num : Nat.Prime 61)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_125 : sigma 1 (sigma 1 (125 ^ 2)) ≠ 2 * 125 * sigma 1 125 := by
  have hsx : sigma 1 125 = 156 := by
    have h : 125 = 5 ^ 3 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 5)]; norm_num
  have hy : sigma 1 (125 ^ 2) = 19531 := by
    have h : 125 ^ 2 = 5 ^ 6 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 5)]; norm_num
  have hsy : sigma 1 19531 = 19532 := by
    have h : 19531 = 19531 ^ 1 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 19531)]; norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_135 : sigma 1 (sigma 1 (135 ^ 2)) ≠ 2 * 135 * sigma 1 135 := by
  have hsx : sigma 1 135 = 240 := by
    have h : 135 = 3 ^ 3 * (5 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 3) (5 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    norm_num
  have hy : sigma 1 (135 ^ 2) = 33883 := by
    have h : 135 ^ 2 = 3 ^ 6 * (5 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 6) (5 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    norm_num
  have hsy : sigma 1 33883 = 35008 := by
    have h : 33883 = 31 ^ 1 * (1093 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (31 ^ 1) (1093 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 31)]
    rw [sigma_pp (by norm_num : Nat.Prime 1093)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_147 : sigma 1 (sigma 1 (147 ^ 2)) ≠ 2 * 147 * sigma 1 147 := by
  have hsx : sigma 1 147 = 228 := by
    have h : 147 = 3 ^ 1 * (7 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (7 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hy : sigma 1 (147 ^ 2) = 36413 := by
    have h : 147 ^ 2 = 3 ^ 2 * (7 ^ 4) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (7 ^ 4))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hsy : sigma 1 36413 = 39228 := by
    have h : 36413 = 13 ^ 1 * (2801 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13 ^ 1) (2801 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    rw [sigma_pp (by norm_num : Nat.Prime 2801)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_153 : sigma 1 (sigma 1 (153 ^ 2)) ≠ 2 * 153 * sigma 1 153 := by
  have hsx : sigma 1 153 = 234 := by
    have h : 153 = 3 ^ 2 * (17 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (17 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 17)]
    norm_num
  have hy : sigma 1 (153 ^ 2) = 37147 := by
    have h : 153 ^ 2 = 3 ^ 4 * (17 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (17 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 17)]
    norm_num
  have hsy : sigma 1 37147 = 40964 := by
    have h : 37147 = 11 ^ 2 * (307 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 2) (307 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [sigma_pp (by norm_num : Nat.Prime 307)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_171 : sigma 1 (sigma 1 (171 ^ 2)) ≠ 2 * 171 * sigma 1 171 := by
  have hsx : sigma 1 171 = 260 := by
    have h : 171 = 3 ^ 2 * (19 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (19 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    norm_num
  have hy : sigma 1 (171 ^ 2) = 46101 := by
    have h : 171 ^ 2 = 3 ^ 4 * (19 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 4) (19 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    norm_num
  have hsy : sigma 1 46101 = 68096 := by
    have h : 46101 = 3 ^ 1 * (11 ^ 2 * (127 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (11 ^ 2 * (127 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 2) (127 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [sigma_pp (by norm_num : Nat.Prime 127)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_175 : sigma 1 (sigma 1 (175 ^ 2)) ≠ 2 * 175 * sigma 1 175 := by
  have hsx : sigma 1 175 = 248 := by
    have h : 175 = 5 ^ 2 * (7 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) (7 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hy : sigma 1 (175 ^ 2) = 44517 := by
    have h : 175 ^ 2 = 5 ^ 4 * (7 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 4) (7 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 5)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hsy : sigma 1 44517 = 69120 := by
    have h : 44517 = 3 ^ 1 * (11 ^ 1 * (19 ^ 1 * (71 ^ 1))) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (11 ^ 1 * (19 ^ 1 * (71 ^ 1))))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 1) (19 ^ 1 * (71 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (19 ^ 1) (71 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    rw [sigma_pp (by norm_num : Nat.Prime 71)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_189 : sigma 1 (sigma 1 (189 ^ 2)) ≠ 2 * 189 * sigma 1 189 := by
  have hsx : sigma 1 189 = 320 := by
    have h : 189 = 3 ^ 3 * (7 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 3) (7 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hy : sigma 1 (189 ^ 2) = 62301 := by
    have h : 189 ^ 2 = 3 ^ 6 * (7 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 6) (7 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    norm_num
  have hsy : sigma 1 62301 = 87520 := by
    have h : 62301 = 3 ^ 1 * (19 ^ 1 * (1093 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (19 ^ 1 * (1093 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (19 ^ 1) (1093 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    rw [sigma_pp (by norm_num : Nat.Prime 1093)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma elim_le_200 {x : ℕ} (hx : Odd x) (hx1 : 1 < x) (hle : x ≤ 200)
    (hnsq : ¬ IsSquare x) (hnsqf : ¬ Squarefree x) :
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x := by
  have hmem := List.all_eq_true.mp check_le_200 x (List.mem_range.mpr (by omega))
  have hodd : x % 2 = 1 := Nat.odd_iff.mp hx
  have hnot_sq : x ∉ sqSet := by
    intro hm
    simp only [sqSet, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnsq ⟨3, by norm_num⟩
    · exact hnsq ⟨5, by norm_num⟩
    · exact hnsq ⟨7, by norm_num⟩
    · exact hnsq ⟨9, by norm_num⟩
    · exact hnsq ⟨11, by norm_num⟩
    · exact hnsq ⟨13, by norm_num⟩
  have hnot_sqf : isSqFreeB x = false := by
    cases hb : isSqFreeB x with
    | false => rfl
    | true => exact absurd (squarefree_of_isSqFreeB (by omega) hle hb) hnsqf
  have hbad : x ∈ badSet := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hnot_sqf, Bool.false_eq_true,
      or_false] at hmem
    rcases hmem with ((h0 | h1) | hs) | hb
    · omega
    · omega
    · exact absurd hs hnot_sq
    · exact hb
  simp only [badSet, List.mem_cons, List.not_mem_nil, or_false] at hbad
  rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_27
  · exact case_45
  · exact case_63
  · exact case_75
  · exact case_99
  · exact case_117
  · exact case_125
  · exact case_135
  · exact case_147
  · exact case_153
  · exact case_171
  · exact case_175
  · exact case_189

/-- Odd non-square, non-squarefree x > 200 divisible by 3. -/
def H1 : Prop := ∀ x : ℕ, 200 < x → Odd x → 3 ∣ x → ¬ IsSquare x → ¬ Squarefree x →
  ¬ IsSquare (sigma 1 (x ^ 2)) → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
  sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

/-- Odd non-square, non-squarefree x > 200 coprime to 3. -/
def H2 : Prop := ∀ x : ℕ, 200 < x → Odd x → ¬ 3 ∣ x → ¬ IsSquare x → ¬ Squarefree x →
  ¬ IsSquare (sigma 1 (x ^ 2)) → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
  sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

theorem main : H1 → H2 → OMA.R_mo_370047_R1_H2_R1.H1 := by
  intro h1 h2 x hx hx1 hnsq hnsqf hy hdef
  by_cases hle : x ≤ 200
  · exact elim_le_200 hx hx1 hle hnsq hnsqf
  · by_cases h3 : 3 ∣ x
    · exact h1 x (by omega) hx h3 hnsq hnsqf hy hdef
    · exact h2 x (by omega) hx h3 hnsq hnsqf hy hdef

end OMA.R_mo_370047_R1_H2_R1_H1_R1
