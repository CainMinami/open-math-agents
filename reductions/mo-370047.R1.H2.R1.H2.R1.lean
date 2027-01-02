import OMAReductions.R_mo_370047_R1_H2_R1

/-!
Eliminate all odd squarefree inputs x <= 200 (verifying sigma 1 (x ^ 2) is squarefree outside
8 explicit cases, each discharged by prime-power evaluation), and split x > 200 into prime vs composite.
-/

namespace OMA.R_mo_370047_R1_H2_R1_H2_R1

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
      ring
  exact Nat.eq_div_of_mul_eq_left (by omega : p - 1 ≠ 0) hgeom

private def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | k + 1, d => if n % d == 0 then d else minFacAux n k (d + 1)

private lemma minFacAux_spec (n : ℕ) :
    ∀ k d : ℕ, 2 ≤ d → d ≤ n → n ≤ d + k →
      (∀ t, 2 ≤ t → t < d → ¬ t ∣ n) →
      (minFacAux n k d).Prime ∧ minFacAux n k d ∣ n
  | 0, d, hd, hle, hge, hno => by
    have heq : d = n := by omega
    subst heq
    simp only [minFacAux]
    refine ⟨Nat.prime_def.mpr ⟨by omega, fun t ht => ?_⟩, dvd_refl _⟩
    by_cases ht1 : t = 1
    · left; exact ht1
    · by_cases htn : t = d
      · right; exact htn
      · have hle_t : t ≤ d := Nat.le_of_dvd (by omega) ht
        have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
        exact absurd ht (hno t (by omega) (by omega))
  | k + 1, d, hd, hle, hge, hno => by
    simp only [minFacAux]
    split
    · rename_i hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      refine ⟨Nat.prime_def.mpr ⟨by omega, fun t ht => ?_⟩, hdvd⟩
      by_cases ht1 : t = 1
      · left; exact ht1
      · by_cases htd : t = d
        · right; exact htd
        · have hle_t : t ≤ d := Nat.le_of_dvd (by omega) ht
          have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
          exact absurd (dvd_trans ht hdvd) (hno t (by omega) (by omega))
    · rename_i hmod
      have hndvd : ¬ d ∣ n := by
        intro hdvd
        exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      have hd_lt : d < n := by
        by_contra hge'
        have : d = n := by omega
        subst this; exact hndvd (dvd_refl _)
      exact minFacAux_spec n k (d + 1) (by omega) (by omega) (by omega) (fun t ht2 htd => by
        by_cases heq : t = d
        · subst heq; exact hndvd
        · exact hno t ht2 (by omega))

/-- Computes sigma 1 (x ^ 2) for squarefree x by peeling its smallest prime factor. -/
private def sigmaSqSF : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | _ + 1, 1 => 1
  | k + 1, n =>
    let p := minFacAux n n 2
    (p * p + p + 1) * sigmaSqSF k (n / p)

private lemma sigmaSqSF_eq : ∀ k n : ℕ, n < 2 ^ k → Squarefree n → sigmaSqSF k n = sigma 1 (n ^ 2)
  | 0, n, hlt, hsf => by
    have : n = 0 := by simp at hlt; omega
    subst this; exact absurd hsf (by simp)
  | k + 1, 0, _, hsf => absurd hsf (by simp)
  | k + 1, 1, _, _ => by simp [sigmaSqSF]
  | k + 1, n + 2, hlt, hsf => by
    simp only [sigmaSqSF]
    set p := minFacAux (n + 2) (n + 2) 2
    have hspec := minFacAux_spec (n + 2) (n + 2) 2 (by omega) (by omega) (by omega) (fun t ht2 hlt => by omega)
    have hp : p.Prime := hspec.1
    have hpdvd : p ∣ n + 2 := hspec.2
    have hmul : p * ((n + 2) / p) = n + 2 := Nat.mul_div_cancel' hpdvd
    have hsf_mul : Squarefree (p * ((n + 2) / p)) := hmul.symm ▸ hsf
    have hcop : Nat.Coprime p ((n + 2) / p) := (Nat.squarefree_mul_iff.mp hsf_mul).1
    have hsf_q : Squarefree ((n + 2) / p) := (Nat.squarefree_mul_iff.mp hsf_mul).2.2
    have hq_lt : (n + 2) / p < 2 ^ k := by
      have hp2 : 2 ≤ p := hp.two_le
      have hdiv_le : (n + 2) / p ≤ (n + 2) / 2 := Nat.div_le_div_left hp2 (by omega)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [sigmaSqSF_eq k ((n + 2) / p) hq_lt hsf_q]
    have hsq : (n + 2) ^ 2 = p ^ 2 * ((n + 2) / p) ^ 2 := by
      conv_lhs => rw [← hmul]
      ring
    rw [hsq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left 2).pow_right 2)]
    have hsp : sigma 1 (p ^ 2) = p * p + p + 1 := by
      rw [sigma_one_apply_prime_pow hp]
      simp [Finset.sum_range_succ]
      ring
    rw [hsp]

private def isSqFreeGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d =>
    if n < d * d then true
    else if n % (d * d) == 0 then false
    else isSqFreeGo n k (d + 1)

private lemma isSqFreeGo_sound (n : ℕ) :
    ∀ k d p : ℕ, isSqFreeGo n k d = true → d ≤ p → p < d + k → p * p ≤ n → ¬ p * p ∣ n
  | 0, _, _, _, _, _, _ => by omega
  | k + 1, d, p, h, hle, hlt, hpp => by
    unfold isSqFreeGo at h
    split at h
    · rename_i hlt_dd
      have : d * d ≤ p * p := Nat.mul_le_mul hle hle
      omega
    · split at h
      · cases h
      · rename_i hndvd
        by_cases heq : p = d
        · subst heq
          intro hdvd
          exact hndvd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact isSqFreeGo_sound n k (d + 1) p h (by omega) (by omega) hpp

private def isSqFree300 (n : ℕ) : Bool := isSqFreeGo n 300 2

private lemma squarefree_of_isSqFree300 {n : ℕ} (hn : 0 < n) (hle : n < 300 * 300)
    (h : isSqFree300 n = true) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hpp : p * p ≤ n := Nat.le_of_dvd hn hdvd
  have hp_lt : p < 302 := by
    by_contra hge
    have h300 : 300 ≤ p := by omega
    have hsq : 300 * 300 ≤ p * p := Nat.mul_le_mul h300 h300
    omega
  exact isSqFreeGo_sound n 300 2 p h hp2 hp_lt hpp hdvd

private def hasSqDiv15 (n : ℕ) : Bool :=
  (List.range 15).any (fun d => 2 ≤ d && n % (d * d) == 0)

private lemma not_squarefree_of_hasSqDiv15 {n : ℕ} (h : hasSqDiv15 n = true) : ¬ Squarefree n := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  intro hsf
  have hdvd : d * d ∣ n := Nat.dvd_of_mod_eq_zero hd.2
  have hunit : IsUnit d := hsf d hdvd
  rw [Nat.isUnit_iff] at hunit
  omega

private def badSet : List ℕ := [67, 77, 79, 87, 91, 133, 183, 191]

private lemma check_le_200 :
    (List.range 201).all (fun x =>
      x % 2 == 0 || x ≤ 1 || hasSqDiv15 x || x ∈ badSet ||
      (sigmaSqSF 8 x < 300 * 300 && isSqFree300 (sigmaSqSF 8 x))) = true := by
  decide +kernel

private lemma case_67 : sigma 1 (sigma 1 (67 ^ 2)) ≠ 2 * 67 * sigma 1 67 := by
  have hsx : sigma 1 67 = 68 := by
    have h : 67 = 67 ^ 1 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 67)]; norm_num
  have hy : sigma 1 (67 ^ 2) = 4557 := by
    have h : 67 ^ 2 = 67 ^ 2 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 67)]; norm_num
  have hsy : sigma 1 4557 = 7296 := by
    have h : 4557 = 3 ^ 1 * (7 ^ 2 * (31 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (7 ^ 2 * (31 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) (31 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 31)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_77 : sigma 1 (sigma 1 (77 ^ 2)) ≠ 2 * 77 * sigma 1 77 := by
  have hsx : sigma 1 77 = 96 := by
    have h : 77 = 7 ^ 1 * (11 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) (11 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    norm_num
  have hy : sigma 1 (77 ^ 2) = 7581 := by
    have h : 77 ^ 2 = 7 ^ 2 * (11 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) (11 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 11)]
    norm_num
  have hsy : sigma 1 7581 = 12192 := by
    have h : 7581 = 3 ^ 1 * (7 ^ 1 * (19 ^ 2)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (7 ^ 1 * (19 ^ 2)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) (19 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_79 : sigma 1 (sigma 1 (79 ^ 2)) ≠ 2 * 79 * sigma 1 79 := by
  have hsx : sigma 1 79 = 80 := by
    have h : 79 = 79 ^ 1 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 79)]; norm_num
  have hy : sigma 1 (79 ^ 2) = 6321 := by
    have h : 79 ^ 2 = 79 ^ 2 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 79)]; norm_num
  have hsy : sigma 1 6321 = 10032 := by
    have h : 6321 = 3 ^ 1 * (7 ^ 2 * (43 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (7 ^ 2 * (43 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) (43 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 43)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_87 : sigma 1 (sigma 1 (87 ^ 2)) ≠ 2 * 87 * sigma 1 87 := by
  have hsx : sigma 1 87 = 120 := by
    have h : 87 = 3 ^ 1 * (29 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (29 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 29)]
    norm_num
  have hy : sigma 1 (87 ^ 2) = 11323 := by
    have h : 87 ^ 2 = 3 ^ 2 * (29 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (29 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 29)]
    norm_num
  have hsy : sigma 1 11323 = 12444 := by
    have h : 11323 = 13 ^ 2 * (67 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13 ^ 2) (67 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    rw [sigma_pp (by norm_num : Nat.Prime 67)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_91 : sigma 1 (sigma 1 (91 ^ 2)) ≠ 2 * 91 * sigma 1 91 := by
  have hsx : sigma 1 91 = 112 := by
    have h : 91 = 7 ^ 1 * (13 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) (13 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    norm_num
  have hy : sigma 1 (91 ^ 2) = 10431 := by
    have h : 91 ^ 2 = 7 ^ 2 * (13 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) (13 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    norm_num
  have hsy : sigma 1 10431 = 16120 := by
    have h : 10431 = 3 ^ 2 * (19 ^ 1 * (61 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (19 ^ 1 * (61 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (19 ^ 1) (61 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    rw [sigma_pp (by norm_num : Nat.Prime 61)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_133 : sigma 1 (sigma 1 (133 ^ 2)) ≠ 2 * 133 * sigma 1 133 := by
  have hsx : sigma 1 133 = 160 := by
    have h : 133 = 7 ^ 1 * (19 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) (19 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    norm_num
  have hy : sigma 1 (133 ^ 2) = 21717 := by
    have h : 133 ^ 2 = 7 ^ 2 * (19 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) (19 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    norm_num
  have hsy : sigma 1 21717 = 33280 := by
    have h : 21717 = 3 ^ 2 * (19 ^ 1 * (127 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (19 ^ 1 * (127 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (19 ^ 1) (127 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 19)]
    rw [sigma_pp (by norm_num : Nat.Prime 127)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_183 : sigma 1 (sigma 1 (183 ^ 2)) ≠ 2 * 183 * sigma 1 183 := by
  have hsx : sigma 1 183 = 248 := by
    have h : 183 = 3 ^ 1 * (61 ^ 1) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (61 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 61)]
    norm_num
  have hy : sigma 1 (183 ^ 2) = 49179 := by
    have h : 183 ^ 2 = 3 ^ 2 * (61 ^ 2) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (61 ^ 2))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [sigma_pp (by norm_num : Nat.Prime 61)]
    norm_num
  have hsy : sigma 1 49179 = 71736 := by
    have h : 49179 = 3 ^ 1 * (13 ^ 2 * (97 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3 ^ 1) (13 ^ 2 * (97 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 3)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13 ^ 2) (97 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    rw [sigma_pp (by norm_num : Nat.Prime 97)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma case_191 : sigma 1 (sigma 1 (191 ^ 2)) ≠ 2 * 191 * sigma 1 191 := by
  have hsx : sigma 1 191 = 192 := by
    have h : 191 = 191 ^ 1 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 191)]; norm_num
  have hy : sigma 1 (191 ^ 2) = 36673 := by
    have h : 191 ^ 2 = 191 ^ 2 := by norm_num
    rw [h, sigma_pp (by norm_num : Nat.Prime 191)]; norm_num
  have hsy : sigma 1 36673 = 46848 := by
    have h : 36673 = 7 ^ 1 * (13 ^ 2 * (31 ^ 1)) := by norm_num
    rw [h]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) (13 ^ 2 * (31 ^ 1)))]
    rw [sigma_pp (by norm_num : Nat.Prime 7)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13 ^ 2) (31 ^ 1))]
    rw [sigma_pp (by norm_num : Nat.Prime 13)]
    rw [sigma_pp (by norm_num : Nat.Prime 31)]
    norm_num
  rw [hsx, hy, hsy]
  norm_num

private lemma elim_le_200 {x : ℕ} (hx : Odd x) (hx1 : 1 < x) (hle : x ≤ 200)
    (hsf : Squarefree x) (hnsfy : ¬ Squarefree (sigma 1 (x ^ 2))) :
    sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x := by
  have hmem := List.all_eq_true.mp check_le_200 x (List.mem_range.mpr (by omega))
  have hodd : x % 2 = 1 := Nat.odd_iff.mp hx
  have hno_sqd : hasSqDiv15 x = false := by
    cases hb : hasSqDiv15 x with
    | false => rfl
    | true => exact absurd hsf (not_squarefree_of_hasSqDiv15 hb)
  have hbad : x ∈ badSet := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      hno_sqd, Bool.false_eq_true, or_false] at hmem
    rcases hmem with ((h0 | h1) | hb) | ⟨hlt, hsfB⟩
    · omega
    · omega
    · exact hb
    · rw [sigmaSqSF_eq 8 x (by omega) hsf] at hlt hsfB
      have hpos : 0 < sigma 1 (x ^ 2) := by
        have h1 : 1 ≤ x ^ 2 := by nlinarith
        have hmem1 : 1 ∈ (x ^ 2).divisors := Nat.one_mem_divisors.mpr (by omega)
        have hle1 : 1 ^ 1 ≤ sigma 1 (x ^ 2) := by
          rw [ArithmeticFunction.sigma_apply]
          exact Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) hmem1
        omega
      exact absurd (squarefree_of_isSqFree300 hpos hlt hsfB) hnsfy
  simp only [badSet, List.mem_cons, List.not_mem_nil, or_false] at hbad
  rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_67
  · exact case_77
  · exact case_79
  · exact case_87
  · exact case_91
  · exact case_133
  · exact case_183
  · exact case_191

/-- Prime input x > 200 whose inner divisor sum x^2 + x + 1 is not squarefree. -/
def H1 : Prop := ∀ x : ℕ, 200 < x → x.Prime → ¬ Squarefree (sigma 1 (x ^ 2)) →
  ¬ IsSquare (sigma 1 (x ^ 2)) → sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
  sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

/-- Composite odd squarefree input x > 200 whose inner divisor sum is not squarefree. -/
def H2 : Prop := ∀ x : ℕ, 200 < x → Odd x → ¬ x.Prime → Squarefree x →
  ¬ Squarefree (sigma 1 (x ^ 2)) → ¬ IsSquare (sigma 1 (x ^ 2)) →
  sigma 1 (sigma 1 (x ^ 2)) < 2 * sigma 1 (x ^ 2) →
  sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x

theorem main : H1 → H2 → OMA.R_mo_370047_R1_H2_R1.H2 := by
  intro h1 h2 x hx hx1 hsf hnsfy hy hdef
  by_cases hle : x ≤ 200
  · exact elim_le_200 hx hx1 hle hsf hnsfy
  · by_cases hp : x.Prime
    · exact h1 x (by omega) hp hnsfy hy hdef
    · exact h2 x (by omega) hx hp hsf hnsfy hy hdef

end OMA.R_mo_370047_R1_H2_R1_H2_R1
