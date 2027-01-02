import OMAStatements.S_oeis_a227849_c2

open OMA.S_oeis_a227849_c2 Polynomial Finset

namespace WestburyProof

private lemma monoFac (n : ℕ) : (fac n).Monic := by
  apply monic_prod_of_monic
  intro i _
  simpa using (monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero i))

private lemma degFac (n : ℕ) :
    2 * ((fac n).natDegree : ℤ) = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    have h : fac (n+1) = fac n * (X ^ (n+1) - 1) := by simp [fac, prod_range_succ]
    have hm : Monic (X ^ (n+1) - 1 : ℤ[X]) := by
      simpa using (monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero n))
    rw [h, (monoFac n).natDegree_mul hm, natDegree_sub_eq_left_of_natDegree_lt
      (by simp : (1 : ℤ[X]).natDegree < (X ^ (n+1) : ℤ[X]).natDegree), natDegree_X_pow]
    push_cast
    linarith

private def sq (p : Shape) : ℤ := ∑ i, (p i : ℤ)^2

private lemma sumSq (p : Shape) (n : ℕ) (hs : ∑ i, p i = n) :
    sq p ≤ (n : ℤ)^2 := by
  have h : ∑ i, (p i)^2 ≤ n^2 := by
    calc
      _ ≤ ∑ i, p i * n := by
        apply sum_le_sum
        intro i _
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (hs ▸ single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i))
      _ = _ := by rw [← sum_mul, hs, pow_two]
  unfold sq
  exact_mod_cast h

private lemma degreeQuotient (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (d : ℤ) (hd : 0 ≤ d)
    (he : 2 * (f.natDegree : ℤ) - 2 * (g.natDegree : ℤ) = d) :
    (f /ₘ g).Monic ∧ 2 * ((f /ₘ g).natDegree : ℤ) = d := by
  have hl : g.natDegree ≤ f.natDegree := by omega
  constructor
  · have hdeg : g.degree ≤ f.degree := by
      rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hl
    exact (leadingCoeff_divByMonic_of_monic hg hdeg).trans hf.leadingCoeff
  · rw [natDegree_divByMonic f hg]
    omega

/- 直接对 Vandermonde 分子和分母计算次数，得到
2 deg(fake p) = n² - ∑ pᵢ²，并证明首项系数为 1。 -/
private lemma fakeDegree (n : ℕ) (p : Shape) (hp : Antitone p) (hs : ∑ i, p i = n) :
    (fake n p).Monic ∧ 2 * ((fake n p).natDegree : ℤ) = (n : ℤ)^2 - sq p := by
  let f := fun i j : Fin 7 => (X ^ shift p i - X ^ shift p j : ℤ[X])
  have lt (i j : Fin 7) (hij : j ∈ Ioi i) :
      (X ^ shift p j : ℤ[X]).natDegree < (X ^ shift p i : ℤ[X]).natDegree := by
    rw [natDegree_X_pow, natDegree_X_pow]
    have hij' := mem_Ioi.mp hij
    have := hp hij'.le
    unfold shift
    omega
  have mf (i j : Fin 7) (h : j ∈ Ioi i) : (f i j).Monic :=
    (monic_X_pow _).sub_of_left (degree_lt_degree (lt i j h))
  have mi (i : Fin 7) (_ : i ∈ univ) : (∏ j ∈ Ioi i, f i j).Monic :=
    monic_prod_of_monic _ _ (mf i)
  have md (i : Fin 7) (_ : i ∈ univ) := monoFac (shift p i)
  have df (i : Fin 7) : (∏ j ∈ Ioi i, f i j).natDegree = (6-i.val) * shift p i := by
    rw [natDegree_prod_of_monic _ _ (mf i)]
    calc
      _ = ∑ _j ∈ Ioi i, shift p i := by
        apply sum_congr rfl
        intro j hj
        exact (natDegree_sub_eq_left_of_natDegree_lt (lt i j hj)).trans (natDegree_X_pow _)
      _ = _ := by simp [Fin.card_Ioi]
  have hm := monic_prod_of_monic _ _ mi
  have hd := monic_prod_of_monic _ _ md
  apply degreeQuotient _ _ ((monoFac n).mul hm) ((monic_X_pow _).mul hd) _
    (sub_nonneg.mpr (sumSq p n hs))
  rw [(monoFac n).natDegree_mul hm, (monic_X_pow _).natDegree_mul hd,
      natDegree_X_pow, natDegree_prod_of_monic _ _ mi, natDegree_prod_of_monic _ _ md]
  simp only [df, Nat.cast_add, Nat.cast_sum, mul_add, degFac, Finset.mul_sum]
  norm_num [sq, Fin.sum_univ_succ, shift, degFac]
  have hz : ∑ i, (p i : ℤ) = n := by exact_mod_cast hs
  norm_num [Fin.sum_univ_succ] at hz
  linarith only [hz]

private def gap (r : ℕ) : ℤ := if r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 6 then 1 else 0

private def base (k r : ℕ) : ℤ := 7 * (k : ℤ)^2 + 2 * k * r + r

set_option maxHeartbeats 1500000 in
private lemma formula (k r : ℕ) (hr : r < 7) :
    2 * a (7*k+r) = ((7*k+r : ℕ) : ℤ)^2 - base k r - 2 * gap r := by
  rw [← Nat.cast_pow, show base k r = ((7*k^2+2*k*r+r : ℕ) : ℤ) by
    unfold base; push_cast; rfl]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k = 2*t ∨ k = 2*t+1 := ⟨k/2, by omega⟩
  rcases ht with h | h <;> subst k <;> interval_cases r <;>
    norm_num [a, gap, Nat.add_mod, Nat.mul_mod] <;> ring_nf <;> omega

/- 对 7k+r 的分拆，行长平方和比均衡值多出 ∑ (pᵢ-k)(pᵢ-k-1)。
每项都是非负偶数。将自变量左右各移一位就得到行长偏差的界。 -/
private lemma rowCost (x : ℤ) : 0 ≤ x*(x-1) := by
  rcases le_or_gt x 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

private lemma cost (p : Shape) (k r : ℕ) (hs : ∑ i, p i = 7*k+r) :
    let e := sq p - base k r
    0 ≤ e ∧ 2*((p 0 : ℤ)-k-1) ≤ e ∧ 2*((k : ℤ)-p 6) ≤ e ∧
    2*((p 0 : ℤ)-k-1 + ((p 1 : ℤ)-k-1)) ≤ e ∧
    2*((k : ℤ)-p 5 + ((k : ℤ)-p 6)) ≤ e ∧ 2*((p 0 : ℤ)-p 6-1) ≤ e := by
  let c := fun i => ((p i : ℤ)-k)*(p i-k-1 : ℤ)
  have hc (i) : 0 ≤ c i := rowCost _
  have lo (i) : 2*((k : ℤ)-p i) ≤ c i := by
    unfold c
    linarith only [rowCost ((p i : ℤ)-k+1)]
  have hi (i) : 2*((p i : ℤ)-k-1) ≤ c i := by
    unfold c
    linarith only [rowCost ((p i : ℤ)-k-1)]
  have he : ∑ i, c i = sq p - base k r := by
    have hz : ∑ i, (p i : ℤ) = 7*(k : ℤ)+r := by exact_mod_cast hs
    norm_num [c, sq, base, Fin.sum_univ_succ] at hz ⊢
    linear_combination -(2*(k : ℤ)+1) * hz
  norm_num [Fin.sum_univ_succ] at he
  change c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + c 6))))) = _ at he
  dsimp only
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have h6 := hc 6
  have i0 := hi 0
  have i1 := hi 1
  have i5 := lo 5
  have i6 := lo 6
  omega

set_option maxHeartbeats 4000000 in
private lemma small :
    (schurCoeff [] = 1) ∧
    (schurCoeff [1] = 0) ∧
    (schurCoeff [2] = 0) ∧
    (schurCoeff [3] = 1) ∧
    (schurCoeff [4] = 1) ∧
    (schurCoeff [5] = 0) ∧
    (schurCoeff [6] = 0) ∧
    (schurCoeff [6,3] = 1) ∧
    (schurCoeff [6,6] = 1) ∧
    (schurCoeff [6,2] = 1) ∧
    (schurCoeff [1,1] = 1) ∧
    (schurCoeff [4,1] = 1) ∧
    (schurCoeff [5,1] = 1) := by decide +kernel

private lemma sorted (p : Shape) : Antitone p ↔
    p 1 ≤ p 0 ∧ p 2 ≤ p 1 ∧ p 3 ≤ p 2 ∧ p 4 ≤ p 3 ∧ p 5 ≤ p 4 ∧ p 6 ≤ p 5 := by
  constructor
  · intro h
    refine ⟨h ?_, h ?_, h ?_, h ?_, h ?_, h ?_⟩ <;> decide
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

private lemma sevenSum (p : Shape) :
    ∑ i, p i = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma coeffOf (p : Shape) (a b c d e f : ℕ)
    (h : p 0 - p 1 = a ∧ p 1 - p 2 = b ∧ p 2 - p 3 = c ∧
         p 3 - p 4 = d ∧ p 4 - p 5 = e ∧ p 5 - p 6 = f) :
    g2Mult p = schurCoeff (List.replicate f 6 ++ List.replicate e 5 ++
      List.replicate d 4 ++ List.replicate c 3 ++ List.replicate b 2 ++ List.replicate a 1) := by
  simp only [g2Mult, columns, h]

/- 若平方和至多超过均衡值 2，则至多一行长度不属于 {k,k+1}。
按余数和例外行的位置确定列高，同时求出所有最高次项的重数。 -/
set_option maxHeartbeats 4000000 in
private lemma upper (p : Shape) (k r : ℕ) (hr : r < 7) (hp : Antitone p)
    (hs : ∑ i, p i = 7*k+r) (hm : g2Mult p ≠ 0) :
    base k r + 2 * gap r ≤ sq p ∧ (sq p = base k r + 2 * gap r → g2Mult p = 1) := by
  have hc := cost p k r hs
  rw [sevenSum] at hs
  rw [sorted] at hp
  by_cases h : sq p > base k r + 2 * gap r
  · exact ⟨h.le, fun he => by omega⟩
  simp only [not_lt, gt_iff_lt] at h
  interval_cases r <;> norm_num [gap] at h ⊢
  · have he := coeffOf p 0 0 0 0 0 0 (by omega)
    simp [he, small] at hm ⊢
    omega
  · by_cases hl : p 6 < k
    · have he := coeffOf p 0 1 0 0 0 1 (by omega)
      simp [he, small, List.replicate_succ] at hm ⊢
      omega
    have he := coeffOf p 1 0 0 0 0 0 (by omega)
    simp [he, small, List.replicate_succ] at hm ⊢
  · by_cases hu : k+1 < p 0
    · have he := coeffOf p 2 0 0 0 0 0 (by omega)
      simp [he, small, List.replicate_succ] at hm ⊢
      omega
    by_cases hl : p 6 < k
    · have he := coeffOf p 0 0 1 0 0 1 (by omega)
      simp [he, small, List.replicate_succ] at hm ⊢
      omega
    have he := coeffOf p 0 1 0 0 0 0 (by omega)
    simp [he, small, List.replicate_succ] at hm ⊢
  · have he := coeffOf p 0 0 1 0 0 0 (by omega)
    simp [he, small, List.replicate_succ] at hm ⊢
    omega
  · have he := coeffOf p 0 0 0 1 0 0 (by omega)
    simp [he, small, List.replicate_succ] at hm ⊢
    omega
  · by_cases hu : k+1 < p 0
    · have he := coeffOf p 1 0 0 1 0 0 (by omega)
      simp [he, small, List.replicate_succ] at hm ⊢
      omega
    by_cases hl : p 6 < k
    · have he := coeffOf p 0 0 0 0 0 2 (by omega)
      simp [he, small, List.replicate_succ] at hm ⊢
      omega
    have he := coeffOf p 0 0 0 0 1 0 (by omega)
    simp [he, small, List.replicate_succ] at hm ⊢
  · by_cases hu : k+1 < p 0
    · have he := coeffOf p 1 0 0 0 1 0 (by omega)
      simp [he, small, List.replicate_succ] at hm ⊢
      omega
    have he := coeffOf p 0 0 0 0 0 1 (by omega)
    simp [he, small, List.replicate_succ] at hm ⊢

set_option maxHeartbeats 1800000 in
private lemma attain (k r : ℕ) (hr : r < 7) (hn : 7*k+r ≠ 1) :
    ∃ p : Shape, Antitone p ∧ ∑ i, p i = 7*k+r ∧
      g2Mult p = 1 ∧ sq p = base k r + 2 * gap r := by
  interval_cases r
  case' «0» => refine ⟨![k, k, k, k, k, k, k], ?_, ?_, ?_, ?_⟩
  case' «1» =>
    cases k
    · omega
    rename_i k
    refine ⟨![k+2, k+2, k+1, k+1, k+1, k+1, k], ?_, ?_, ?_, ?_⟩
  case' «2» => refine ⟨![k+2, k, k, k, k, k, k], ?_, ?_, ?_, ?_⟩
  case' «3» => refine ⟨![k+1, k+1, k+1, k, k, k, k], ?_, ?_, ?_, ?_⟩
  case' «4» => refine ⟨![k+1, k+1, k+1, k+1, k, k, k], ?_, ?_, ?_, ?_⟩
  case' «5» => refine ⟨![k+2, k+1, k+1, k+1, k, k, k], ?_, ?_, ?_, ?_⟩
  case' «6» => refine ⟨![k+2, k+1, k+1, k+1, k+1, k, k], ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [sorted, sevenSum, g2Mult, columns, sq, Matrix.cons_val]
    norm_num [small, base, gap, Fin.sum_univ_succ, Nat.add_sub_add_left, List.replicate_succ] <;>
      first | omega | ring1

private lemma memShapes {n : ℕ} {p : Shape} :
    p ∈ shapes n ↔ Antitone p ∧ ∑ i, p i = n := by
  rw [shapes, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range, Nat.lt_succ_iff, ← h.2]
  exact single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)

private lemma bound (n : ℕ) (p : Shape) (hp : p ∈ shapes n) (hm : g2Mult p ≠ 0) :
    (fake n p).Monic ∧ ((fake n p).natDegree : ℤ) ≤ a n ∧
      (((fake n p).natDegree : ℤ) = a n → g2Mult p = 1) := by
  obtain ⟨hs, he⟩ := memShapes.mp hp
  obtain ⟨hf, hd⟩ := fakeDegree n p hs he
  obtain ⟨hl, ht⟩ := upper p (n/7) (n%7) (by omega) hs (by omega) hm
  have h := formula (n/7) (n%7) (by omega)
  rw [Nat.div_add_mod] at h
  exact ⟨hf, by omega, fun heq => ht (by omega)⟩

private lemma hit (n : ℕ) (hn : n ≠ 1) :
    ∃ p ∈ shapes n, g2Mult p = 1 ∧ ((fake n p).natDegree : ℤ) = a n := by
  obtain ⟨p, hs, he, hm, hc⟩ := attain (n/7) (n%7) (by omega) (by omega)
  have h := formula (n/7) (n%7) (by omega)
  rw [Nat.div_add_mod] at he h
  have hd := (fakeDegree n p hs he).2
  exact ⟨p, memShapes.mpr ⟨hs, he⟩, hm, by omega⟩

private lemma one : westbury 1 = 0 := by
  apply sum_eq_zero
  intro p hp
  have hm : g2Mult p = 0 := by
    by_contra h
    have hd := (bound 1 p hp h).2.1
    rw [show a 1 = -1 by decide] at hd
    omega
  simp [hm]

/- 同一次数可能由多个分拆达到。每个最高次项系数都为正，
因此只需找到一个达到上界的分拆。 -/
private lemma result (n : ℕ) : deg (westbury n) = a n := by
  by_cases hn : n = 1
  · subst n
    rw [one, deg, if_pos rfl]
    decide
  obtain ⟨q, hq, hm, hd⟩ := hit n hn
  let d := (fake n q).natDegree
  change (d : ℤ) = a n at hd
  have hi : (westbury n).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hmd
    rw [westbury, finsetSum_coeff]
    apply sum_eq_zero
    intro p hp
    rw [coeff_C_mul]
    by_cases h : g2Mult p = 0
    · simp [h]
    have := (bound n p hp h).2.1
    rw [coeff_eq_zero_of_natDegree_lt (show (fake n p).natDegree < m by omega), mul_zero]
  have pos : 0 < (westbury n).coeff d := by
    rw [westbury, finsetSum_coeff]
    apply Finset.sum_pos'
    · intro p hp
      rw [coeff_C_mul]
      by_cases h : g2Mult p = 0
      · simp [h]
      obtain ⟨hf, hl, ht⟩ := bound n p hp h
      rcases (show (fake n p).natDegree ≤ d by omega).eq_or_lt with he | he
      · rw [← he, coeff_natDegree, hf.leadingCoeff, mul_one]
        rw [ht (by omega)]
        decide
      · rw [coeff_eq_zero_of_natDegree_lt he, mul_zero]
    · refine ⟨q, hq, ?_⟩
      have hf := (bound n q hq (by omega)).1
      rw [coeff_C_mul, hm, one_mul]
      exact show (0 : ℤ) < (fake n q).leadingCoeff by rw [hf.leadingCoeff]; decide
  have hne : westbury n ≠ 0 := by
    intro h
    simp [h] at pos
  rw [deg, if_neg hne, le_antisymm hi (le_natDegree_of_ne_zero pos.ne')]
  exact hd

end WestburyProof

theorem OMA.solution : type_of% @OMA.S_oeis_a227849_c2.main :=
  WestburyProof.result
