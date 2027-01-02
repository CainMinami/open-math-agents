import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1_H1_R1

-- Parts of this file are adapted from the merged proof of HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R2.H2
-- by @dynamicwebpaige: https://github.com/lefttosolve2/open-math-agents/pull/415037
-- That proof itself names:
--   Credit: @dynamicwebpaige

/-!
Every nonzero term of the complement has some shift `n + m i` which is a proper prime
power `q ^ r` with `r ≥ 2`, `q ≤ sqrt (2 B)`, `r ≤ log_2 (2 B)`, where `B = j^2` bounds n.
A union bound over the `k + 2` coordinates, `q` and `r` gives at most
`O(j log j)` bad n; each term is at most `j^2 * log(2 j^2)^(k+2)`.  Dividing by `j^4`
leaves `O(log(j)^(k+3) / j)`, which tends to zero.
-/

open Filter Finset ArithmeticFunction
open scoped Topology

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro k m
  let M : ℕ := Finset.univ.sup m
  let C : ℝ := ((k + 2 : ℕ) : ℝ) * 4 * (1 / Real.log 2 + 1) * (2 : ℝ) ^ (k + 3)
  have hx_top : Tendsto (fun j : ℕ => Real.sqrt (2 * (j : ℝ)^2)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil (max b 0), fun j hj => ?_⟩
    have h1 : max b 0 ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    have h2 : (j : ℝ) ≤ Real.sqrt (2 * (j : ℝ)^2) := by
      calc (j : ℝ) = Real.sqrt ((j : ℝ)^2) := (Real.sqrt_sq (Nat.cast_nonneg j)).symm
        _ ≤ Real.sqrt (2 * (j : ℝ)^2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [sq_nonneg (j : ℝ)]
    exact (le_max_left b 0).trans (h1.trans h2)
  have hlim : Tendsto
      (fun j : ℕ => C * (Real.log (Real.sqrt (2 * (j : ℝ)^2)) ^ (k + 3) /
        (1 * Real.sqrt (2 * (j : ℝ)^2) + 0)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 (k + 3) one_ne_zero).comp
        hx_top).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun j => ?_) ?_ hlim
  · apply div_nonneg
    · apply Finset.sum_nonneg
      intro n hn
      split_ifs with h
      · exact le_rfl
      · apply mul_nonneg
        · apply sub_nonneg.mpr
          have hle := Finset.mem_Ioc.mp hn
          have hB : (⌊(j : ℝ)^2⌋₊ : ℝ) ≤ (j : ℝ)^2 := Nat.floor_le (by positivity)
          have hnle : (n : ℝ) ≤ (⌊(j : ℝ)^2⌋₊ : ℝ) := by exact_mod_cast hle.2
          exact hnle.trans hB
        · exact Finset.prod_nonneg fun i _ => vonMangoldt_nonneg
    · positivity
  filter_upwards [eventually_ge_atTop (max 4 (M + 1))] with j hj
  have hj4 : 4 ≤ j := le_trans (le_max_left _ _) hj
  have hMj : M ≤ j := by
    have := le_trans (le_max_right 4 (M + 1)) hj
    omega
  set B : ℕ := j ^ 2 with hBdef
  have hfloor : ⌊(j : ℝ)^2⌋₊ = B := by
    rw [hBdef]
    rw [show (j : ℝ)^2 = ((j ^ 2 : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have hXB : (B : ℝ) = (j : ℝ)^2 := by
    rw [hBdef]; push_cast; ring
  have h4B : 4 ≤ B := by
    rw [hBdef]
    calc 4 ≤ 4 * 4 := by norm_num
      _ ≤ j * j := Nat.mul_le_mul hj4 hj4
      _ = j ^ 2 := (sq j).symm
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hMleB : M ≤ B := by
    rw [hBdef]
    have hle : j ≤ j ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self j
    exact le_trans hMj hle
  have hm : ∀ i : Fin (k + 2), m i ≤ B := fun i =>
    (Finset.le_sup (f := m) (Finset.mem_univ i)).trans hMleB
  rw [hfloor, ← hXB]
  classical
  have hsum_eq :
      (∑ n ∈ Ioc 0 B, if ∀ i, (n + m i).Prime then (0 : ℝ)
        else ((B : ℝ) - (n : ℝ)) * ∏ i, vonMangoldt (n + m i))
      = ∑ n ∈ (Ioc 0 B).filter (fun n => ¬ ∀ i, (n + m i).Prime),
          ((B : ℝ) - (n : ℝ)) * ∏ i, vonMangoldt (n + m i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : ∀ i, (n + m i).Prime <;> simp [h]
  let A : Finset ℕ :=
    (Ioc 0 B).filter (fun n => ∃ i : Fin (k + 2), ¬(n + m i).Prime ∧ IsPrimePow (n + m i))
  have hAEq :
      (∑ n ∈ (Ioc 0 B).filter (fun n => ¬ ∀ i, (n + m i).Prime),
          ((B : ℝ) - (n : ℝ)) * ∏ i, vonMangoldt (n + m i))
      = ∑ n ∈ A, ((B : ℝ) - (n : ℝ)) * ∏ i, vonMangoldt (n + m i) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, i, hnp, _⟩
      exact Finset.mem_filter.mpr ⟨hnI, fun hall => hnp (hall i)⟩
    · intro n hn hnA
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
      obtain ⟨i, hnp⟩ := not_forall.mp hnot
      have hnotpp : ¬ IsPrimePow (n + m i) := fun hpp =>
        hnA (Finset.mem_filter.mpr ⟨hnI, i, hnp, hpp⟩)
      have hzero : vonMangoldt (n + m i) = 0 := vonMangoldt_eq_zero_iff.mpr hnotpp
      have hprod0 : ∏ j : Fin (k + 2), vonMangoldt (n + m j) = 0 :=
        Finset.prod_eq_zero (f := fun j => vonMangoldt (n + m j)) (Finset.mem_univ i) hzero
      simp [hprod0]
  rw [hsum_eq, hAEq]
  let Bidx := (Finset.univ : Finset (Fin (k + 2))) ×ˢ
    (Finset.range (Nat.sqrt (2 * B) + 1) ×ˢ Finset.range (Nat.log 2 (2 * B) + 1))
  have hA_sub : A ⊆ Bidx.image (fun t => t.2.1 ^ t.2.2 - m t.1) := by
    intro n hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, i, hnp, hpp⟩
    rcases Finset.mem_Ioc.mp hpI with ⟨_, hpn⟩
    rcases (isPrimePow_nat_iff _).mp hpp with ⟨q, r, hq, hr0, hqr⟩
    have hle : q ^ r ≤ 2 * B := by
      have := hm i
      omega
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      rw [hr1, pow_one] at hqr
      exact hnp (hqr ▸ hq)
    have hq_le : q ≤ Nat.sqrt (2 * B) := by
      rw [Nat.le_sqrt]
      calc q * q = q ^ 2 := (sq q).symm
        _ ≤ q ^ r := Nat.pow_le_pow_right hq.pos hr2
        _ ≤ 2 * B := hle
    have hr_le : r ≤ Nat.log 2 (2 * B) :=
      Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left hq.two_le r).trans hle)
    refine Finset.mem_image.mpr ⟨(i, (q, r)), ?_, ?_⟩
    · simp only [Bidx, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact ⟨Nat.lt_succ_of_le hq_le, Nat.lt_succ_of_le hr_le⟩
    · dsimp only
      rw [hqr, Nat.add_sub_cancel]
  have hcard_nat : A.card ≤ (k + 2) * ((Nat.sqrt (2 * B) + 1) * (Nat.log 2 (2 * B) + 1)) := by
    calc A.card ≤ (Bidx.image (fun t => t.2.1 ^ t.2.2 - m t.1)).card :=
          Finset.card_le_card hA_sub
      _ ≤ Bidx.card := Finset.card_image_le
      _ = (k + 2) * ((Nat.sqrt (2 * B) + 1) * (Nat.log 2 (2 * B) + 1)) := by
        simp [Bidx]
  have hterm : ∀ n ∈ A, ((B : ℝ) - (n : ℝ)) * ∏ i : Fin (k + 2), vonMangoldt (n + m i) ≤
      (B : ℝ) * Real.log (2 * (B : ℝ)) ^ (k + 2) := by
    intro n hp
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hlo, hhi⟩
    have hnB : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hhi
    have hprod : ∏ i : Fin (k + 2), vonMangoldt (n + m i) ≤
        Real.log (2 * (B : ℝ)) ^ (k + 2) := by
      have hstep : ∏ i : Fin (k + 2), vonMangoldt (n + m i) ≤
          ∏ _i : Fin (k + 2), Real.log (2 * (B : ℝ)) := by
        apply Finset.prod_le_prod
        · intro i _
          exact vonMangoldt_nonneg
        · intro i _
          have hpos : (0 : ℝ) < ((n + m i : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < n + m i by omega)
          have hle : ((n + m i : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by
            have := hm i
            exact_mod_cast (show n + m i ≤ 2 * B by omega)
          exact vonMangoldt_le_log.trans (Real.log_le_log hpos hle)
      simpa using hstep
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hsub : (B : ℝ) - (n : ℝ) ≤ (B : ℝ) := by linarith
    calc ((B : ℝ) - (n : ℝ)) * ∏ i : Fin (k + 2), vonMangoldt (n + m i)
        ≤ (B : ℝ) * ∏ i : Fin (k + 2), vonMangoldt (n + m i) :=
          mul_le_mul_of_nonneg_right hsub
            (Finset.prod_nonneg fun i _ => vonMangoldt_nonneg)
      _ ≤ (B : ℝ) * Real.log (2 * (B : ℝ)) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left hprod hBpos.le
  have hsum_le : ∑ n ∈ A, ((B : ℝ) - (n : ℝ)) * ∏ i, vonMangoldt (n + m i) ≤
      (A.card : ℝ) * ((B : ℝ) * Real.log (2 * (B : ℝ)) ^ (k + 2)) := by
    calc _ ≤ ∑ _n ∈ A, ((B : ℝ) * Real.log (2 * (B : ℝ)) ^ (k + 2)) :=
          Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * ((B : ℝ) * Real.log (2 * (B : ℝ)) ^ (k + 2)) := by simp
  have hB4R : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h4B
  have hB_pos : (0 : ℝ) < (B : ℝ) := hBpos
  set x : ℝ := Real.sqrt (2 * (B : ℝ)) with hxdef
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hx_sq : x ^ 2 = 2 * (B : ℝ) := Real.sq_sqrt (by linarith)
  have hx_ge1 : 1 ≤ x := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    linarith
  have hlog_ge1 : 1 ≤ Real.log (2 * (B : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_eq : Real.log (2 * (B : ℝ)) = 2 * Real.log x := by
    rw [← hx_sq, Real.log_pow]
    norm_num
  have hsqrt_le : (Nat.sqrt (2 * B) : ℝ) ≤ x := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    have h : (Nat.sqrt (2 * B) : ℝ) * Nat.sqrt (2 * B) ≤ 2 * (B : ℝ) := by
      exact_mod_cast Nat.sqrt_le (2 * B)
    nlinarith [h]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog_le : (Nat.log 2 (2 * B) : ℝ) ≤ Real.log (2 * (B : ℝ)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h : ((2 : ℝ) ^ Nat.log 2 (2 * B)) ≤ 2 * (B : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow] at h'
  have hcard1 : (A.card : ℝ) ≤
      ((k + 2 : ℕ) : ℝ) * (((Nat.sqrt (2 * B) : ℝ) + 1) * ((Nat.log 2 (2 * B) : ℝ) + 1)) := by
    exact_mod_cast hcard_nat
  have h1 : (Nat.sqrt (2 * B) : ℝ) + 1 ≤ 2 * x := by linarith
  have h2 : (Nat.log 2 (2 * B) : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * Real.log (2 * (B : ℝ)) := by
    rw [add_mul, one_div_mul_eq_div, one_mul]
    linarith
  have hcardR : (A.card : ℝ) ≤
      ((k + 2 : ℕ) : ℝ) * (2 * x * ((1 / Real.log 2 + 1) * Real.log (2 * (B : ℝ)))) :=
    hcard1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity))
  calc
    (∑ n ∈ A, ((B : ℝ) - (n : ℝ)) * ∏ i, vonMangoldt (n + m i)) / (B : ℝ) ^ 2
      ≤ (((k + 2 : ℕ) : ℝ) * (2 * x * ((1 / Real.log 2 + 1) * Real.log (2 * (B : ℝ)))) *
          ((B : ℝ) * Real.log (2 * (B : ℝ)) ^ (k + 2))) / (B : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg (B : ℝ))
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hcardR (by positivity))
    _ = C * (Real.log x ^ (k + 3) / (1 * x + 0)) := by
        have hB_eq : (B : ℝ) = x ^ 2 / 2 := by linarith
        rw [hlog_eq, hB_eq]
        have hpow : Real.log x ^ (k + 3) = Real.log x * Real.log x ^ (k + 2) := by
          rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
          ring
        rw [hpow, mul_pow]
        dsimp only [C]
        have hCpow : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by
          rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
          ring
        rw [hCpow]
        field_simp [hx_pos.ne', hlog2_pos.ne']
        ring
