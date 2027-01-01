import OMAStatements.S_oeis_a250858_c2

namespace OMA.P_oeis_a250858_c2

open OMA.S_oeis_a250858_c2

/-! ### Part 1: Closed forms for `topWays`, `extras`, `layer`, and `a` -/

private def diffTw : ℕ → ℕ → ℕ → ℕ
  | 0, s, e => if s / 4 = e then 1 else 0
  | k + 1, s, e => ∑ t ∈ Finset.range 16, if stepOK s t && t != s then diffTw k t e else 0

private def layer0Coeff (k u : ℕ) : ℕ :=
  ∑ s ∈ Finset.range 16, diffTw k s (s / 4 + u)

private lemma diffTw_seven_eq_zero : ∀ s < 16, ∀ e < 4, diffTw 7 s e = 0 := by
  decide

private lemma diffTw_ge_seven (k s e : ℕ) (hk : 7 ≤ k) (hs : s < 16) (he : e < 4) :
    diffTw k s e = 0 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases hk7 : k = 6
    · subst hk7; exact diffTw_seven_eq_zero s hs e he
    · unfold diffTw
      apply Finset.sum_eq_zero
      intro t ht
      rw [Finset.mem_range] at ht
      split_ifs
      · exact ih t (by omega) ht
      · rfl

private lemma stepOK_self (s : ℕ) : stepOK s s = true := by
  unfold stepOK; simp only [decide_eq_true_eq]; omega

private lemma topWays_eq_sum_choose (n s e : ℕ) (hs : s < 16) (he : e < 4) :
    topWays n s e = ∑ k ∈ Finset.range 7, (n.choose k : ℚ) * (diffTw k s e : ℚ) := by
  induction n generalizing s with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [topWays, diffTw]
    · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
    · simp
  | succ n ih =>
    have hsplit : topWays (n + 1) s e =
        topWays n s e +
          ∑ t ∈ Finset.range 16, if stepOK s t && t != s then topWays n t e else 0 := by
      rw [topWays]
      have hterm : ∀ t ∈ Finset.range 16,
          (if stepOK s t then topWays n t e else 0) =
            (if t = s then topWays n s e else 0) +
            (if stepOK s t && t != s then topWays n t e else 0) := by
        intro t _
        by_cases hts : t = s
        · subst hts; simp [stepOK_self]
        · simp [hts]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr hs]
    rw [hsplit, ih s hs]
    have hsum_t : (∑ t ∈ Finset.range 16, if stepOK s t && t != s then topWays n t e else 0) =
        ∑ k ∈ Finset.range 7, (n.choose k : ℚ) * (diffTw (k + 1) s e : ℚ) := by
      calc (∑ t ∈ Finset.range 16, if stepOK s t && t != s then topWays n t e else 0)
          = ∑ t ∈ Finset.range 16,
              ∑ k ∈ Finset.range 7,
                (n.choose k : ℚ) * (if stepOK s t && t != s then (diffTw k t e : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            split_ifs
            · rw [ih t (Finset.mem_range.mp ht)]
            · simp
        _ = ∑ k ∈ Finset.range 7,
              (n.choose k : ℚ) *
                ∑ t ∈ Finset.range 16, if stepOK s t && t != s then (diffTw k t e : ℚ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.range 7, (n.choose k : ℚ) * (diffTw (k + 1) s e : ℚ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1; rw [diffTw]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    rw [hsum_t]
    have hshift : ∑ k ∈ Finset.range 7, (n.choose k : ℚ) * (diffTw (k + 1) s e : ℚ) =
        ∑ k ∈ Finset.range 6, (n.choose k : ℚ) * (diffTw (k + 1) s e : ℚ) := by
      rw [Finset.sum_range_succ, diffTw_ge_seven 7 s e (by omega) hs he,
        Nat.cast_zero, mul_zero, add_zero]
    rw [hshift]
    rw [Finset.sum_range_succ' (f := fun k => (n.choose k : ℚ) * (diffTw k s e : ℚ)) 6]
    rw [Finset.sum_range_succ' (f := fun k => ((n + 1).choose k : ℚ) * (diffTw k s e : ℚ)) 6]
    have hcombine :
        (∑ k ∈ Finset.range 6, (n.choose (k + 1) : ℚ) * (diffTw (k + 1) s e : ℚ)) +
        (∑ k ∈ Finset.range 6, (n.choose k : ℚ) * (diffTw (k + 1) s e : ℚ)) =
        ∑ k ∈ Finset.range 6, ((n + 1).choose (k + 1) : ℚ) * (diffTw (k + 1) s e : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ]; push_cast; ring
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    linarith

private lemma choose_cast_eq (n k : ℕ) :
    (n.choose k : ℚ) = (n.descFactorial k : ℚ) / (k.factorial : ℚ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n k
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp [hf]
  rw [mul_comm]
  exact_mod_cast h.symm

private lemma desc_0 (n : ℕ) : (n.descFactorial 0 : ℚ) = 1 := by simp
private lemma desc_1 (n : ℕ) : (n.descFactorial 1 : ℚ) = (n : ℚ) := by simp
private lemma desc_2 (n : ℕ) : (n.descFactorial 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
private lemma desc_3 (n : ℕ) : (n.descFactorial 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [Nat.descFactorial]
    | succ r =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), desc_2]
      push_cast; ring
private lemma desc_4 (n : ℕ) :
    (n.descFactorial 4 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [Nat.descFactorial]
    | succ r =>
      cases r with
      | zero => simp [Nat.descFactorial]
      | succ s =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), desc_3]
        push_cast; ring
private lemma desc_5 (n : ℕ) :
    (n.descFactorial 5 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) := by
  match n with
  | 0 | 1 | 2 | 3 => simp [Nat.descFactorial]
  | s + 4 =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), desc_4]
    push_cast; ring
private lemma desc_6 (n : ℕ) :
    (n.descFactorial 6 : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => simp [Nat.descFactorial]
  | s + 5 =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), desc_5]
    push_cast; ring

private lemma diffTw_eq_zero_of_ge (k s e : ℕ) (he : 4 ≤ e) (hs : s < 16) : diffTw k s e = 0 := by
  induction k generalizing s with
  | zero => rw [diffTw, if_neg (by omega)]
  | succ k ih =>
    unfold diffTw
    apply Finset.sum_eq_zero
    intro t ht
    split_ifs
    · exact ih t (Finset.mem_range.mp ht)
    · rfl

private lemma topWays_eq_zero_of_ge (n s e : ℕ) (he : 4 ≤ e) (hs : s < 16) : topWays n s e = 0 := by
  induction n generalizing s with
  | zero => rw [topWays, if_neg (by omega)]
  | succ n ih =>
    unfold topWays
    apply Finset.sum_eq_zero
    intro t ht
    split_ifs
    · exact ih t (Finset.mem_range.mp ht)
    · rfl

private lemma layer0_eq_sum (n u : ℕ) :
    layer n 0 u = ∑ k ∈ Finset.range 7, (n.choose k : ℚ) * (layer0Coeff k u : ℚ) := by
  unfold layer layer0Coeff
  have hterm : ∀ s ∈ Finset.range 16,
      topWays n s (s / 4 + u) =
        ∑ k ∈ Finset.range 7, (n.choose k : ℚ) * (diffTw k s (s / 4 + u) : ℚ) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    by_cases he : s / 4 + u < 4
    · exact topWays_eq_sum_choose n s (s / 4 + u) hs' he
    · rw [topWays_eq_zero_of_ge n s (s / 4 + u) (by omega) hs']
      symm; apply Finset.sum_eq_zero; intro k _
      rw [diffTw_eq_zero_of_ge k s (s / 4 + u) (by omega) hs']; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]; push_cast; rfl

private lemma layer0_coeffs :
    (layer0Coeff 0 0 = 16 ∧ layer0Coeff 1 0 = 10 ∧ layer0Coeff 2 0 = 5 ∧ layer0Coeff 3 0 = 1 ∧
     layer0Coeff 4 0 = 0 ∧ layer0Coeff 5 0 = 0 ∧ layer0Coeff 6 0 = 0) ∧
    (layer0Coeff 0 1 = 0 ∧ layer0Coeff 1 1 = 31 ∧ layer0Coeff 2 1 = 34 ∧ layer0Coeff 3 1 = 19 ∧
     layer0Coeff 4 1 = 4 ∧ layer0Coeff 5 1 = 0 ∧ layer0Coeff 6 1 = 0) ∧
    (layer0Coeff 0 2 = 0 ∧ layer0Coeff 1 2 = 27 ∧ layer0Coeff 2 2 = 84 ∧ layer0Coeff 3 2 = 94 ∧
     layer0Coeff 4 2 = 50 ∧ layer0Coeff 5 2 = 10 ∧ layer0Coeff 6 2 = 0) ∧
    (layer0Coeff 0 3 = 0 ∧ layer0Coeff 1 3 = 16 ∧ layer0Coeff 2 3 = 93 ∧ layer0Coeff 3 3 = 195 ∧
     layer0Coeff 4 3 = 198 ∧ layer0Coeff 5 3 = 100 ∧ layer0Coeff 6 3 = 20) := by
  decide

private lemma layer0_poly (n : ℕ) :
    layer n 0 0 = 16 + 47 / 6 * (n : ℚ) + 2 * (n : ℚ) ^ 2 + 1 / 6 * (n : ℚ) ^ 3 ∧
    layer n 0 1 = 58 / 3 * (n : ℚ) + 28 / 3 * (n : ℚ) ^ 2 + 13 / 6 * (n : ℚ) ^ 3 + 1 / 6 * (n : ℚ) ^ 4 ∧
    layer n 0 2 = 35 / 6 * (n : ℚ) + 55 / 4 * (n : ℚ) ^ 2 + 73 / 12 * (n : ℚ) ^ 3 +
      5 / 4 * (n : ℚ) ^ 4 + 1 / 12 * (n : ℚ) ^ 5 ∧
    layer n 0 3 = 5 / 3 * (n : ℚ) + 205 / 36 * (n : ℚ) ^ 2 + 71 / 12 * (n : ℚ) ^ 3 +
      41 / 18 * (n : ℚ) ^ 4 + 5 / 12 * (n : ℚ) ^ 5 + 1 / 36 * (n : ℚ) ^ 6 := by
  rcases layer0_coeffs with ⟨c0, c1, c2, c3⟩
  have hexp : ∀ u, layer n 0 u =
      (n.choose 0 : ℚ) * (layer0Coeff 0 u : ℚ) + (n.choose 1 : ℚ) * (layer0Coeff 1 u : ℚ) +
      (n.choose 2 : ℚ) * (layer0Coeff 2 u : ℚ) + (n.choose 3 : ℚ) * (layer0Coeff 3 u : ℚ) +
      (n.choose 4 : ℚ) * (layer0Coeff 4 u : ℚ) + (n.choose 5 : ℚ) * (layer0Coeff 5 u : ℚ) +
      (n.choose 6 : ℚ) * (layer0Coeff 6 u : ℚ) := fun u => by
    rw [layer0_eq_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hexp 0, c0.1, c0.2.1, c0.2.2.1, c0.2.2.2.1, c0.2.2.2.2.1, c0.2.2.2.2.2.1, c0.2.2.2.2.2.2]
    simp only [choose_cast_eq, desc_0, desc_1, desc_2, desc_3, desc_4, desc_5, desc_6]
    norm_num [Nat.factorial]; ring
  · rw [hexp 1, c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2.1, c1.2.2.2.2.2.2]
    simp only [choose_cast_eq, desc_0, desc_1, desc_2, desc_3, desc_4, desc_5, desc_6]
    norm_num [Nat.factorial]; ring
  · rw [hexp 2, c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.1, c2.2.2.2.2.2.1, c2.2.2.2.2.2.2]
    simp only [choose_cast_eq, desc_0, desc_1, desc_2, desc_3, desc_4, desc_5, desc_6]
    norm_num [Nat.factorial]; ring
  · rw [hexp 3, c3.1, c3.2.1, c3.2.2.1, c3.2.2.2.1, c3.2.2.2.2.1, c3.2.2.2.2.2.1, c3.2.2.2.2.2.2]
    simp only [choose_cast_eq, desc_0, desc_1, desc_2, desc_3, desc_4, desc_5, desc_6]
    norm_num [Nat.factorial]; ring

private lemma sum_choose_hockey (n w : ℕ) :
    ∑ j ∈ Finset.range (w + 1), (n + (w - j) - 1).choose (w - j) = (n + w).choose w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, show ∀ j : ℕ, w + 1 - (j + 1) = w - j by intro j; omega]
    rw [ih]
    have h1 : n + (w + 1) = (n + w) + 1 := by omega
    rw [h1, show n + w + 1 - 1 = n + w by omega, Nat.choose_succ_succ, add_comm]

private lemma extras_closed (n w : ℕ) :
    extras n w = ((n + w - 1).choose w : ℚ) := by
  induction n generalizing w with
  | zero =>
    cases w with
    | zero => simp [extras]
    | succ r => simp [extras]
  | succ n ih =>
    unfold extras
    have hterm : ∀ j ∈ Finset.range (w + 1),
        extras n (w - j) = ((n + (w - j) - 1).choose (w - j) : ℚ) :=
      fun j _ => ih (w - j)
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_choose_hockey,
      show n + 1 + w - 1 = n + w by omega]

private lemma extras_poly (n : ℕ) :
    extras n 0 = 1 ∧
    extras n 1 = (n : ℚ) ∧
    extras n 2 = (n : ℚ) * ((n : ℚ) + 1) / 2 ∧
    extras n 3 = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [extras_closed]; simp
  · rw [extras_closed]; simp
  · rw [extras_closed, show n + 2 - 1 = n + 1 by omega, choose_cast_eq, desc_2]
    norm_num [Nat.factorial]; ring
  · rw [extras_closed, show n + 3 - 1 = n + 2 by omega, choose_cast_eq, desc_3]
    norm_num [Nat.factorial]; ring

private lemma layer_succ_0 (n h : ℕ) :
    layer n (h + 1) 0 = 4 * layer n h 0 := by
  rw [layer]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, (extras_poly n).1]
  ring

private lemma layer_succ_1 (n h : ℕ) :
    layer n (h + 1) 1 = 3 * (layer n h 0 * extras n 1 + layer n h 1) := by
  rw [layer]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, (extras_poly n).1]
  ring

private lemma layer_succ_2 (n h : ℕ) :
    layer n (h + 1) 2 = 2 * (layer n h 0 * extras n 2 + layer n h 1 * extras n 1 + layer n h 2) := by
  rw [layer]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, show 2 - 1 = 1 by omega, Nat.sub_self, (extras_poly n).1]
  ring

private lemma layer_succ_3 (n h : ℕ) :
    layer n (h + 1) 3 =
      layer n h 0 * extras n 3 + layer n h 1 * extras n 2 + layer n h 2 * extras n 1 + layer n h 3 := by
  rw [layer]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, Nat.sub_self, (extras_poly n).1]
  ring

private lemma a_poly_all (n : ℕ) :
    a n = 198 * (n : ℚ) ^ 6 + 35807 / 12 * (n : ℚ) ^ 5 + 204911 / 12 * (n : ℚ) ^ 4 +
      214827 / 4 * (n : ℚ) ^ 3 + 998209 / 12 * (n : ℚ) ^ 2 + 180451 / 3 * (n : ℚ) + 16384 := by
  rcases layer0_poly n with ⟨l0, l1, l2, l3⟩
  rcases extras_poly n with ⟨_, e1, e2, e3⟩
  unfold a
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [layer_succ_0, layer_succ_1, layer_succ_2, layer_succ_3, e1, e2, e3, l0, l1, l2, l3]
  ring

private lemma a_poly (n : ℕ) (_hn : 1 ≤ n) :
    a n = 198 * (n : ℚ) ^ 6 + 35807 / 12 * (n : ℚ) ^ 5 + 204911 / 12 * (n : ℚ) ^ 4 +
      214827 / 4 * (n : ℚ) ^ 3 + 998209 / 12 * (n : ℚ) ^ 2 + 180451 / 3 * (n : ℚ) + 16384 :=
  a_poly_all n

private lemma a_rec (n : ℕ) (hn : 7 < n) :
    a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
      21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
    show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega,
    show m + 7 - 7 = m by omega, a_poly_all]
  push_cast; ring

private lemma coeff_ofNat_mul (c : ℕ) [c.AtLeastTwo] (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℚ) * f) =
      (OfNat.ofNat c : ℚ) * PowerSeries.coeff n f := by
  rw [show (OfNat.ofNat c : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat c : ℚ) from
    (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) c).symm, PowerSeries.coeff_C_mul]

private lemma a_gf :
    let X : PowerSeries ℚ := PowerSeries.X
    PowerSeries.mk (fun n => if n = 0 then 0 else a n) * (1 - X) ^ 7 =
      X * (233683 - 355334 * X + 592371 * X ^ 2 - 563481 * X ^ 3 +
        333624 * X ^ 4 - 114687 * X ^ 5 + 16384 * X ^ 6) := by
  intro X
  let f : ℕ → ℚ := fun n => if n = 0 then 0 else a n
  have hl : PowerSeries.mk f * (1 - X) ^ 7 =
      PowerSeries.mk f - 7 * (X ^ 1 * PowerSeries.mk f) + 21 * (X ^ 2 * PowerSeries.mk f) -
      35 * (X ^ 3 * PowerSeries.mk f) + 35 * (X ^ 4 * PowerSeries.mk f) -
      21 * (X ^ 5 * PowerSeries.mk f) + 7 * (X ^ 6 * PowerSeries.mk f) -
      X ^ 7 * PowerSeries.mk f := by ring
  have hr : X * (233683 - 355334 * X + 592371 * X ^ 2 - 563481 * X ^ 3 +
      333624 * X ^ 4 - 114687 * X ^ 5 + 16384 * X ^ 6) =
      233683 * X ^ 1 - 355334 * X ^ 2 + 592371 * X ^ 3 - 563481 * X ^ 4 +
      333624 * X ^ 5 - 114687 * X ^ 6 + 16384 * X ^ 7 := by ring
  change PowerSeries.mk f * (1 - X) ^ 7 = _
  rw [hl, hr]
  ext n
  have hX : ∀ k, PowerSeries.coeff n (X ^ k * PowerSeries.mk f) =
      if k ≤ n then f (n - k) else 0 := fun k => by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [PowerSeries.coeff_mk]
  have hCX : ∀ (c : ℕ) [c.AtLeastTwo] (k : ℕ),
      PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℚ) * X ^ k) =
        if n = k then (OfNat.ofNat c : ℚ) else 0 := fun c _ k => by
    rw [coeff_ofNat_mul, PowerSeries.coeff_X_pow]; split_ifs <;> ring
  have h7 : ∀ g : PowerSeries ℚ, PowerSeries.coeff n (7 * g) = 7 * PowerSeries.coeff n g :=
    fun g => coeff_ofNat_mul 7 g n
  have h21 : ∀ g : PowerSeries ℚ, PowerSeries.coeff n (21 * g) = 21 * PowerSeries.coeff n g :=
    fun g => coeff_ofNat_mul 21 g n
  have h35 : ∀ g : PowerSeries ℚ, PowerSeries.coeff n (35 * g) = 35 * PowerSeries.coeff n g :=
    fun g => coeff_ofNat_mul 35 g n
  simp only [map_add, map_sub, h7, h21, h35, hX, hCX, PowerSeries.coeff_mk]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => norm_num [f, a_poly_all]
  | m + 8 =>
    have hr := a_rec (m + 8) (by omega)
    simp only [show 7 ≤ m + 8 by omega,
      show ¬(m + 8 = 1) by omega, show ¬(m + 8 = 2) by omega, show ¬(m + 8 = 3) by omega,
      show ¬(m + 8 = 4) by omega, show ¬(m + 8 = 5) by omega, show ¬(m + 8 = 6) by omega,
      show ¬(m + 8 = 7) by omega, ↓reduceIte, f,
      show m + 8 - 7 ≠ 0 by omega, show m + 8 ≠ 0 by omega,
      show 1 ≤ m + 8 by omega, show 2 ≤ m + 8 by omega, show 3 ≤ m + 8 by omega,
      show 4 ≤ m + 8 by omega, show 5 ≤ m + 8 by omega, show 6 ≤ m + 8 by omega,
      show m + 8 - 1 ≠ 0 by omega, show m + 8 - 2 ≠ 0 by omega, show m + 8 - 3 ≠ 0 by omega,
      show m + 8 - 4 ≠ 0 by omega, show m + 8 - 5 ≠ 0 by omega, show m + 8 - 6 ≠ 0 by omega]
    linarith

/-! ### Part 2: Exact combinatorial bijection with `arrayCount n` -/

private lemma pair_cond_implies_mono {a b c d : ℕ}
    (h1 : b + c ≤ d + a) (h2 : min a c ≤ min b d) : c ≤ d := by
  omega

private lemma pair_cond_implies_mono' {a b c d : ℕ}
    (h1 : b + c ≤ d + a) (h2 : min c a ≤ min d b) : c ≤ d := by
  omega

private def colState (a c : Fin 4) : ℕ := a.val + 4 * c.val

private def pairAdjOK (p q : Fin 4 × Fin 4) : Prop :=
  q.1.val + p.2.val ≤ q.2.val + p.1.val ∧ min p.1.val p.2.val ≤ min q.1.val q.2.val

private instance (p q : Fin 4 × Fin 4) : Decidable (pairAdjOK p q) := by
  unfold pairAdjOK; infer_instance

private lemma pairAdjOK_iff_stepOK (p q : Fin 4 × Fin 4) :
    pairAdjOK p q ↔ stepOK (colState p.1 p.2) (colState q.1 q.2) = true := by
  unfold pairAdjOK stepOK colState
  simp only [decide_eq_true_eq]
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  omega

private def validTopSeq (n : ℕ) (x : Fin (n + 1) → Fin 4 × Fin 4) : Prop :=
  ∀ j : Fin n, pairAdjOK (x j.castSucc) (x j.succ)

private instance (n : ℕ) (x : Fin (n + 1) → Fin 4 × Fin 4) : Decidable (validTopSeq n x) := by
  unfold validTopSeq; infer_instance

private def topCount (n s e : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
    validTopSeq n x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last n)).2.val = e).card

private lemma topCount_eq_topWays (n s e : ℕ) (hs : s < 16) :
    (topCount n s e : ℚ) = topWays n s e := by
  induction n generalizing s with
  | zero =>
    unfold topCount topWays
    let p0 : Fin 4 × Fin 4 := (⟨s % 4, by omega⟩, ⟨s / 4, by omega⟩)
    have hset : (Finset.univ.filter fun x : Fin 1 → Fin 4 × Fin 4 =>
        validTopSeq 0 x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last 0)).2.val = e) =
        if s / 4 = e then {fun _ => p0} else ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, validTopSeq, IsEmpty.forall_iff,
        Fin.last_zero]
      split_ifs with he
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨hcol, _⟩
          funext j; fin_cases j
          unfold colState at hcol; apply Prod.ext <;> apply Fin.ext <;> dsimp [p0] <;> omega
        · rintro rfl; unfold colState; dsimp [p0]; omega
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨hcol, hx⟩; unfold colState at hcol; omega
    rw [hset]; split_ifs <;> simp
  | succ n ih =>
    unfold topWays
    let S := Finset.univ.filter fun x : Fin (n + 2) → Fin 4 × Fin 4 =>
      validTopSeq (n + 1) x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last (n + 1))).2.val = e
    let part := fun t : ℕ => S.filter fun x => colState (x 1).1 (x 1).2 = t
    have hsum : S.card = ∑ t ∈ Finset.range 16, (part t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, part, Finset.mem_filter]
        constructor
        · intro hx
          refine ⟨colState (x 1).1 (x 1).2, ?_, hx, rfl⟩
          unfold colState; have := (x 1).1.isLt; have := (x 1).2.isLt; omega
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro t1 _ t2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    change (S.card : ℚ) = _
    rw [hsum]; push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    by_cases hok : stepOK s t = true
    · rw [if_pos hok, ← ih t ht]
      congr 1
      let p0 : Fin 4 × Fin 4 := (⟨s % 4, by omega⟩, ⟨s / 4, by omega⟩)
      refine Finset.card_bij (fun x _ => fun j : Fin (n + 1) => x j.succ) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hS, ht1⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hval, _, he⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ht1, he⟩
        intro j; exact hval j.succ
      · intro x hx y hy hEq
        rcases Finset.mem_filter.mp hx with ⟨hSx, _⟩
        rcases Finset.mem_filter.mp hy with ⟨hSy, _⟩
        have hcx := (Finset.mem_filter.mp hSx).2.2.1
        have hcy := (Finset.mem_filter.mp hSy).2.2.1
        funext j
        refine Fin.cases ?_ ?_ j
        · unfold colState at hcx hcy; apply Prod.ext <;> apply Fin.ext <;> omega
        · intro k; exact congrFun hEq k
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨_, hval, hcol1, he⟩
        let x : Fin (n + 2) → Fin 4 × Fin 4 := Fin.cons p0 y
        refine ⟨x, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, he⟩, hcol1⟩
          · intro j
            refine Fin.cases ?_ ?_ j
            · rw [pairAdjOK_iff_stepOK]
              have hp0 : colState p0.1 p0.2 = s := by unfold colState; dsimp [p0]; omega
              simpa [x, hp0, hcol1] using hok
            · intro k; exact hval k
          · simp only [x, Fin.cons_zero, colState, p0]; omega
        · funext k; simp [x]
    · rw [if_neg hok]
      have hemp : part t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hS, ht1⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hval, hs0, _⟩
        have h0 := (pairAdjOK_iff_stepOK (x 0) (x 1)).mp (hval 0)
        rw [hs0, ht1] at h0
        exact hok h0
      rw [hemp]; simp

private lemma validTopSeq_mono {n : ℕ} {x : Fin (n + 1) → Fin 4 × Fin 4} (h : validTopSeq n x)
    {j₁ j₂ : Fin (n + 1)} (hle : j₁ ≤ j₂) : (x j₁).2.val ≤ (x j₂).2.val := by
  have hstep : ∀ j : Fin n, (x j.castSucc).2.val ≤ (x j.succ).2.val :=
    fun j => pair_cond_implies_mono (h j).1 (h j).2
  have hnat : ∀ k : ℕ, (hk : j₁.val + k < n + 1) → (x j₁).2.val ≤ (x ⟨j₁.val + k, hk⟩).2.val := by
    intro k; induction k with
    | zero => intro _; exact le_refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep ⟨j₁.val + k, by omega⟩
      exact le_trans h1 h2
  have hj := hnat (j₂.val - j₁.val) (by omega)
  have hEq : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin (n + 1)) = j₂ := Fin.ext (by dsimp only; omega)
  rwa [hEq] at hj

private lemma layer0_eq_topCard (n u : ℕ) :
    ((Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
      validTopSeq n x ∧ (x (Fin.last n)).2.val - (x 0).2.val = u).card : ℚ) = layer n 0 u := by
  unfold layer
  let S := Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
    validTopSeq n x ∧ (x (Fin.last n)).2.val - (x 0).2.val = u
  let part := fun s : ℕ => Finset.univ.filter fun x : Fin (n + 1) → Fin 4 × Fin 4 =>
    validTopSeq n x ∧ colState (x 0).1 (x 0).2 = s ∧ (x (Fin.last n)).2.val = s / 4 + u
  have hsum : S.card = ∑ s ∈ Finset.range 16, (part s).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, S, part, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, hdiff⟩
        have hle := validTopSeq_mono hv (Fin.zero_le (Fin.last n))
        have hdiv : colState (x 0).1 (x 0).2 / 4 = (x 0).2.val := by
          unfold colState; have := (x 0).1.isLt; omega
        refine ⟨colState (x 0).1 (x 0).2, ?_, hv, rfl, by omega⟩
        unfold colState; have := (x 0).1.isLt; have := (x 0).2.isLt; omega
      · rintro ⟨s, _, hv, hcol, hlast⟩
        have hdiv : s / 4 = (x 0).2.val := by
          rw [← hcol]; unfold colState; have := (x 0).1.isLt; omega
        exact ⟨hv, by omega⟩
    · intro s1 _ s2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
  change (S.card : ℚ) = _
  rw [hsum]; push_cast
  refine Finset.sum_congr rfl fun s hs => topCount_eq_topWays n s (s / 4 + u) (Finset.mem_range.mp hs)

/-! ### Part 3: Counting compositions `extras` and adding rows `layer` -/

private def compFinset (n w : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (w + 1)).filter fun e => ∑ j, e j = w

private lemma mem_compFinset (n w : ℕ) (e : Fin n → ℕ) :
    e ∈ compFinset n w ↔ ∑ j, e j = w := by
  simp only [compFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => ?_, hsum⟩
    have hle : e j ≤ ∑ i : Fin n, e i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma compFinset_card (n w : ℕ) : ((compFinset n w).card : ℚ) = extras n w := by
  induction n generalizing w with
  | zero =>
    unfold extras
    by_cases hw : w = 0
    · subst hw
      have hset : compFinset 0 0 = {fun j => j.elim0} := by
        ext e; rw [mem_compFinset]; simp only [Finset.mem_singleton, Finset.univ_eq_empty,
          Finset.sum_empty, true_iff]
        funext j; exact j.elim0
      simp [hset]
    · have hset : compFinset 0 w = ∅ := by
        ext e; rw [mem_compFinset]; simp [Ne.symm hw]
      simp [hset, hw]
  | succ n ih =>
    unfold extras
    let part := fun j : ℕ => (compFinset (n + 1) w).filter fun e => e 0 = j
    have hsum : (compFinset (n + 1) w).card = ∑ j ∈ Finset.range (w + 1), (part j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_range, part, Finset.mem_filter]
        constructor
        · intro he
          have hs := (mem_compFinset _ _ e).mp he
          have hle : e 0 ≤ ∑ i, e i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          exact ⟨e 0, by omega, he, rfl⟩
        · rintro ⟨_, _, he, _⟩; exact he
      · intro j1 _ j2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum]; push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← ih (w - j)]; congr 1
    refine Finset.card_bij (fun e _ => fun k : Fin n => e k.succ) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨hmem, h0⟩
      rw [mem_compFinset] at hmem ⊢
      rw [Fin.sum_univ_succ, h0] at hmem; omega
    · intro e1 he1 e2 he2 hEq
      funext i
      refine Fin.cases ?_ (fun k => congrFun hEq k) i
      exact (Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm
    · intro f hf
      rw [mem_compFinset] at hf
      refine ⟨Fin.cons j f, Finset.mem_filter.mpr ⟨(mem_compFinset _ _ _).mpr ?_, by simp⟩, ?_⟩
      · rw [Fin.sum_univ_succ]; simp [hf]; omega
      · funext k; simp

private def rowValid (n : ℕ) (r r' : Fin (n + 1) → Fin 4) : Prop :=
  (∀ j : Fin n, (r j.succ).val + (r' j.castSucc).val ≤ (r' j.succ).val + (r j.castSucc).val) ∧
  (∀ j : Fin n, min (r' j.castSucc).val (r j.castSucc).val ≤ min (r' j.succ).val (r j.succ).val)

private instance (n : ℕ) (r r' : Fin (n + 1) → Fin 4) : Decidable (rowValid n r r') := by
  unfold rowValid; infer_instance

private lemma next_row_card (n : ℕ) (r : Fin (n + 1) → Fin 4)
    (hrmono : ∀ j : Fin n, (r j.castSucc).val ≤ (r j.succ).val) (u : ℕ) (hu : u < 4) :
    let v := (r (Fin.last n)).val - (r 0).val
    ((Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
        rowValid n r r' ∧ (r' (Fin.last n)).val - (r' 0).val = u).card : ℚ) =
      if v ≤ u then ((4 - u : ℕ) : ℚ) * extras n (u - v) else 0 := by
  intro v
  have hrmono_le : ∀ {j₁ j₂ : Fin (n + 1)}, j₁ ≤ j₂ → (r j₁).val ≤ (r j₂).val := by
    intro j₁ j₂ hle
    have hnat : ∀ k : ℕ, (hk : j₁.val + k < n + 1) → (r j₁).val ≤ (r ⟨j₁.val + k, hk⟩).val := by
      intro k; induction k with
      | zero => intro _; exact le_refl _
      | succ k ih =>
        intro hk
        exact le_trans (ih (by omega)) (hrmono ⟨j₁.val + k, by omega⟩)
    have hj := hnat (j₂.val - j₁.val) (by omega)
    have hEq : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin (n + 1)) = j₂ := Fin.ext (by dsimp only; omega)
    rwa [hEq] at hj
  have hsum_mono : ∀ (f : Fin (n + 1) → Fin 4),
      (∀ j : Fin n, (f j.castSucc).val ≤ (f j.succ).val) →
      ∑ j : Fin n, ((f j.succ).val - (f j.castSucc).val) = (f (Fin.last n)).val - (f 0).val := by
    intro f hfm
    have ht : ∀ m : ℕ, (hm : m ≤ n) →
        ∑ j : Fin m, ((f ⟨j.val + 1, by omega⟩).val - (f ⟨j.val, by omega⟩).val) =
          (f ⟨m, by omega⟩).val - (f 0).val := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (by omega)
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hprev]
        have h0 : (f 0).val ≤ (f ⟨m, by omega⟩).val := by
          have hk : ∀ k : ℕ, (hk : k ≤ m) → (f 0).val ≤ (f ⟨k, by omega⟩).val := by
            intro k; induction k with
            | zero => intro _; exact le_refl _
            | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hfm ⟨k, by omega⟩)
          exact hk m (le_refl m)
        have hs := hfm ⟨m, by omega⟩
        dsimp at hs ⊢; omega
    have hfin : ∑ j : Fin n, ((f ⟨j.val + 1, by omega⟩).val - (f ⟨j.val, by omega⟩).val) =
        (f (Fin.last n)).val - (f 0).val := ht n (le_refl n)
    rw [← hfin]; rfl
  have hsum_r : ∑ j : Fin n, ((r j.succ).val - (r j.castSucc).val) = v := hsum_mono r hrmono
  let S := Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
    rowValid n r r' ∧ (r' (Fin.last n)).val - (r' 0).val = u
  by_cases hvu : v ≤ u
  · rw [if_pos hvu, ← compFinset_card n (u - v)]
    change (S.card : ℚ) = ((4 - u : ℕ) : ℚ) * ((compFinset n (u - v)).card : ℚ)
    have hprod : ((Finset.range (4 - u)) ×ˢ compFinset n (u - v)).card =
        (4 - u) * (compFinset n (u - v)).card := by
      rw [Finset.card_product, Finset.card_range]
    have hbij : S.card = ((Finset.range (4 - u)) ×ˢ compFinset n (u - v)).card := by
      refine Finset.card_bij
        (fun r' _ => ((r' 0).val, fun j : Fin n =>
          ((r' j.succ).val - (r' j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val)))
        ?_ ?_ ?_
      · intro r' hr'
        rcases Finset.mem_filter.mp hr' with ⟨_, ⟨h1, h2⟩, hlast⟩
        have hr'm : ∀ j : Fin n, (r' j.castSucc).val ≤ (r' j.succ).val :=
          fun j => pair_cond_implies_mono' (h1 j) (h2 j)
        have hsum_r' : ∑ j : Fin n, ((r' j.succ).val - (r' j.castSucc).val) = u := by
          rw [hsum_mono r' hr'm, hlast]
        have hr'0_le : (r' 0).val ≤ (r' (Fin.last n)).val := by
          have h0 : ∀ k : ℕ, (hk : k ≤ n) → (r' 0).val ≤ (r' ⟨k, by omega⟩).val := by
            intro k; induction k with
            | zero => intro _; exact le_refl _
            | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hr'm ⟨k, by omega⟩)
          simpa [Fin.last] using h0 n (le_refl n)
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := (r' (Fin.last n)).isLt; omega),
          (mem_compFinset _ _ _).mpr ?_⟩
        have hadd : ∑ j : Fin n,
            (((r' j.succ).val - (r' j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val)) +
            ∑ j : Fin n, ((r j.succ).val - (r j.castSucc).val) =
            ∑ j : Fin n, ((r' j.succ).val - (r' j.castSucc).val) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := h1 j; have := hrmono j; have := hr'm j; omega
        rw [hsum_r, hsum_r'] at hadd
        dsimp only
        omega
      · intro a ha b hb hEq
        have hd : (a 0).val = (b 0).val := congrArg Prod.fst hEq
        have he : ∀ j : Fin n,
            ((a j.succ).val - (a j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val) =
            ((b j.succ).val - (b j.castSucc).val) - ((r j.succ).val - (r j.castSucc).val) :=
          fun j => congrFun (congrArg Prod.snd hEq) j
        have ham := fun j : Fin n => pair_cond_implies_mono' ((Finset.mem_filter.mp ha).2.1.1 j) ((Finset.mem_filter.mp ha).2.1.2 j)
        have hbm := fun j : Fin n => pair_cond_implies_mono' ((Finset.mem_filter.mp hb).2.1.1 j) ((Finset.mem_filter.mp hb).2.1.2 j)
        have hval : ∀ k : ℕ, (hk : k < n + 1) → (a ⟨k, hk⟩).val = (b ⟨k, hk⟩).val := by
          intro k; induction k with
          | zero => intro _; exact hd
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := he ⟨k, by omega⟩
            have ha1 := (Finset.mem_filter.mp ha).2.1.1 ⟨k, by omega⟩
            have hb1 := (Finset.mem_filter.mp hb).2.1.1 ⟨k, by omega⟩
            have hr1 := hrmono ⟨k, by omega⟩
            have ham1 := ham ⟨k, by omega⟩
            have hbm1 := hbm ⟨k, by omega⟩
            dsimp at h2 ha1 hb1 hr1 ham1 hbm1; omega
        funext j; exact Fin.ext (hval j.val j.isLt)
      · rintro ⟨d, e⟩ hde
        rcases Finset.mem_product.mp hde with ⟨hd, he⟩
        rw [Finset.mem_range] at hd
        rw [mem_compFinset] at he
        let f : Fin (n + 1) → ℕ := fun k =>
          d + ((r k).val - (r 0).val) + ∑ j : Fin n, if j.val < k.val then e j else 0
        have hf_bound : ∀ k : Fin (n + 1), f k < 4 := by
          intro k
          have hrk : (r k).val - (r 0).val ≤ v := by
            have h1 := hrmono_le (Fin.le_last k)
            have h2 := hrmono_le (Fin.zero_le k)
            omega
          have hse : ∑ j : Fin n, (if j.val < k.val then e j else 0) ≤ u - v := by
            calc ∑ j : Fin n, (if j.val < k.val then e j else 0)
                ≤ ∑ j : Fin n, e j := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
              _ = u - v := he
          dsimp [f]; omega
        let r' : Fin (n + 1) → Fin 4 := fun k => ⟨f k, hf_bound k⟩
        have hstep_f : ∀ j : Fin n,
            f j.succ = f j.castSucc + ((r j.succ).val - (r j.castSucc).val) + e j := by
          intro j
          have hsum_step : (∑ i : Fin n, if i.val < j.val + 1 then e i else 0) =
              (∑ i : Fin n, if i.val < j.val then e i else 0) + e j := by
            have hpt : ∀ i : Fin n,
                (if i.val < j.val + 1 then e i else 0) =
                  (if i.val < j.val then e i else 0) + (if i = j then e j else 0) := by
              intro i
              by_cases hij : i = j
              · subst hij; simp
              · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
                simp [hij]; split_ifs <;> omega
            rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          have hr0 := hrmono_le (Fin.zero_le j.castSucc)
          have hr1 := hrmono j
          dsimp [f]; rw [hsum_step]; omega
        refine ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro j
          have hsf := hstep_f j
          have hr1 := hrmono j
          change (r j.succ).val + f j.castSucc ≤ f j.succ + (r j.castSucc).val
          omega
        · intro j
          have hsf := hstep_f j
          have hr1 := hrmono j
          dsimp [r']; omega
        · have hf0 : f 0 = d := by simp [f]
          have hfl : f (Fin.last n) = d + u := by
            dsimp [f]; simp only [show ∀ j : Fin n, j.val < n from fun j => j.isLt,
              ↓reduceIte, he]
            change d + v + (u - v) = d + u; omega
          change f (Fin.last n) - f 0 = u; omega
        · apply Prod.ext
          · simp [r', f]
          · funext j
            have hsf := hstep_f j
            have hr1 := hrmono j
            dsimp [r']; omega
    rw [hbij, hprod]; push_cast; rfl
  · rw [if_neg hvu]
    have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r' hr'
      rcases Finset.mem_filter.mp hr' with ⟨_, ⟨h1, h2⟩, hlast⟩
      have hdiff_le : ∀ j : Fin n,
          (r j.succ).val - (r j.castSucc).val ≤ (r' j.succ).val - (r' j.castSucc).val := by
        intro j; have := h1 j; have := hrmono j; have := pair_cond_implies_mono' (h1 j) (h2 j); omega
      have hr'm : ∀ j : Fin n, (r' j.castSucc).val ≤ (r' j.succ).val :=
        fun j => pair_cond_implies_mono' (h1 j) (h2 j)
      have hsum_r' : ∑ j : Fin n, ((r' j.succ).val - (r' j.castSucc).val) = u := by
        rw [hsum_mono r' hr'm, hlast]
      have hle : v ≤ u := by
        rw [← hsum_r, ← hsum_r']
        exact Finset.sum_le_sum fun j _ => hdiff_le j
      exact hvu hle
    change (S.card : ℚ) = 0
    rw [hemp]; simp

private def validPrefix (h n : ℕ) (x : Fin (h + 2) → Fin (n + 1) → Fin 4) : Prop :=
  ∀ i : Fin (h + 1), rowValid n (x i.castSucc) (x i.succ)

private instance (h n : ℕ) (x : Fin (h + 2) → Fin (n + 1) → Fin 4) : Decidable (validPrefix h n x) := by
  unfold validPrefix; infer_instance

private lemma validPrefix_bottom_mono {h n : ℕ} {x : Fin (h + 2) → Fin (n + 1) → Fin 4}
    (hx : validPrefix h n x) (j : Fin n) :
    (x (Fin.last (h + 1)) j.castSucc).val ≤ (x (Fin.last (h + 1)) j.succ).val := by
  have hi := hx (Fin.last h)
  exact pair_cond_implies_mono' (hi.1 j) (hi.2 j)

private lemma layer_eq_prefixCard (n h u : ℕ) (hu : u < 4) :
    ((Finset.univ.filter fun x : Fin (h + 2) → Fin (n + 1) → Fin 4 =>
      validPrefix h n x ∧
        (x (Fin.last (h + 1)) (Fin.last n)).val - (x (Fin.last (h + 1)) 0).val = u).card : ℚ) =
      layer n h u := by
  induction h generalizing u with
  | zero =>
    rw [← layer0_eq_topCard n u]; congr 1
    refine Finset.card_bij
      (fun x _ => fun j : Fin (n + 1) => (x 0 j, x 1 j)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hvp, hd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd⟩
      intro j; exact ⟨(hvp 0).1 j, by rw [Nat.min_comm, Nat.min_comm (x 0 j.succ).val]; exact (hvp 0).2 j⟩
    · intro x _ y _ hEq
      funext i j
      fin_cases i
      · exact congrArg Prod.fst (congrFun hEq j)
      · exact congrArg Prod.snd (congrFun hEq j)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hv, hd⟩
      let x : Fin 2 → Fin (n + 1) → Fin 4 := fun i j => if i = 0 then (p j).1 else (p j).2
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd⟩, ?_⟩
      · intro i; fin_cases i
        exact ⟨fun j => (hv j).1, fun j => by
          dsimp [x]; rw [Nat.min_comm, Nat.min_comm (p j.succ).2.val]; exact (hv j).2⟩
      · funext j; simp [x]
  | succ h ih =>
    unfold layer
    let S := Finset.univ.filter fun x : Fin (h + 3) → Fin (n + 1) → Fin 4 =>
      validPrefix (h + 1) n x ∧
        (x (Fin.last (h + 2)) (Fin.last n)).val - (x (Fin.last (h + 2)) 0).val = u
    let P := fun v : ℕ => Finset.univ.filter fun x : Fin (h + 2) → Fin (n + 1) → Fin 4 =>
      validPrefix h n x ∧
        (x (Fin.last (h + 1)) (Fin.last n)).val - (x (Fin.last (h + 1)) 0).val = v
    let F := fun v : ℕ => (P v).sigma fun x =>
      Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
        rowValid n (x (Fin.last (h + 1))) r' ∧ (r' (Fin.last n)).val - (r' 0).val = u
    have hsum : (S.card : ℚ) = ∑ v ∈ Finset.range (u + 1), ((F v).card : ℚ) := by
      have hnat : S.card = ∑ v ∈ Finset.range (u + 1), (F v).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun x _ => ⟨(x (Fin.last (h + 1)).castSucc (Fin.last n)).val -
              (x (Fin.last (h + 1)).castSucc 0).val,
            ⟨fun i => x i.castSucc, x (Fin.last (h + 2))⟩⟩)
          ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hvp, hlast⟩
          have hmono_b := validPrefix_bottom_mono (show validPrefix h n (fun i => x i.castSucc) from fun i => hvp i.castSucc)
          have hlast_v := hvp (Fin.last (h + 1))
          have hdiff_le : (x (Fin.last (h + 1)).castSucc (Fin.last n)).val -
              (x (Fin.last (h + 1)).castSucc 0).val ≤ u := by
            have hrm := fun j : Fin n => hmono_b j
            have hr'm := fun j : Fin n => pair_cond_implies_mono' (hlast_v.1 j) (hlast_v.2 j)
            have hstep : ∀ m : ℕ, (hm : m ≤ n) →
                (x (Fin.last (h + 1)).castSucc ⟨m, by omega⟩).val -
                  (x (Fin.last (h + 1)).castSucc 0).val ≤
                (x (Fin.last (h + 2)) ⟨m, by omega⟩).val - (x (Fin.last (h + 2)) 0).val := by
              intro m; induction m with
              | zero => intro _; simp
              | succ m ihm =>
                intro hm
                have h1 := ihm (by omega)
                have h2 := hlast_v.1 ⟨m, by omega⟩
                have h3 := hrm ⟨m, by omega⟩
                have h4 := hr'm ⟨m, by omega⟩
                have hls : (Fin.last (h + 1)).succ = Fin.last (h + 2) := Fin.succ_last (h + 1)
                rw [hls] at h2 h4
                have hm0 : (x (Fin.last (h + 1)).castSucc 0).val ≤
                    (x (Fin.last (h + 1)).castSucc ⟨m, by omega⟩).val := by
                  have h0 : ∀ k : ℕ, (hk : k ≤ m) → (x (Fin.last (h + 1)).castSucc 0).val ≤
                      (x (Fin.last (h + 1)).castSucc ⟨k, by omega⟩).val := by
                    intro k; induction k with
                    | zero => intro _; exact le_refl _
                    | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hrm ⟨k, by omega⟩)
                  exact h0 m (le_refl m)
                have hm0' : (x (Fin.last (h + 2)) 0).val ≤ (x (Fin.last (h + 2)) ⟨m, by omega⟩).val := by
                  have h0 : ∀ k : ℕ, (hk : k ≤ m) → (x (Fin.last (h + 2)) 0).val ≤ (x (Fin.last (h + 2)) ⟨k, by omega⟩).val := by
                    intro k; induction k with
                    | zero => intro _; exact le_refl _
                    | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hr'm ⟨k, by omega⟩)
                  exact h0 m (le_refl m)
                dsimp at h2 h3 h4 ⊢; omega
            have hfin := hstep n (le_refl n)
            rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl, hlast] at hfin
            exact hfin
          refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hvp i.castSucc, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_v, hlast⟩⟩
        · intro x _ y _ hEq
          have hpair : (⟨fun i => x i.castSucc, x (Fin.last (h + 2))⟩ :
              Σ _ : Fin (h + 2) → Fin (n + 1) → Fin 4, Fin (n + 1) → Fin 4) =
              ⟨fun i => y i.castSucc, y (Fin.last (h + 2))⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          have hp := Sigma.mk.inj_iff.mp hpair
          funext i
          refine Fin.lastCases (eq_of_heq hp.2) (fun k => congrFun hp.1 k) i
        · rintro ⟨v, x, r'⟩ hmem
          rcases Finset.mem_sigma.mp hmem with ⟨_, hs⟩
          rcases Finset.mem_sigma.mp hs with ⟨hx, hr'⟩
          rcases Finset.mem_filter.mp hx with ⟨_, hvp, hv⟩
          rcases Finset.mem_filter.mp hr' with ⟨_, hrv, hlast⟩
          let y : Fin (h + 3) → Fin (n + 1) → Fin 4 := Fin.snoc x r'
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa [y] using hlast⟩, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · rw [show y (Fin.last (h + 1)).castSucc = x (Fin.last (h + 1)) from Fin.snoc_castSucc _ _ _,
                show y (Fin.last (h + 1)).succ = r' from by rw [Fin.succ_last]; exact Fin.snoc_last _ _]
              exact hrv
            · intro k
              rw [show y k.castSucc.castSucc = x k.castSucc from Fin.snoc_castSucc _ _ _,
                show y k.castSucc.succ = x k.succ from by rw [Fin.succ_castSucc]; exact Fin.snoc_castSucc _ _ _]
              exact hvp k
          · refine Sigma.ext (by simpa [y] using hv) (heq_of_eq ?_)
            simp [y, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hnat]; push_cast; rfl
    change (S.card : ℚ) = _
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    have hcard_F : ((F v).card : ℚ) =
        ∑ x ∈ P v, ((Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
          rowValid n (x (Fin.last (h + 1))) r' ∧ (r' (Fin.last n)).val - (r' 0).val = u).card : ℚ) := by
      unfold F; rw [Finset.card_sigma]; push_cast; rfl
    rw [hcard_F]
    have hterm : ∀ x ∈ P v,
        ((Finset.univ.filter fun r' : Fin (n + 1) → Fin 4 =>
          rowValid n (x (Fin.last (h + 1))) r' ∧ (r' (Fin.last n)).val - (r' 0).val = u).card : ℚ) =
          ((4 - u : ℕ) : ℚ) * extras n (u - v) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hvp, hxv⟩
      have hnr := next_row_card n (x (Fin.last (h + 1))) (validPrefix_bottom_mono hvp) u hu
      dsimp only at hnr
      rw [hxv, if_pos (by omega)] at hnr
      exact hnr
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ih v (by omega)]
    ring

private lemma arrayCount_eq_a (n : ℕ) : (arrayCount n : ℚ) = a n := by
  unfold arrayCount a
  let S := Finset.univ.filter (IsValidArray n)
  let P := fun u : ℕ => Finset.univ.filter fun x : Fin 7 → Fin (n + 1) → Fin 4 =>
    validPrefix 5 n x ∧ (x (Fin.last 6) (Fin.last n)).val - (x (Fin.last 6) 0).val = u
  have hiff : ∀ x : Array7 n, IsValidArray n x ↔ validPrefix 5 n x := by
    intro x; unfold IsValidArray validPrefix rowValid
    exact ⟨fun ⟨h1, h2⟩ i => ⟨fun j => h1 i j, fun j => h2 i j⟩,
      fun h => ⟨fun i j => (h i).1 j, fun i j => (h i).2 j⟩⟩
  have hsum : S.card = ∑ u ∈ Finset.range 4, (P u).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, S, P, Finset.mem_filter,
        Finset.mem_univ, true_and, hiff]
      constructor
      · intro hv
        have := (x (Fin.last 6) (Fin.last n)).isLt
        exact ⟨(x (Fin.last 6) (Fin.last n)).val - (x (Fin.last 6) 0).val, by omega, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  change (S.card : ℚ) = _
  rw [hsum]; push_cast
  exact Finset.sum_congr rfl fun u hu => layer_eq_prefixCard n 5 u (Finset.mem_range.mp hu)

end OMA.P_oeis_a250858_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a250858_c2.main := by
  refine ⟨OMA.P_oeis_a250858_c2.a_poly, OMA.P_oeis_a250858_c2.a_rec,
    OMA.P_oeis_a250858_c2.a_gf, OMA.P_oeis_a250858_c2.arrayCount_eq_a, ?_, ?_, ?_⟩
  · intro n hn; rw [OMA.P_oeis_a250858_c2.arrayCount_eq_a]; exact OMA.P_oeis_a250858_c2.a_poly n hn
  · intro n hn; simp_rw [OMA.P_oeis_a250858_c2.arrayCount_eq_a]; exact OMA.P_oeis_a250858_c2.a_rec n hn
  · simp_rw [OMA.P_oeis_a250858_c2.arrayCount_eq_a]; exact OMA.P_oeis_a250858_c2.a_gf
