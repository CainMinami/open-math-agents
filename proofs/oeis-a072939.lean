import OMAStatements.S_oeis_a072939
import Mathlib

/-!
Proof of the four conjectures of OEIS A072939.

* Dynamics. Write `n - 1 = 2^v * m` with `m` odd. While the difference of a consecutive pair is
  divisible by 4 the rule averages twice. If `v` is odd the difference ends as `2m` and the pair
  grows forever. If `v` is even the pair is `(1 + t m, 1 + (t + 1) m)`, which steps down to
  `(1, 1 + m)`, then `(m - 1, m)`, down to `(0, 1)`, and the sequence is constantly `1`.
  So the terms are the `n` with `n - 1` positive and of odd 2-adic valuation.
* Words. Both `τ` and `σ²` are 4-uniform, sending the letter at `q` to the letters at
  `4q, ..., 4q + 3` of the indicator word of that set.
* Limit. With `C(N)` the count below `N`, `C(2M) + C(M) = M - 1`, so
  `|3 C(N) - N| ≤ 4 log₂ N + 4`, and `C(a k) = k`.
-/

namespace OMA.A072939Proof

open OMA.S_oeis_a072939

/-- The pair of consecutive terms at index `k` is `(x, y)`. -/
def P (n k x y : ℕ) : Prop := c n k = x ∧ c n (k + 1) = y

/-- One step of the recursion. -/
theorem nx {n k x y z : ℕ} (h : P n k x y)
    (hz : x % 2 = y % 2 ∧ y + x = 2 * z ∨ x % 2 ≠ y % 2 ∧ (z + y = 2 * x ∨ z + 2 * x = y)) :
    P n (k + 1) y z := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  rw [c]; split_ifs <;> omega

theorem halve_iter {n : ℕ} : ∀ j k x e, P n k x (x + 4 ^ j * e) →
    ∃ K t, P n K (x + t * e) (x + t * e + e)
  | 0, k, x, e, h => ⟨k, 0, by simpa using h⟩
  | j + 1, k, x, e, h => by
    rw [pow_succ', mul_assoc] at h
    obtain ⟨K, t, h⟩ := halve_iter j _ _ e (nx (nx h (z := x + 2 * (4 ^ j * e)) (by omega))
      (z := x + 2 * (4 ^ j * e) + 4 ^ j * e) (by omega))
    exact ⟨K, 2 * 4 ^ j + t, by rwa [add_mul, mul_assoc, ← add_assoc]⟩

theorem shift_iter {n z m : ℕ} (hm : m % 2 = 1) : ∀ t k, P n k (z + t * m) (z + t * m + m) →
    ∃ K, P n K z (z + m)
  | 0, k, h => ⟨k, by simpa using h⟩
  | t + 1, k, h => by
    rw [add_one_mul] at h
    exact shift_iter hm t _ (nx (nx h (z := z + t * m) (by omega)) (by omega))

theorem not_tendsto_of_const {n k : ℕ} (h : P n k 1 1) :
    ¬ Filter.Tendsto (c n) Filter.atTop Filter.atTop := fun ht => by
  have H : ∀ i, P n (k + i) 1 1 := Nat.rec h fun _ h => nx h (by omega)
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 ht 2
  have := (H N).1 ▸ hN (k + N) (by omega)
  omega

theorem tendsto_of_grow {n k y m : ℕ} (hm : m % 2 = 1) (h : P n k y (y + 2 * m)) :
    Filter.Tendsto (c n) Filter.atTop Filter.atTop := by
  have H : ∀ i, ∃ z ≥ i, P n (k + 2 * i) z (z + 2 * m) := fun i => by
    induction i with
    | zero => exact ⟨y, Nat.zero_le _, h⟩
    | succ i ih =>
      obtain ⟨z, hz, h⟩ := ih
      exact ⟨z + m, by omega, nx (nx h (z := z + m) (by omega)) (by omega)⟩
  refine Filter.tendsto_atTop_atTop.2 fun B => ⟨k + 2 * B, fun j hj => ?_⟩
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = k + 2 * i ∨ j = k + 2 * i + 1 := ⟨(j - k) / 2, by omega⟩
  all_goals
    obtain ⟨z, hz, h1, h2⟩ := H i
    omega

/-- Positive with odd 2-adic valuation (the A036554 property). -/
abbrev T (m : ℕ) : Prop := 0 < m ∧ Odd (padicValNat 2 m)

/-- The dynamics: `c n → ∞` exactly when `T (n - 1)`. -/
theorem inA_eq : inA = fun p => T (p - 1) := by
  refine funext fun n => propext <| (and_congr_right fun hn => ?_).trans <|
    and_iff_right_of_imp fun h => by have := h.1; omega
  rcases Nat.eq_or_lt_of_le hn with rfl | h1
  · exact iff_of_false (not_tendsto_of_const (k := 0) ⟨rfl, rfl⟩) (by simp [T])
  obtain ⟨v, m, hm, hD⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  have hm2 := Nat.odd_iff.mp hm
  rw [T, hD, padicValNat.mul (by positivity) hm.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  rcases Nat.even_or_odd' v with ⟨j, rfl | rfl⟩
  · obtain ⟨K, t, h⟩ := halve_iter j 0 1 m ⟨rfl, show n = 1 + 4 ^ j * m by
      norm_num [pow_mul] at hD; omega⟩
    obtain ⟨L, h⟩ := shift_iter hm2 t K h
    obtain ⟨M, h⟩ := shift_iter (z := 0) (m := 1) rfl (m - 1) _
      (by simpa using nx (nx h (z := m - 1) (by omega)) (z := m - 1 + 1) (by omega))
    exact iff_of_false (not_tendsto_of_const (nx h (z := 1) (by omega))) (by simp [Nat.odd_iff])
  · obtain ⟨K, t, h⟩ := halve_iter j 0 1 (2 * m) ⟨rfl, show n = 1 + 4 ^ j * (2 * m) by
      norm_num [pow_succ, pow_mul, mul_assoc] at hD; omega⟩
    exact iff_of_true (tendsto_of_grow hm2 h) ⟨by have := hm.pos; positivity, j, rfl⟩

theorem not_T_odd {p : ℕ} (hp : p % 2 = 1) : ¬ T p := by
  simp [T, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ p by omega)]

theorem T_two_mul {M : ℕ} (hM : 0 < M) : T (2 * M) ↔ ¬ T M := by
  simp [T, padicValNat.mul two_ne_zero hM.ne', hM, Nat.odd_add]

/-- Fixed points of the two 4-uniform morphisms. -/
theorem word {W f : ℕ → List ℕ} {u v : ℕ} (h0 : W 0 = [v]) (hs : ∀ k, W (k + 1) = (W k).flatMap f)
    (hu : f u = [u, v, u, v]) (hv : f v = [v, v, u, v]) (huv : v ≠ u) :
    inA = fun p => 1 ≤ p ∧ (W p).getD (p - 1) 0 = u := by
  have h : ∀ k, W k = (List.range (4 ^ k)).map fun q => if T q then u else v := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hs, ih, pow_succ']
      generalize 4 ^ k = N
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [List.range_succ, mul_add_one, List.range_add, List.map_append, List.flatMap_append, ih,
          List.map_append]
        have a : T (4 * N) ↔ T N := by
          rcases N.eq_zero_or_pos with rfl | h
          · rfl
          rw [show 4 * N = 2 * (2 * N) by ring, T_two_mul (by omega), T_two_mul h, not_not]
        have b : T (4 * N + 2) := by
          rw [show 4 * N + 2 = 2 * (2 * N + 1) by ring, T_two_mul (by omega)]
          exact not_T_odd (by omega)
        have hf : f (if T N then u else v) = [if T N then u else v, v, u, v] := by
          split_ifs <;> assumption
        simp [List.range_succ, hf, a, eq_true b, not_T_odd (show (4 * N + 1) % 2 = 1 by omega),
          not_T_odd (show (4 * N + 3) % 2 = 1 by omega)]
  refine funext fun p => propext ?_
  rw [inA_eq, h]
  have : p - 1 < 4 ^ p := lt_of_le_of_lt (Nat.sub_le p 1) (Nat.lt_pow_self (by norm_num))
  simp [this, huv.symm.ite_eq_left_iff]
  exact fun h _ => h.le

theorem T_infinite : (Set.ofPred T).Infinite :=
  Set.infinite_of_forall_exists_gt fun a =>
    ⟨2 * (2 * a + 1), (T_two_mul (by omega)).2 (not_T_odd (by omega)), by omega⟩

theorem a_eq (k : ℕ) : a k = Nat.nth T (k - 1) + 1 := by
  rw [a, inA_eq]
  exact (Nat.nth_comp_of_strictMono (p := fun p => T (p - 1)) (strictMono_id.add_const 1)
    (fun k h => ⟨k - 1, Nat.sub_add_cancel (by have := h.1; omega)⟩)
    fun h => (T_infinite ((h.preimage (add_left_injective 1).injOn).subset fun _ h => by simpa using h)).elim).symm

theorem count_rec (M : ℕ) : Nat.count T (2 * M) + Nat.count T M = M - 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add_one, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      if_neg (not_T_odd (p := 2 * M + 1) (by omega))]
    rcases M.eq_zero_or_pos with rfl | h
    · simp [T]
    simp only [T_two_mul h]; split_ifs <;> omega

theorem E_bound (N : ℕ) : |3 * (Nat.count T N : ℤ) - N| ≤ 4 * Nat.log 2 N + 4 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rw [abs_le]
    rcases lt_or_ge N 2 with h | h
    · have := Nat.count_le T (n := N)
      omega
    have := abs_le.1 (ih (N / 2) (by omega))
    have := count_rec (N / 2)
    have := Nat.count_monotone T (Nat.mul_div_le N 2)
    have := Nat.count_monotone T (show N ≤ 2 * (N / 2) + 1 by omega)
    have := Nat.count_succ T (2 * (N / 2))
    rw [Nat.log_of_one_lt_of_le one_lt_two h]
    split_ifs at * <;> omega

theorem limit_part : Filter.Tendsto (fun k => (a k : ℝ) / k) Filter.atTop (nhds 3) := by
  have h : Filter.Tendsto (fun N : ℕ => (3 * (Nat.count T N : ℝ) - N) / N) Filter.atTop (nhds 0) := by
    have := (((Real.isLittleO_logb_id_atTop (b := (2 : ℕ))).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 4).add (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
    rw [mul_zero, add_zero] at this
    refine squeeze_zero_norm (fun N => ?_) this
    have h1 : |3 * (Nat.count T N : ℝ) - N| ≤ 4 * Nat.log 2 N + 4 := by exact_mod_cast E_bound N
    have h2 := Real.natLog_le_logb N 2
    simp only [Function.comp, id, Real.norm_eq_abs, abs_div, Nat.abs_cast, mul_div, ← add_div]
    gcongr
    linarith
  have h2 : Filter.Tendsto a Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => by
      have := (Nat.nth_strictMono T_infinite).le_apply (x := k - 1)
      rw [a_eq, id]; omega) Filter.tendsto_id
  have := (((h.comp h2).add_const 1).inv₀ (by norm_num)).const_mul 3
  rw [zero_add, inv_one, mul_one] at this
  refine this.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have h3 : Nat.count T (a k) = k := by
    rw [a_eq, Nat.count_nth_succ_of_infinite T_infinite]; omega
  have h4 : (a k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [a_eq]; omega)
  rw [Function.comp, h3, div_add_one h4, sub_add_cancel, inv_div]
  field_simp

end OMA.A072939Proof

open OMA.S_oeis_a072939 OMA.A072939Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a072939.main :=
  ⟨fun k _ => a_eq k,
    fun k _ => congrArg (Nat.nth · (k - 1))
      (word (W := fun k => sigmaWord (2 * k)) (f := fun x => (sigma x).flatMap sigma) (u := 0) (v := 1)
        rfl (fun _ => List.flatMap_assoc) rfl rfl (by decide)),
    fun k _ => congrArg (Nat.nth · (k - 1))
      (word (W := tauWord) (u := 1) (v := 0) rfl (fun _ => rfl) rfl rfl (by decide)),
    limit_part⟩
