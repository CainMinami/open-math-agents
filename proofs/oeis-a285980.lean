import OMAStatements.S_oeis_a285980
import Mathlib

namespace OMA.P285980

open OMA.S_oeis_a285980 Filter

theorem tm_le (i : ℕ) : tm i ≤ 1 := by unfold tm; omega

theorem tm_even (j : ℕ) : tm (2 * j) = tm j := by
  rcases j.eq_zero_or_pos with rfl | hj
  · rfl
  · rw [tm, Nat.digits_base_mul one_lt_two hj]; simp [tm]

theorem tm_odd (j : ℕ) : tm (2 * j + 1) = 1 - tm j := by
  rw [tm, add_comm, Nat.digits_add 2 one_lt_two 1 j one_lt_two (Or.inl one_ne_zero), tm, List.sum_cons]
  omega

theorem tm_no3 (i : ℕ) (h0 : tm i = 0) (h1 : tm (i + 1) = 0) : tm (i + 1 + 1) = 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · have := tm_even j; have := tm_odd j; omega
  · have : tm (2 * j + 1 + 1) = _ := tm_even (j + 1)
    have : tm (2 * j + 1 + 1 + 1) = _ := tm_odd (j + 1)
    omega

def c1 (m : ℕ) : ℕ := Nat.count (fun i => tm i = 1) m

def dd (m : ℕ) : ℕ := Nat.count (fun i => tm i < tm (i + 1)) m

theorem rec2 (k : ℕ) : c1 (2 * k) = k ∧ dd (2 * k) + dd k = k + tm k := by
  induction k with
  | zero => simp [c1, dd, tm]
  | succ k ih =>
    have e : tm (2 * k + 1 + 1) = tm (k + 1) := tm_even (k + 1)
    have := tm_le k
    have := tm_le (k + 1)
    simp only [c1, dd, Nat.mul_succ, Nat.count_succ, e, tm_even, tm_odd] at ih ⊢
    split_ifs <;> omega

theorem half (m : ℕ) : 2 * c1 m ≤ m + 1 ∧ m ≤ 2 * c1 m + 1 ∧
    m + m / 2 ≤ 3 * (dd m + dd (m / 2)) ∧ 3 * (dd m + dd (m / 2)) ≤ m + m / 2 + 3 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  all_goals
    have h := rec2 k
    have := tm_le k
  · rw [Nat.mul_div_cancel_left k two_pos]; omega
  · rw [show (2 * k + 1) / 2 = k by omega]
    simp only [c1, dd, Nat.count_succ, tm_even, tm_odd] at h ⊢
    split_ifs <;> omega

theorem dd_bound (m : ℕ) : 3 * dd m ≤ m + 3 * Nat.log 2 m + 3 ∧ m ≤ 3 * dd m + 3 * Nat.log 2 m + 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have := half m
    rcases Nat.lt_or_ge m 2 with hm | hm
    · omega
    · have := ih (m / 2) (by omega)
      rw [Nat.log_of_one_lt_of_le one_lt_two hm]
      omega

theorem lim (O : ℕ → ℕ) (q : ℕ) (hq : 0 < q)
    (h : ∀ m, q * O m ≤ m + 3 * Nat.log 2 m + 3 ∧ m ≤ q * O m + 3 * Nat.log 2 m + 3) :
    Tendsto (fun m : ℕ => (O m : ℝ) / m) atTop (nhds (q : ℝ)⁻¹) := by
  have hz : Tendsto (fun m : ℕ => 3 / Real.log 2 * (Real.log m / m) + 3 / m) atTop (nhds 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (3 / Real.log 2)).add (tendsto_const_div_atTop_nhds_zero_nat 3)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun m hm => ?_) hz
  have h1 : |(q : ℝ) * O m - m| ≤ 3 * Nat.log 2 m + 3 := by
    obtain ⟨h1, h2⟩ := h m
    rify at h1 h2
    rw [abs_le]; constructor <;> linarith
  have h2 : (Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2 := Real.natLog_le_logb m 2
  have e : (O m : ℝ) / m - (q : ℝ)⁻¹ = (q * O m - m) / m / q := by field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_div, Nat.abs_cast, Nat.abs_cast,
    show 3 / Real.log 2 * (Real.log m / m) + 3 / (m : ℝ) = (3 * (Real.log m / Real.log 2) + 3) / m by ring]
  refine (div_le_self (by positivity) (mod_cast hq)).trans ?_
  gcongr
  linarith

def nx (s : ℕ) : ℕ := if tm s + tm (s + 1) = 0 then s + 2 else s + 1

def ot (s : ℕ) : ℕ := if tm s + tm (s + 1) = 0 then 1 else tm s

theorem rep_cons (c d : ℕ) (w : List ℕ) :
    rep00 (c :: d :: w) = (if c + d = 0 then 1 else c) :: rep00 (if c + d = 0 then w else d :: w) := by
  rcases c with _ | c <;> rcases d with _ | d <;> simp [rep00, Nat.succ_add]

theorem getD_rep (j s ℓ : ℕ) (h : 2 * j ≤ ℓ) :
    (rep00 ((List.range' s (ℓ + 2)).map tm)).getD j 0 = ot (nx^[j] s) := by
  induction j generalizing s ℓ with
  | zero =>
    simp only [List.range'_succ, List.map_cons, rep_cons]
    rfl
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, rep_cons, Function.iterate_succ_apply, nx]
    split_ifs
    · exact ih (s + 2) k (by omega)
    · exact ih (s + 1) (k + 1) (by omega)

theorem A_eq (j : ℕ) : A285978 (j + 1) = ot (nx^[j] 0) := by
  rw [A285978, tmWord, List.range_eq_range']
  exact getD_rep j 0 (2 * j + 4) (by omega)

theorem inv (N : ℕ) : c1 (nx^[N] 0) + dd (nx^[N] 0) = N ∧
    Nat.count (fun j => A285978 (j + 1) = 1) N + dd (nx^[N] 0) = nx^[N] 0 := by
  induction N with
  | zero => simp [c1, dd]
  | succ N ih =>
    rw [Nat.count_succ, A_eq, Function.iterate_succ_apply']
    generalize nx^[N] 0 = m at ih ⊢
    have := tm_le m
    have := tm_le (m + 1)
    have := tm_no3 m
    simp only [nx, ot, c1, dd] at ih ⊢
    split_ifs <;> simp only [Nat.count_succ] <;> split_ifs <;> omega

theorem final_aux : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds (5 / 4)) := by
  have hinf : (Set.ofPred fun i => 1 ≤ i ∧ A285978 i = 1).Infinite :=
    Set.infinite_of_forall_exists_gt fun k => by
      by_cases h : A285978 (k + 1) = 1
      · exact ⟨k + 1, ⟨by omega, h⟩, by omega⟩
      · refine ⟨k + 2, ⟨by omega, ?_⟩, by omega⟩
        rw [A_eq] at h ⊢
        rw [Function.iterate_succ_apply']
        generalize nx^[k] 0 = m at h ⊢
        have := tm_le m
        have := tm_le (m + 1)
        simp only [nx, ot] at h ⊢
        split_ifs at h ⊢ <;> omega
  have key : ∀ n, 1 ≤ n → c1 (nx^[a n] 0) + dd (nx^[a n] 0) = a n ∧ n + dd (nx^[a n] 0) = nx^[a n] 0 := by
    intro n hn
    have h := Nat.count_nth_succ_of_infinite hinf (n - 1)
    rw [Nat.count_succ', Nat.sub_add_cancel hn] at h
    have := inv (a n)
    rwa [show Nat.count (fun j => A285978 (j + 1) = 1) (a n) = n by simpa [a] using h] at this
  have hM : Tendsto (fun n => nx^[a n] 0) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun n hn =>
      show n ≤ nx^[a n] 0 by have := (key n hn).2; omega) tendsto_id
  have h3 := lim dd 3 three_pos dd_bound
  have := (((lim c1 2 two_pos fun m => by have := half m; omega).add h3).div (h3.const_sub 1) (by norm_num)).comp hM
  rw [show (5 / 4 : ℝ) = (((2 : ℕ) : ℝ)⁻¹ + ((3 : ℕ) : ℝ)⁻¹) / (1 - ((3 : ℕ) : ℝ)⁻¹) by norm_num]
  refine this.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  obtain ⟨e1, e2⟩ := key n hn
  have hm : (nx^[a n] 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Function.comp, Pi.div_apply]
  rw [← add_div, one_sub_div hm, div_div_div_cancel_right₀ hm]
  congr 1
  · exact_mod_cast e1
  · rw [sub_eq_iff_eq_add]; exact_mod_cast e2.symm

end OMA.P285980

theorem OMA.solution : type_of% @OMA.S_oeis_a285980.main := OMA.P285980.final_aux
