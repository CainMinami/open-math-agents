import OMAStatements.S_oeis_a285976
import Mathlib

namespace OMA.P285976

open OMA.S_oeis_a285976 Filter

theorem tm_le (i : ℕ) : tm i = 0 ∨ tm i = 1 := by
  unfold tm; omega

theorem tm_rec (n : ℕ) : tm n = (n % 2 + tm (n / 2)) % 2 := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [tm]
  · simp [tm, Nat.digits_of_two_le_of_pos le_rfl h]

theorem tm_two (j : ℕ) : tm (2 * j) = tm j ∧ tm (2 * j + 1) = 1 - tm j := by
  have h1 := tm_rec (2 * j)
  have h2 := tm_rec (2 * j + 1)
  rw [show 2 * j / 2 = j by omega] at h1
  rw [show (2 * j + 1) / 2 = j by omega] at h2
  have := tm_le j
  omega

/-! ## Counting: 01 factors and zeros -/

def dd (m : ℕ) : ℕ := Nat.count (fun j => tm j = 0 ∧ tm (j + 1) = 1) m

def Z (m : ℕ) : ℕ := Nat.count (fun j => tm j = 0) m

theorem even_rec (k : ℕ) : dd (2 * k) + dd k = k + tm k ∧ Z (2 * k) = k := by
  induction k with
  | zero => simp [dd, Z, tm]
  | succ k ih =>
    have h1 := tm_two k
    have h2 := tm_two (k + 1)
    have := tm_le k
    have := tm_le (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h2 ⊢
    unfold dd Z at *
    simp only [Nat.count_succ]
    split_ifs <;> omega

theorem cnt (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    Nat.count p (2 * (m / 2)) ≤ Nat.count p m ∧ Nat.count p m ≤ Nat.count p (2 * (m / 2)) + 1 := by
  have h := Nat.count_add p (2 * (m / 2)) (m % 2)
  rw [Nat.div_add_mod] at h
  have := Nat.count_le (fun i => p (2 * (m / 2) + i)) (n := m % 2)
  omega

theorem dd_bound (m : ℕ) : 3 * dd m ≤ m + 6 * Nat.log 2 m + 3 ∧ m ≤ 3 * dd m + 6 * Nat.log 2 m + 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m 2 with hm | hm
    · have : dd m ≤ m := Nat.count_le _
      omega
    · have := ih (m / 2) (by omega)
      have := (even_rec (m / 2)).1
      have := tm_le (m / 2)
      have : dd (2 * (m / 2)) ≤ dd m ∧ dd m ≤ dd (2 * (m / 2)) + 1 := cnt _ m
      rw [Nat.log_of_one_lt_of_le one_lt_two hm]
      omega

/-! ## The transform reads the Thue-Morse word along `nx` -/

def nx (s : ℕ) : ℕ := if tm s = 0 ∧ tm (s + 1) = 0 then s + 1 + 1 else s + 1

theorem getD_tok (j s ℓ : ℕ) (h : 2 * j + 2 ≤ ℓ) :
    (rep00 ((List.range' s ℓ).map tm)).getD j 0 = tm (nx^[j] s) := by
  induction j generalizing s ℓ <;> obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ ℓ by omega) <;>
    have e : rep00 ((List.range' s (ℓ + 2)).map tm) = tm s :: rep00 ((List.range' (nx s) (s + ℓ + 2 - nx s)).map tm) := by
      rcases tm_le s with h0 | h0 <;> rcases tm_le (s + 1) with h1 | h1 <;>
        simp [nx, rep00, h0, h1, List.range'_succ, show s + ℓ + 1 - s = ℓ + 1 by omega]
  all_goals rw [e]
  · rfl
  · rename_i ih
    exact ih _ _ (by unfold nx; split_ifs <;> omega)

theorem inv (N : ℕ) : Nat.count (fun i => 1 ≤ i ∧ A285975 i = 0) (N + 1) = dd (nx^[N] 0) ∧
    N + Z (nx^[N] 0) = nx^[N] 0 + dd (nx^[N] 0) ∧ N ≤ nx^[N] 0 ∧ nx^[N] 0 ≤ 2 * N := by
  induction N with
  | zero => simp [Nat.count_succ, dd, Z]
  | succ N ih =>
    have e : A285975 (N + 1) = tm (nx^[N] 0) := by
      rw [A285975, tmWord, List.range_eq_range']
      exact getD_tok N 0 _ (by omega)
    rw [Nat.count_succ, e, Function.iterate_succ_apply']
    generalize nx^[N] 0 = m at ih ⊢
    have := tm_le m
    have := tm_le (m + 1)
    have : tm m = 0 → tm (m + 1) = 0 → tm (m + 1 + 1) = 1 := by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · have := tm_two k
        have := tm_le k
        omega
      · have := tm_two (k + 1)
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at this
        omega
    unfold nx dd Z at *
    split_ifs with h <;> simp only [Nat.count_succ] at * <;> split_ifs at * <;> omega

/-! ## Limits -/

theorem final_aux : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds (5 / 2)) := by
  have hb : ∀ n, |(5 * Nat.count (fun i => 1 ≤ i ∧ A285975 i = 0) n - 2 * n : ℤ)| ≤ 12 * (Nat.log 2 n + 1) := by
    rintro (_ | N)
    · simp
    have := inv N
    have := dd_bound (nx^[N] 0)
    have := (even_rec (nx^[N] 0 / 2)).2
    have : Z (2 * (nx^[N] 0 / 2)) ≤ Z (nx^[N] 0) ∧ Z (nx^[N] 0) ≤ Z (2 * (nx^[N] 0 / 2)) + 1 := cnt _ _
    have : Nat.log 2 (nx^[N] 0) ≤ Nat.log 2 (N + 1) + 1 :=
      (Nat.log_mono_right (by omega : _ ≤ (N + 1) * 2)).trans_eq (Nat.log_mul_base one_lt_two N.succ_ne_zero)
    rw [abs_le]
    omega
  have hl : Tendsto (fun n : ℕ => ((Nat.log 2 n : ℝ) + 1) / n) atTop (nhds 0) := by
    have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).div_const
      (Real.log 2)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [zero_div, zero_add] at h
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
    dsimp
    rw [div_right_comm, ← add_div]
    gcongr
    exact Real.natLog_le_logb n 2
  have hc : Tendsto (fun n => (Nat.count (fun i => 1 ≤ i ∧ A285975 i = 0) n : ℝ) / n) atTop (nhds (2 / 5)) := by
    have h : Tendsto (fun n => (5 * Nat.count (fun i => 1 ≤ i ∧ A285975 i = 0) n - 2 * n : ℝ) / n) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using hl.const_mul 12)
      rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, mul_div_assoc']
      gcongr
      exact_mod_cast hb n
    have := (h.div_const 5).const_add (2 / 5)
    norm_num only at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
    ring
  have hinf : (Set.ofPred fun i => 1 ≤ i ∧ A285975 i = 0).Infinite := fun hf => by
    have := le_of_tendsto_of_tendsto' hc (tendsto_const_div_atTop_nhds_zero_nat (hf.toFinset.card : ℝ))
      fun n => by gcongr; exact Nat.count_le_card hf n
    norm_num at this
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := ((hc.comp ((tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono hinf).tendsto_atTop)).inv₀
    (by norm_num)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [show (2 / 5 : ℝ)⁻¹ - 0 = 5 / 2 by norm_num] at h
  refine h.congr fun k => ?_
  simp [a, Nat.count_nth_succ_of_infinite hinf]
  ring

end OMA.P285976

theorem OMA.solution : type_of% @OMA.S_oeis_a285976.main := OMA.P285976.final_aux
