import OMAStatements.S_mo_368162
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

-- Problem: A sequence reminiscent of Fibonacci's recursion.
-- Source: https://mathoverflow.net/questions/368162
-- Paseman's answer gives the displacement recurrence and conjectures the growth error.
-- Credit: @mmexicann

open OMA.S_mo_368162 Finset

private theorem a_zero : a 0 = 0 := rfl
private theorem a_one : a 1 = 1 := rfl

-- A changed cell beyond the prefix has an index in the image of a.
-- Only bounds on the displaced value are needed.
private structure Stage (k : ℕ) : Prop where
  settled : ∀ i, i ≤ k + 1 → row k i = a i
  lower : k + 1 ≤ a (k + 1)
  tail : ∀ i, k + 1 < i → 2 ≤ row k i ∧ row k i ≤ i ∧
    (row k i = i ∨ (i ≤ a (k + 1) ∧ ∃ j, a j = i))

private theorem extend {k : ℕ} (s : Stage k) :
    Stage (k + 1) ∧ a (k + 2) = a (k + 1) + row k (k + 2) := by
  let q := a (k + 1) + row k (k + 2)
  obtain ⟨hl,hu,_⟩ := s.tail (k+2) (by omega)
  have h := s.lower
  have hq : row k q = q := (s.tail q (by unfold q; omega)).2.2.resolve_right
    (fun e => by unfold q at e; omega)
  have eq (i : ℕ) : row (k + 1) i =
      if i = k+2 then q else if i = q then row k (k+2) else row k i := by
    rw [row]
    simp only [s.settled (k+1) le_rfl]
    unfold q at *
    rw [hq]
  have ha : a (k+2) = q := by
    unfold a
    rw [show k+2-1 = k+1 by omega, eq, if_pos rfl]
  refine ⟨⟨?_, ?_, ?_⟩, ha⟩
  · intro i hi
    rw [eq]
    by_cases e : i = k+2
    · simp [e,ha]
    · rw [if_neg e, if_neg (by unfold q; omega), s.settled i (by omega)]
  · rw [ha]
    unfold q
    omega
  · intro i hi
    rw [eq, if_neg (by omega), ha]
    split
    · subst i
      exact ⟨hl, by unfold q; omega, .inr ⟨le_rfl, k+2, ha⟩⟩
    · obtain ⟨l,u,e⟩ := s.tail i (by omega)
      exact ⟨l,u,e.imp_right fun t => ⟨by unfold q; omega,t.2⟩⟩

private theorem phase (k : ℕ) : Stage k := by
  induction k with
  | zero =>
    refine ⟨?_, le_rfl, fun i hi => ⟨hi,le_rfl,.inl rfl⟩⟩
    intro i hi
    simp [a, show i - 1 = 0 by omega]
  | succ k ih => exact (extend ih).1

private theorem step_a (k : ℕ) : a (k + 2) = a (k + 1) + row k (k + 2) :=
  (extend (phase k)).2

private theorem gap_a {n : ℕ} (hn : 2 ≤ n) : a (n - 1) + 2 ≤ a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [step_a]
  exact Nat.add_le_add_left ((phase k).tail (k+2) (by omega)).1 _

private theorem strict_a : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => decide
  | succ n =>
    have h := gap_a (n := n + 2) (by omega)
    have he : n + 2 - 1 = n + 1 := by omega
    rw [he] at h
    exact lt_of_lt_of_le (by omega) h

private theorem omits_two {n : ℕ} (hn : 0 < n) : a n ≠ 2 := by
  by_cases he : n = 1
  · simp [he, a_one]
  · have h2 : a 2 = 3 := by decide
    have h := strict_a.monotone (show 2 ≤ n by omega)
    omega

private theorem default_increment {n : ℕ} (hn : 2 ≤ n) (h : ∀ j, a j ≠ n) :
    a n = a (n - 1) + n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e := ((phase k).tail (k+2) (by omega)).2.2.resolve_right
    (fun t => t.2.elim fun j hj => h j hj)
  rw [step_a, e]
  rfl

private theorem upper_increment (n : ℕ) : a n ≤ a (n - 1) + n := by
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [step_a]
    exact Nat.add_le_add_left ((phase k).tail (k+2) (by omega)).2.1 _
  · interval_cases n <;> decide

private theorem consecutive_missing (n : ℕ) :
    (∀ j, a j ≠ n + 1) ∨ (∀ j, a j ≠ n + 2) := by
  by_cases hit : ∃ j, a j = n + 1
  · obtain ⟨i, hi⟩ := hit
    right
    intro j hj
    have hij : i < j := by
      apply strict_a.lt_iff_lt.mp
      omega
    have hj₂ : 2 ≤ j := by
      by_contra hc
      interval_cases j
      · simp [a_zero] at hj
      · simp [a_one] at hj
    have hgap := gap_a hj₂
    have hmono := strict_a.monotone (show i ≤ j - 1 by omega)
    omega
  · exact Or.inl (fun j hj => hit ⟨j, hj⟩)

private theorem pair_step {n : ℕ} (hn : 1 ≤ n) : a n + (n + 1) ≤ a (n + 2) := by
  obtain h | h := consecutive_missing n
  · have he := default_increment (n := n + 1) (by omega) h
    have hle := strict_a.monotone (show n + 1 ≤ n + 2 by omega)
    rw [Nat.add_sub_cancel] at he
    omega
  · have he := default_increment (n := n + 2) (by omega) h
    have hle := strict_a.monotone (show n ≤ n + 2 - 1 by omega)
    omega

private theorem odd_lower (m : ℕ) : m ^ 2 ≤ a (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := pair_step (n := 2 * m + 1) (by omega)
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]
    nlinarith

private theorem square_bound (n : ℕ) : n ^ 2 ≤ 16 * a n := by
  by_cases hn : n ≤ 2
  · interval_cases n <;> decide
  let m := (n - 1) / 2
  have hn' : 2 * m + 1 ≤ n := by dsimp [m]; omega
  have hnm : n ≤ 4 * m := by dsimp [m]; omega
  have hlow : m ^ 2 ≤ a n := (odd_lower m).trans (strict_a.monotone hn')
  calc
    n ^ 2 ≤ (4 * m) ^ 2 := Nat.pow_le_pow_left hnm 2
    _ = 16 * m ^ 2 := by ring
    _ ≤ 16 * a n := Nat.mul_le_mul_left 16 hlow

-- A default increment contributes its index. Only earlier sequence values can lose mass.
private def loss (n : ℕ) : ℕ := n - (a n - a (n - 1))

private theorem loss_le (n : ℕ) : loss n ≤ n := Nat.sub_le _ _

private theorem loss_hit {n : ℕ} (h : 0 < loss n) : ∃ j, a j = n := by
  have hn : 2 ≤ n := by
    by_contra hc
    interval_cases n <;> exact (by decide : ¬ (0 < loss _)) h
  by_contra hc
  have he := default_increment hn (fun j hj => hc ⟨j, hj⟩)
  unfold loss at h
  omega

private theorem loss_step (n : ℕ) : a (n + 1) + loss (n + 1) = a n + (n + 1) := by
  have hm := strict_a.monotone (show n ≤ n + 1 by omega)
  have hle := upper_increment (n + 1)
  simp only [loss, Nat.add_sub_cancel] at hle ⊢
  omega

private def lossSum (n : ℕ) : ℕ := ∑ i ∈ range n, loss (i + 1)

private theorem total_formula (n : ℕ) :
    (a n : ℝ) + (lossSum n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp [a_zero, lossSum]
  | succ n ih =>
    have hstep : (a (n + 1) : ℝ) + (loss (n + 1) : ℝ) = a n + ((n : ℝ) + 1) := by
      exact_mod_cast loss_step n
    simp only [lossSum, sum_range_succ, Nat.cast_add, Nat.cast_one]
    change (a (n + 1) : ℝ) + ((lossSum n : ℝ) + (loss (n + 1) : ℝ)) =
      ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) / 2
    nlinarith only [ih, hstep]

private theorem lossSum_bound (n : ℕ) : lossSum n ≤ ((16 * n).sqrt + 1) * n := by
  let hits := (range n).filter (fun k => 0 < loss (k + 1))
  have hsub : hits ⊆ (range ((16 * n).sqrt + 1)).image (fun j => a j - 1) := by
    intro i hi
    have hh := mem_filter.mp hi
    have hi' : i < n := mem_range.mp hh.1
    obtain ⟨j, hj⟩ := loss_hit hh.2
    have hjbound : j ≤ (16 * n).sqrt := by
      apply Nat.le_sqrt'.mpr
      apply (square_bound j).trans
      rw [hj]
      exact Nat.mul_le_mul_left 16 (by omega)
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),by omega⟩
  have hcard : hits.card ≤ (16 * n).sqrt + 1 :=
    (card_le_card hsub).trans (card_image_le.trans_eq (card_range _))
  have he : lossSum n = ∑ i ∈ hits, loss (i + 1) := by
    dsimp [lossSum, hits]
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> omega
  rw [he]
  calc
    _ ≤ ∑ _i ∈ hits, n := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      exact (loss_le (i + 1)).trans (by omega)
    _ = hits.card * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

open Filter
open scoped Topology

private theorem loss_normalized (n : ℕ) (hn : 0 < n) :
    (lossSum n : ℝ) / (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (-(1 / 2) : ℝ) + 1 / (n : ℝ) := by
  let q := (16 * n).sqrt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hSq : ((q : ℝ) ^ 2) ≤ 16 * (n : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (16 * n)
  have hq := Real.le_sqrt_of_sq_le hSq
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num, Real.sqrt_eq_rpow] at hq
  have hl : (lossSum n : ℝ) ≤ ((q : ℝ) + 1) * (n : ℝ) := by
    exact_mod_cast lossSum_bound n
  have hRp : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hn', Real.rpow_one]
  rw [← hRp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hq hn'.le]

private theorem growth :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hroot : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (-(1 / 2) : ℝ) + 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hroot.const_mul 4).add hinv
  have hloss : Tendsto (fun n : ℕ => (lossSum n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · exact Eventually.of_forall fun n => by positivity
    · exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn => loss_normalized n hn
  have h := ((hinv.const_mul (1/2:ℝ)).const_add (1/2:ℝ)).sub hloss
  rw [mul_zero,add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (a n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 - (lossSum n : ℝ) := by
    linarith only [total_formula n]
  rw [he]
  field_simp [hn'.ne']

theorem OMA.solution : type_of% @OMA.S_mo_368162.main := by
  exact ⟨fun n hn k hk => (phase k).settled n (by omega), strict_a,
    fun _ hn => omits_two hn, growth⟩

