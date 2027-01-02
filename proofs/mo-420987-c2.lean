import OMAStatements.S_mo_420987_c2
import Mathlib

/-!
One round trip on branch i changes the total by -x_i (v - (2d-1))/(v-1). A longest branch has at least total/d, so the
total decays geometrically under the greedy rule, and the durations telescope.
-/

namespace Mower

open OMA.S_mo_420987_c2 Filter Topology Finset

variable {d : ℕ} {v : ℝ} {x : Fin d → ℝ}

lemma weeds_nonneg (hv : 1 < v) (hx : ∀ j, 0 ≤ x j) (c : ℕ → Fin d) : ∀ n j, 0 ≤ weeds v x c n j := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro j
    simp only [weeds, roundTrip, leg]
    split_ifs
    · exact le_rfl
    · have := ih j
      have h2 : 0 ≤ weeds v x c n (c n) / (v - 1) := div_nonneg (ih _) (by linarith)
      linarith

lemma total_step (hv : 1 < v) (y : Fin d → ℝ) (i : Fin d) :
    ∑ j, roundTrip v y i j = ∑ j, y j - y i * ((v - (2 * d - 1)) / (v - 1)) := by
  have h1 : ∑ j ∈ univ.erase i, roundTrip v y i j
      = ∑ j ∈ univ.erase i, y j + ((d : ℝ) - 1) * (2 * leg v (y i)) := by
    have : ∀ j ∈ univ.erase i, roundTrip v y i j = y j + 2 * leg v (y i) := by
      intro j hj; simp [roundTrip, (mem_erase.1 hj).1]
    rw [sum_congr rfl this, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos i)), Nat.cast_one]
  have h0 : roundTrip v y i i = 0 := by simp [roundTrip]
  rw [← add_sum_erase _ _ (mem_univ i), h1, h0, ← add_sum_erase _ y (mem_univ i), leg]
  have : v - 1 ≠ 0 := by linarith
  field_simp; ring

lemma total_succ (hv : 1 < v) (c : ℕ → Fin d) (n : ℕ) :
    ∑ j, weeds v x c (n + 1) j
      = ∑ j, weeds v x c n j - weeds v x c n (c n) * ((v - (2 * d - 1)) / (v - 1)) :=
  total_step hv _ _

lemma no_progress (hv : 1 < v) (hx : ∀ j, 0 ≤ x j) (hd : v ≤ 2 * (d : ℝ) - 1) (c : ℕ → Fin d) (n : ℕ) :
    ∑ j, x j ≤ ∑ j, weeds v x c n j := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [total_succ hv]
    have h1 : (v - (2 * d - 1)) / (v - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have := mul_nonpos_of_nonneg_of_nonpos (weeds_nonneg hv hx c n (c n)) h1
    linarith

lemma greedy_exists [Nonempty (Fin d)] : ∃ c : ℕ → Fin d, Greedy v x c := by
  have h : ∀ y : Fin d → ℝ, ∃ i, ∀ j, y j ≤ y i := fun y => Finite.exists_max y
  choose m hm using h
  let y : ℕ → Fin d → ℝ := fun n => Nat.rec x (fun _ z => roundTrip v z (m z)) n
  have e : ∀ n, weeds v x (fun n => m (y n)) n = y n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [weeds, ih]; rfl
  exact ⟨fun n => m (y n), fun n j => by rw [e]; exact hm _ j⟩

lemma greedy_clears (hv : 1 < v) (hx : ∀ j, 0 ≤ x j) (hd : 2 * (d : ℝ) - 1 < v) (hpos : 0 < d)
    (c : ℕ → Fin d) (hc : Greedy v x c) :
    Tendsto (fun n => ∑ j, weeds v x c n j) atTop (𝓝 0) ∧
      HasSum (duration v x c) (2 * (∑ j, x j) / (v - (2 * d - 1))) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hpos
  have hv1 : 0 < v - 1 := by linarith
  have hk : 0 < v - (2 * (d:ℝ) - 1) := by linarith
  set k := (v - (2 * (d:ℝ) - 1)) / (v - 1) with hkdef
  have hk0 : 0 < k := div_pos hk hv1
  have hk1 : k ≤ 1 := by rw [hkdef, div_le_one hv1]; linarith
  have hS0 : ∀ n, 0 ≤ ∑ j, weeds v x c n j := fun n => sum_nonneg fun j _ => weeds_nonneg hv hx c n j
  have hmax : ∀ n, (∑ j, weeds v x c n j) / d ≤ weeds v x c n (c n) := by
    intro n
    rw [div_le_iff₀ (by linarith)]
    calc ∑ j, weeds v x c n j ≤ ∑ _j : Fin d, weeds v x c n (c n) := sum_le_sum fun j _ => hc n j
      _ = weeds v x c n (c n) * d := by simp [mul_comm]
  have hgeo : ∀ n, ∑ j, weeds v x c n j ≤ (1 - k / d) ^ n * ∑ j, x j := by
    intro n
    have hr : 0 ≤ 1 - k / d := by
      have : k / d ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    induction n with
    | zero => simp [weeds]
    | succ n ih =>
      rw [total_succ hv]
      have h1 := mul_le_mul_of_nonneg_right (hmax n) hk0.le
      calc _ ≤ (1 - k / d) * ∑ j, weeds v x c n j := by
            have : (∑ j, weeds v x c n j) / d * k = k / d * ∑ j, weeds v x c n j := by ring
            rw [this] at h1; linarith
        _ ≤ (1 - k / d) * ((1 - k / d) ^ n * ∑ j, x j) := mul_le_mul_of_nonneg_left ih hr
        _ = _ := by ring
  have hlim : Tendsto (fun n => ∑ j, weeds v x c n j) atTop (𝓝 0) := by
    have hkd : 0 < k / d := div_pos hk0 (by linarith)
    have hkd1 : k / d ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - k / d) (by linarith) (by linarith)).mul_const
      (∑ j, x j)
    rw [zero_mul] at this
    exact squeeze_zero hS0 hgeo this
  refine ⟨hlim, ?_⟩
  have hdur : ∀ n, duration v x c n = 2 / (v - (2 * d - 1)) *
      (∑ j, weeds v x c n j - ∑ j, weeds v x c (n + 1) j) := by
    intro n
    rw [total_succ hv, duration, leg]
    have h1 := hv1.ne'; have h2 := hk.ne'
    field_simp; ring
  have hnn : ∀ n, 0 ≤ duration v x c n := fun n =>
    mul_nonneg two_pos.le (div_nonneg (weeds_nonneg hv hx c n _) hv1.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hs : ∀ n, ∑ i ∈ range n, duration v x c i = 2 / (v - (2 * d - 1)) *
      (∑ j, x j - ∑ j, weeds v x c n j) := by
    intro n
    simp_rw [hdur]
    rw [← mul_sum, sum_range_sub' (fun n => ∑ j, weeds v x c n j)]; rfl
  simp_rw [hs]
  have := (hlim.const_sub (∑ j, x j)).const_mul (2 / (v - (2 * (d:ℝ) - 1)))
  rw [sub_zero] at this
  convert this using 2; ring

end Mower

open Mower OMA.S_mo_420987_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_420987_c2.main := by
  intro d v x hv hx hS
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hS
    · exact h
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨?_, ⟨?_, ?_⟩, no_progress hv hx, fun h => ⟨greedy_exists, greedy_clears hv hx h hd⟩⟩
  · intro a t
    have : v - 1 ≠ 0 := by linarith
    rw [leg, eq_div_iff this]
    constructor <;> intro h <;> linarith
  · rintro ⟨c, hc⟩
    by_contra hcon
    have := ge_of_tendsto' hc (no_progress hv hx (not_lt.1 hcon) c)
    linarith
  · intro h
    obtain ⟨c, hc⟩ := greedy_exists (v := v) (x := x)
    exact ⟨c, (greedy_clears hv hx h hd c hc).1⟩
