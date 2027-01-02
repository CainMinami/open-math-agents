import OMAStatements.S_oeis_a289027_c2
open Filter Topology
namespace OMA.S_oeis_a289027_c2

private theorem block (n : ℕ) (hn : 0 < n) :
    ∃ m < n, a m ≤ 2*n ∧ (m+1 < n → 2*n < a (m+1)) ∧
      a n = 4*n - m - (if a m + 1 = 2*n then 0 else 1) := by
  obtain _ | n := n
  · omega
  let f := fun k => if _h : k < n+1 then a k else 0
  let s := (Finset.range (n+1)).filter (fun k => f k ≤ 2*(n+1))
  let m := s.sup id
  have mem (k : ℕ) : k ∈ s ↔ k < n+1 ∧ a k ≤ 2*(n+1) := by
    simp only [s, Finset.mem_filter, Finset.mem_range]
    by_cases h : k < n+1
    · rw [show f k = a k from dif_pos h]
    · simp only [h, false_and]
  have le (k : ℕ) (hk : k ∈ s) : k ≤ m := Finset.le_sup (f := id) hk
  have hm : m ∈ s := by
    by_contra bad
    have nz : m ≠ 0 := by
      intro e
      exact bad (e.symm ▸ (mem 0).mpr ⟨hn, by simp [a]⟩)
    have : m ≤ m-1 := by
      apply Finset.sup_le
      intro k hk
      change k ≤ m-1
      have := le k hk
      have : k ≠ m := fun e => bad (e ▸ hk)
      omega
    omega
  obtain ⟨lt, val⟩ := (mem m).mp hm
  refine ⟨m, lt, val, ?_, ?_⟩
  · intro h
    by_contra! bad
    have := le (m+1) ((mem _).mpr ⟨h, bad⟩)
    omega
  · rw [a]
    change 4*(n+1) - m - (if f m + 1 = 2*(n+1) then 0 else 1) = _
    simp only [f, dif_pos lt]

private theorem bounds (n : ℕ) :
    3*n ≤ a n ∧ a n ≤ 4*n ∧ (2 ≤ n → 3*n < a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      simp [a]
    obtain ⟨m, hm, v, _, e⟩ := block n (by omega)
    obtain ⟨l, _, s⟩ := ih m hm
    have first : m = 1 → a m = 3 := by
      intro h
      subst m
      obtain ⟨j, hj, _, _, ej⟩ := block 1 (by decide)
      have : j = 0 := by omega
      subst j
      rw [show a 0 = 0 by rw [a]] at ej
      exact ej
    split at e <;> refine ⟨?_, ?_, ?_⟩ <;> omega

private noncomputable def r : ℝ := 2 + Real.sqrt 2

private theorem errorBound (n : ℕ) :
    r*n - 4 ≤ a n ∧ (a n : ℝ) ≤ r*n + 4 := by
  have hr : 3 < r := by
    unfold r
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      norm_num [a]
    obtain ⟨m, hm, v, next, e⟩ := block n (by omega)
    have eq : r * ((4-r)*n) = 2*(n:ℝ) := by
      unfold r
      linear_combination -(n:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have lo : 4*(n:ℝ) ≤ a n + (m:ℝ) + 1 := by
      exact_mod_cast (show 4*n ≤ a n + m + 1 by split at e <;> omega)
    have hi : (a n : ℝ) + m ≤ 4*(n:ℝ) := by
      exact_mod_cast (show a n + m ≤ 4*n by split at e <;> omega)
    have mv : (a m : ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast v
    have upper : 2*(n:ℝ) ≤ r*((m:ℝ)+1) + 4 := by
      by_cases h : m+1 < n
      · have u := (ih (m+1) h).2
        push_cast at u
        have t : 2*(n:ℝ) < a (m+1) := by exact_mod_cast next h
        linarith
      · have t : (n:ℝ) = m+1 := by exact_mod_cast (show n = m+1 by omega)
        rw [← t]
        nlinarith
    have low := (ih m hm).1
    constructor
    · have h : (m:ℝ) ≤ (4-r)*n + 3 := by
        apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
        linarith
      linarith
    · have h : (4-r)*n ≤ (m:ℝ) + 4 := by
        apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
        linarith
      linarith
end OMA.S_oeis_a289027_c2

open OMA.S_oeis_a289027_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a289027_c2.main := by
  have lim : Tendsto (fun n : ℕ => (4:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have c : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using c.sub lim : Tendsto (fun n : ℕ => r - 4 / (n:ℝ)) atTop (𝓝 r))
      (by simpa using c.add lim : Tendsto (fun n : ℕ => r + 4 / (n:ℝ)) atTop (𝓝 r)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0:ℝ) < n := by exact_mod_cast hn
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
      linarith [(errorBound n).1]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0:ℝ) < n := by exact_mod_cast hn
      rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp]
      linarith [(errorBound n).2]
  · intro n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have l : (3:ℝ) ≤ a n / (n:ℝ) := (le_div_iff₀ hp).mpr (by exact_mod_cast (bounds n).1)
    have u : (a n:ℝ) / n ≤ 4 := (div_le_iff₀ hp).mpr (by exact_mod_cast (bounds n).2.1)
    have : 1 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    constructor <;> linarith
  · intro n hn
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have l : (3:ℝ) < a n / (n:ℝ) := (lt_div_iff₀ hp).mpr (by exact_mod_cast (bounds n).2.2 hn)
    linarith
