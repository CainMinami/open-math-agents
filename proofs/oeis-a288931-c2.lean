import OMAStatements.S_oeis_a288931_c2
open OMA.S_oeis_a288931_c2 Filter Topology

private def Good (u : List ℕ) : Prop :=
  ∀ i : ℕ, i ≤ u.length →
    (2 * ((u.take i).sum : ℝ) - i)^2 ≤ 9 * (i : ℝ) ∧
    (u.take i).sum ≤ i + 1 ∧ ((u.take i).sum = i + 1 → i = 1)

private lemma extend {u v : List ℕ} (hu : Good u) (hv : Good v)
    (hl : 3 ≤ u.length) (hle : v.length ≤ u.length)
    (hs : 2 * u.sum = u.length + 3) : Good (u ++ (0 :: v)) := by
  intro i hi
  by_cases h : i ≤ u.length
  · rw [List.take_append_of_le_length h]
    exact hu i h
  simp only [List.length_append, List.length_cons] at hi
  obtain ⟨j, hj⟩ : ∃ j, i - u.length = j + 1 := ⟨i - u.length - 1, by omega⟩
  have he : i = u.length + j + 1 := by omega
  rw [List.take_append, List.take_of_length_le (by omega : u.length ≤ i), hj]
  simp only [List.take_succ_cons, List.sum_append, List.sum_cons, zero_add]
  obtain ⟨hq, hb, _⟩ := hv j (by omega)
  refine ⟨?_, by omega⟩
  have hr : 2 * (u.sum : ℝ) = u.length + 3 := by exact_mod_cast hs
  have hjr : (j : ℝ) ≤ u.length := by exact_mod_cast (show j ≤ u.length by omega)
  rw [he]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show 2 * ((u.sum : ℝ) + (v.take j).sum) - (u.length + (j : ℝ) + 1) =
      (2 * ((v.take j).sum : ℝ) - j) + 2 by linarith]
  nlinarith [sq_nonneg (2 * ((v.take j).sum : ℝ) - j - 2)]

private lemma blocks_ok (k : ℕ) :
    let (u,v) := blocks (k+1)
    Good u ∧ Good v ∧ k + 3 ≤ u.length ∧ v.length ≤ u.length ∧
      2 * u.sum = u.length + 3 ∧ 2 * v.sum = v.length + 1 := by
  induction k with
  | zero =>
    change Good [2,0,1] ∧ Good [2,0,0] ∧ _
    refine ⟨?_, ?_, by decide⟩ <;> intro i hi <;> simp at hi <;>
      interval_cases i <;> norm_num
  | succ k ih =>
    rcases e : blocks (k+1) with ⟨u,v⟩
    rw [e] at ih
    rw [blocks, e]
    obtain ⟨hu,hv,hl,hle,hs,ht⟩ := ih
    have hz : Good [0] := by
      intro i hi
      simp at hi
      interval_cases i <;> norm_num
    refine ⟨extend hu hv (by omega) hle hs, extend hu hz (by omega) (by simp; omega) hs, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    omega

private lemma estimate (n : ℕ) (hn : 1 ≤ n) :
    (2 * (a n : ℝ) - 3 * n)^2 ≤ 18 * (n : ℝ) ∧
    n ≤ a n ∧ a n ≤ 2 * n ∧ (a n = 2 * n ↔ n = 2) := by
  have hg : Good (blocks n).1 ∧ n - 1 ≤ (blocks n).1.length := by
    cases n with
    | zero => omega
    | succ k =>
      have h := blocks_ok k
      rcases e : blocks (k+1) with ⟨u,v⟩
      rw [e] at h
      obtain ⟨hu,_,hl,_⟩ := h
      exact ⟨hu, by simp; omega⟩
  obtain ⟨hq,hb,he⟩ := hg.1 (n-1) hg.2
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · unfold a
    rw [Nat.cast_sub hn, Nat.cast_one] at hq
    simp only [Nat.cast_add]
    nlinarith [sq_nonneg (2 * (((blocks n).1.take (n-1)).sum : ℝ) - n + 2)]
  · unfold a; omega
  · unfold a; omega
  · unfold a; omega
  · rintro rfl
    decide

theorem OMA.solution : type_of% @OMA.S_oeis_a288931_c2.main := by
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (18 / ε^2)
    refine ⟨N+1, fun n hn => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h : 18 < (n : ℝ) * ε^2 :=
      (div_lt_iff₀ (by positivity : 0 < ε^2)).mp
        (hN.trans (by exact_mod_cast (show N < n by omega)))
    have hq := (estimate n (by omega)).1
    have hh : |2 * (a n : ℝ) - 3 * n| < (n : ℝ) * ε := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [sq_abs, mul_pow]
      nlinarith [mul_lt_mul_of_pos_left h hn']
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hh
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
      nlinarith
  · intro n hn
    obtain ⟨_,ha,hb,he⟩ := estimate n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp : (0 : ℝ) < (a n : ℝ) / n := div_pos (by exact_mod_cast (show 0 < a n by omega)) hn'
    have hu : (a n : ℝ) / n ≤ 2 := (div_le_iff₀ hn').mpr (by exact_mod_cast hb)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [← he, show 3 / 2 - (a n : ℝ) / n = -1 / 2 ↔ (a n : ℝ) / n = 2 by
      constructor <;> intro <;> linarith, div_eq_iff hn'.ne']
    norm_cast
