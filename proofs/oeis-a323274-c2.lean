import OMAStatements.S_oeis_a323274_c2

open OMA.S_oeis_a323274_c2
namespace RatioProof

noncomputable def T (n : ℕ) : ℝ :=
  n.factorial * (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ))

lemma step (n : ℕ) : T n = (1 + T (n+1)) / (n+1 : ℝ) := by
  unfold T
  rw [Finset.sum_range_succ _ (n+1), Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma rough (n : ℕ) : |T n| ≤ ((n : ℝ)+2)/(n+1 : ℝ)^2 := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := n+1) (by omega)
  simp only [one_pow, abs_one, one_mul, Nat.factorial_succ] at h
  push_cast at h
  unfold T
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n.factorial)).trans ?_
  field_simp
  linarith

lemma pos (n : ℕ) : 0 < T n := by
  have h := (abs_le.mp (rough (n+1))).1
  push_cast at h
  rw [step]
  apply div_pos _ (by positivity)
  have : ((n:ℝ)+1+2)/(n+1+1)^2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

lemma coarse (n : ℕ) (hn : 0 < n) :
    1 / ((n:ℝ)+1) ≤ T n ∧ T n ≤ 1 / (n:ℝ) := by
  constructor
  · rw [step]
    exact div_le_div_of_nonneg_right (by linarith [pos (n+1)]) (by positivity)
  · refine (le_abs_self _).trans ((rough n).trans ?_)
    field_simp
    nlinarith


lemma sharp (n : ℕ) (hn : 8 ≤ n) :
    (n:ℝ) + 2/(2*n+3 : ℝ) < 1 / T n ∧ 1 / T n < (n:ℝ) + 1/(n+1 : ℝ) := by
  have h := coarse (n+3) (by omega)
  push_cast at h
  have h₁ := pos n
  rw [lt_div_iff₀ h₁, div_lt_iff₀ h₁, step n, step (n+1), step (n+2)]
  push_cast
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  push_cast at *
  constructor
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_right (add_le_add_right
          (div_le_div_of_nonneg_right (add_le_add_right h.2 1) (by positivity)) 1)
          (by positivity)) 1) (by positivity)) (by positivity))
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_right (add_le_add_right
          (div_le_div_of_nonneg_right (add_le_add_right h.1 1) (by positivity)) 1)
          (by positivity)) 1) (by positivity)) (by positivity))
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity

lemma fac (n : ℕ) (hn : 8 ≤ n) : 8*n^2 ≤ (n-1).factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have e : n.factorial = n * (n-1).factorial := by
      simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Nat.factorial_succ (n-1)
    rw [Nat.add_sub_cancel, e]
    have := Nat.mul_le_mul_left n ih
    have := Nat.mul_le_mul_right (n^2) hn
    nlinarith

noncomputable def Q (n : ℕ) : ℝ := n.factorial / T n

lemma rounding (n : ℕ) : Q n ≤ (a n : ℝ) ∧ (a n : ℝ) < Q n + 1 := by
  have e : Q n = 1 / (Real.exp 1 - ∑ k ∈ Finset.range (n+1), 1 / (k.factorial : ℝ)) := by
    unfold Q T
    rw [← div_div, div_self (by positivity)]
  rw [e]
  exact ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

lemma recurrence (k : ℕ) : Q (k+1) = (1 + 1/T (k+1)) * Q k := by
  unfold Q
  rw [step k, Nat.factorial_succ]
  push_cast
  have := pos (k+1)
  field_simp
  ring

lemma large (n : ℕ) (hn : 8 ≤ n) :
    (n:ℝ)+1+5/(5*n+9 : ℝ) < r n ∧ r n < (n:ℝ)+1+5/(5*n+4 : ℝ) := by
  have hq : 8*(n:ℝ)^2*(n-1) ≤ Q (n-1) := by
    have f : 8*(n:ℝ)^2 ≤ ((n-1).factorial : ℝ) := by exact_mod_cast fac n hn
    have c := (coarse (n-1) (by omega)).2
    rw [Nat.cast_sub (by omega), Nat.cast_one] at c
    have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
    unfold Q
    rw [le_div_iff₀ (pos _)]
    apply le_trans (mul_le_mul_of_nonneg_left c (by have : (0:ℝ) < n-1 := by linarith
                                                    positivity))
    have : (0:ℝ) < n-1 := by linarith
    field_simp
    exact f
  have eq := recurrence (n-1)
  rw [Nat.sub_add_cancel (by omega)] at eq
  obtain ⟨lo, hi⟩ := sharp n hn
  obtain ⟨p, q⟩ := rounding (n-1)
  obtain ⟨u, v⟩ := rounding n
  rw [eq] at u v
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0:ℝ) < n-1 := by linarith
  have hp : 0 < Q (n-1) := lt_of_lt_of_le (by positivity) hq
  unfold r
  rw [lt_div_iff₀ (hp.trans_le p), div_lt_iff₀ (hp.trans_le p)]
  constructor
  · refine (mul_lt_mul_of_pos_left q (by positivity)).trans_le ?_
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (add_le_add_right lo.le 1) hp.le).trans u)
    have margin : ((n:ℝ)+1+5/(5*n+9)) ≤
        (2/(2*n+3 : ℝ)-5/(5*n+9 : ℝ))*(8*n^2*(n-1)) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      push_cast
      field_simp
      rw [← sub_nonneg]
      ring_nf
      positivity
    have e := margin.trans (mul_le_mul_of_nonneg_left hq
      (by rw [sub_nonneg]; field_simp; linarith))
    linarith
  · refine v.trans_le ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p (by positivity))
    have margin : (1:ℝ) ≤ (5/(5*n+4 : ℝ)-1/(n+1 : ℝ))*(8*n^2*(n-1)) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      push_cast
      field_simp
      rw [← sub_nonneg]
      ring_nf
      positivity
    have e := margin.trans (mul_le_mul_of_nonneg_left hq
      (by rw [sub_nonneg]; field_simp; linarith))
    linarith [mul_le_mul_of_nonneg_right hi.le hp.le]

lemma exp_interval :
    2.718281828459 < Real.exp 1 ∧ Real.exp 1 < 2.718281828460 := by
  have h := abs_le.mp (Real.exp_bound (x := 1) (by norm_num) (n := 18) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith

lemma initial : a 3 = 20 ∧ a 4 = 101 ∧ a 5 = 620 ∧ a 6 = 4420 ∧ a 7 = 35894 := by
  obtain ⟨l,u⟩ := exp_interval
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    unfold a
    rw [Int.ceil_eq_iff]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [← one_div]
    constructor
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith

lemma tight (n : ℕ) (hn : 6 ≤ n) :
    (n:ℝ)+1+5/(5*n+9 : ℝ) < r n ∧ r n < (n:ℝ)+1+5/(5*n+4 : ℝ) := by
  by_cases h : 8 ≤ n
  · exact large n h
  obtain ⟨_,a4,a5,a6,a7⟩ := initial
  interval_cases n <;> norm_num [r, a4,a5,a6,a7]

lemma bounds (n : ℕ) (hn : 3 < n) :
    (n:ℝ)+1 < r n ∧ r n < (n:ℝ)+2 := by
  by_cases h : n = 4
  · obtain ⟨a3,a4,_⟩ := initial
    subst n
    norm_num [r,a3,a4]
  by_cases h5 : n = 5
  · obtain ⟨_,a4,a5,_⟩ := initial
    subst n
    norm_num [r,a4,a5]
  obtain ⟨l,u⟩ := tight n (by omega)
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
  have : 5/(5*n+4 : ℝ) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  constructor <;> linarith [show (0:ℝ) < 5/(5*n+9 : ℝ) by positivity]

lemma increase (n : ℕ) (hn : 3 < n) : r n < r (n+1) := by
  have h := (bounds (n+1) (by omega)).1
  push_cast at h
  linarith [(bounds n hn).2]

lemma recip (n : ℕ) : b n = 1 / r (n+1) := by
  simp [b,r,one_div]

end RatioProof
open RatioProof

theorem OMA.solution : type_of% @OMA.S_oeis_a323274_c2.main := by
  intro n hn
  refine ⟨?_, bounds n hn, sub_pos.mpr (increase n hn), ?_⟩
  · rw [recip, recip]
    have h := (bounds (n+1) (by omega)).1
    have h1 : 1 < r (n+1) := by linarith [show (0:ℝ) < ↑(n+1) by positivity]
    have hp : 0 < r (n+1) := by linarith
    exact ⟨by positivity, (div_lt_iff₀ hp).mpr (by linarith),
      sub_neg.mpr (one_div_lt_one_div_of_lt hp (increase _ (by omega)))⟩
  · by_cases h : n = 4
    · subst n
      obtain ⟨a3,a4,a5,_⟩ := initial
      norm_num [r,a3,a4,a5]
    by_cases h5 : n = 5
    · subst n
      obtain ⟨_,a4,a5,a6,_⟩ := initial
      norm_num [r,a4,a5,a6]
    have l := (tight n (by omega)).1
    have u := (tight (n+1) (by omega)).2
    push_cast at u
    rw [show 5*((n:ℝ)+1)+4 = 5*n+9 by ring] at u
    exact iff_of_true (by linarith) (by omega)
