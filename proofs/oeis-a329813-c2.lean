import OMAStatements.S_oeis_a329813_c2
open Filter Topology OMA.S_oeis_a329813_c2
namespace CycleProof

noncomputable def u : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => ((n : ℝ)+2) * u (n+1) / u n

lemma ur : recurrence u := by intro n; rw [u]

lemma up (n : ℕ) : 0 < u n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [u]
  | one => norm_num [u]
  | more n a b => rw [ur n]; positivity

variable {b : ℕ → ℝ}

lemma nz (x : b 0 ≠ 0) (y : b 1 ≠ 0) (r : recurrence b) (n : ℕ) : b n ≠ 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact x
  | one => exact y
  | more n a d => rw [r n]; exact div_ne_zero (mul_ne_zero (by positivity) d) a

lemma six (x : b 0 ≠ 0) (y : b 1 ≠ 0) (r : recurrence b) (n : ℕ) :
    b (n+6) = b n * (n+6 : ℝ) * (n+5 : ℝ) / (((n : ℝ)+3)*(n+2 : ℝ)) := by
  have t (k : ℕ) : b (k+3) = ((k : ℝ)+3)*((k : ℝ)+2)/b k := by
    rw [r (k+1), r k]
    push_cast
    have h1 := nz x y r (k+1)
    have := nz x y r k
    field_simp
    ring
  rw [t (n+3), t n]
  push_cast
  have := nz x y r n
  field_simp
  ring

lemma us (n : ℕ) : u (n+6) = u n * (n+6 : ℝ) * (n+5 : ℝ) / (((n : ℝ)+3)*(n+2 : ℝ)) := six (up 0).ne' (up 1).ne' ur n


noncomputable def f (i n : ℕ) := u (6*n+i) / ((6*n+i : ℕ) : ℝ)
noncomputable def g (i n : ℕ) := u (6*n+i) / (((6*n+i : ℕ) : ℝ)+2)
noncomputable def c (i : ℕ) := ⨅ n, f i n

/- Along each residue class, f decreases and g increases, enclosing the limit. -/
lemma dec (i : ℕ) (hi : 1 ≤ i) : Antitone (f i) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold f
  rw [show 6*(n+1)+i = 6*n+i+6 by omega, us]
  generalize hk : 6*n+i = k
  have hp : 0 < k := by omega
  have hu := up k
  push_cast
  field_simp
  nlinarith

lemma inc (i : ℕ) : Monotone (g i) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold g
  rw [show 6*(n+1)+i = 6*n+i+6 by omega, us]
  generalize hk : 6*n+i = k
  have hu := up k
  push_cast
  field_simp
  nlinarith

lemma bd (i : ℕ) : BddBelow (Set.range (f i)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (up _).le (by positivity)

lemma conv (i : ℕ) (hi : 1 ≤ i) : Tendsto (f i) atTop (𝓝 (c i)) :=
  tendsto_atTop_ciInf (dec i hi) (bd i)

lemma bounds (i : ℕ) (hi : 1 ≤ i) : g i 2 ≤ c i ∧ c i ≤ f i 2 := by
  refine ⟨ge_of_tendsto (conv i hi) ?_, ciInf_le (bd i) 2⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply (inc i hn).trans
  unfold g f
  have hp : 0 < 6*n+i := by omega
  exact div_le_div_of_nonneg_left (up _).le (by positivity) (by linarith)

/- At indices 13 through 18 the six enclosing intervals are disjoint. -/
lemma orderC :
    0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 6 ∧ c 6 < c 3 ∧ c 3 < c 5 ∧ c 5 < c 4 := by
  have h1 := bounds 1 (by decide)
  have h2 := bounds 2 (by decide)
  have h3 := bounds 3 (by decide)
  have h4 := bounds 4 (by decide)
  have h5 := bounds 5 (by decide)
  have h6 := bounds 6 (by decide)
  norm_num [g, f,
    show u 18 = _ from us 12,
    show u 17 = _ from us 11,
    show u 16 = _ from us 10,
    show u 15 = _ from us 9,
    show u 14 = _ from us 8,
    show u 13 = _ from us 7,
    show u 12 = _ from us 6,
    show u 11 = _ from us 5,
    show u 10 = _ from us 4,
    show u 9 = _ from us 3,
    show u 8 = _ from us 2,
    show u 7 = _ from us 1, u] at h1 h2 h3 h4 h5 h6
  constructor
  · exact lt_of_lt_of_le (by norm_num) h1.1
  constructor
  · exact lt_of_le_of_lt h1.2 (lt_of_lt_of_le (by norm_num) h2.1)
  constructor
  · exact lt_of_le_of_lt h2.2 (lt_of_lt_of_le (by norm_num) h6.1)
  constructor
  · exact lt_of_le_of_lt h6.2 (lt_of_lt_of_le (by norm_num) h3.1)
  constructor
  · exact lt_of_le_of_lt h3.2 (lt_of_lt_of_le (by norm_num) h5.1)
  exact lt_of_le_of_lt h5.2 (lt_of_lt_of_le (by norm_num) h4.1)

lemma scaled (x : b 0 ≠ 0) (y : b 1 ≠ 0) (r : recurrence b)
    (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 6) (n : ℕ) :
    b (6*n+i) = u (6*n+i) * scale (b 0) (b 1) i := by
  induction n with
  | zero =>
    interval_cases i <;>
      norm_num [r 4, r 3, r 2, r 1, r 0, u, scale] <;> field_simp <;> ring
  | succ n ih =>
    rw [show 6*(n+1)+i = 6*n+i+6 by omega, six x y r, us, ih]
    ring
end CycleProof

open CycleProof

theorem OMA.solution : type_of% @OMA.S_oeis_a329813_c2.main := by
  refine ⟨c, orderC, ?_⟩
  intro b x y r i hi hj
  convert (conv i hi).mul_const (scale (b 0) (b 1) i) using 1
  funext n
  unfold f
  rw [scaled x y r i hi hj n]
  ring
