import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1

-- Reduction Mathoverflow339137.mathoverflow_339137.R3.H2.R1.H2.R1 of Mathoverflow339137.mathoverflow_339137.R3.H2.R1.H2

/-
# Support-propagation obstructions and low-degree elimination (degrees 4, 5, 6 and 7)

Starting from the open core `R3.H2.R1.H2` of MathOverflow 339137 (normalized monic nonnegative
factors `P, Q` with `P * Q` binary, non-totally-real coefficients, non-palindromic supports of
size at least `4`, and matched zero runs), we prove:

1. Full symmetry between `P` and `Q`, and reversal symmetry `(P, Q) ↦ (P.reverse, Q.reverse)`.
2. A general support-propagation toolbox valid in all degrees `d`.
3. Infinite-degree elimination theorems:
   - `zero_one_of_top_zero_run`: if all zeros below `d` form a top run `[d - k, d - 1]` with
     `2 * k ≤ d`, then `P` is a `0, 1` polynomial.
   - `zero_one_of_one_zero`: if `P` has at most one zero below `d` (`P.natDegree ≤ P.support.card`),
     then `P` is a `0, 1` polynomial. Thus `P.support.card < P.natDegree` and
     `Q.support.card < Q.natDegree` in all degrees.
   - `zero_one_of_two_zeros_half_split`: if `P` has two zeros `z1 < z2` with `2 * z1 < d < z1 + z2`,
     then `P` is a `0, 1` polynomial.
   - `two_step_contraction`: if `P_1, P_2 > 0` and `P_3 = Q_3 = 0`, then `P_1 = P_2 = 1` and
     `Q_1 = Q_2 = 0`.
4. Complete elimination of all degrees `P.natDegree ≤ 6` and `Q.natDegree ≤ 6`, as well as all
   degree-7 factors with at least `5` nonzero terms.

We then split the remaining open core into:
- `H1`: tetranomial factors (`P.support.card = 4 ∨ Q.support.card = 4`) with `6 < P.natDegree` and
  `6 < Q.natDegree`.
- `H2`: factors with `5 ≤ P.support.card`, `5 ≤ Q.support.card`, `7 < P.natDegree`,
  `7 < Q.natDegree`, `P.support.card < P.natDegree`, and `Q.support.card < Q.natDegree`.
-/

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1_H2_R1

open Polynomial Finset
open Mathoverflow339137
open OMA.R_Mathoverflow339137_mathoverflow_339137_R3

-- ## Section 1: Reversal and P/Q symmetry

lemma coeff_mul_eq_sum_range (P Q : ℝ[X]) (k : ℕ) :
    (P * Q).coeff k = ∑ j ∈ range (k + 1), P.coeff (k - j) * Q.coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  rw [← Finset.sum_range_reflect (fun j => P.coeff (k - j) * Q.coeff j) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h1 : k + 1 - 1 - j = k - j := by omega
  rw [h1, Nat.sub_sub_self hj']

lemma reverse_coeff_eq {P : ℝ[X]} {k : ℕ} (hk : k ≤ P.natDegree) :
    P.reverse.coeff k = P.coeff (P.natDegree - k) := by
  rw [coeff_reverse, revAt_le hk]

lemma reverse_natDegree_eq {P : ℝ[X]} (hp0 : P.coeff 0 = 1) :
    P.reverse.natDegree = P.natDegree := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_reverse]
    have hgt : ¬ m ≤ P.natDegree := by omega
    have hrev : revAt P.natDegree m = m := by
      change (if m ≤ P.natDegree then P.natDegree - m else m) = m
      simp [hgt]
    rw [hrev]
    exact coeff_eq_zero_of_natDegree_lt hm
  · apply le_natDegree_of_ne_zero
    rw [reverse_coeff_eq (le_refl _), Nat.sub_self, hp0]
    exact one_ne_zero

lemma reverse_monic {P : ℝ[X]} (hp0 : P.coeff 0 = 1) : P.reverse.Monic := by
  rw [Monic, leadingCoeff, reverse_natDegree_eq hp0, reverse_coeff_eq (le_refl _), Nat.sub_self, hp0]

lemma reverse_coeff_zero {P : ℝ[X]} (hP : P.Monic) : P.reverse.coeff 0 = 1 := by
  rw [reverse_coeff_eq (Nat.zero_le _), Nat.sub_zero, hP.coeff_natDegree]

lemma reverse_nonneg {P : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n) (n : ℕ) :
    0 ≤ P.reverse.coeff n := by
  rw [coeff_reverse]
  exact hp _

lemma reverse_mul_bin {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) :
    ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hrev : P.reverse * Q.reverse = (P * Q).reverse := (reverse_mul_of_domain P Q).symm
  rw [hrev]
  intro n
  rw [coeff_reverse]
  exact hR _

lemma bin_of_reverse_bin {P : ℝ[X]} (_hP : P.Monic) (_hp0 : P.coeff 0 = 1)
    (hrev : ∀ n, P.reverse.coeff n = 0 ∨ P.reverse.coeff n = 1) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  intro n
  by_cases hn : n ≤ P.natDegree
  · have h := hrev (P.natDegree - n)
    rw [reverse_coeff_eq (by omega), Nat.sub_sub_self hn] at h
    exact h
  · left
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma reverse_asym {P : ℝ[X]} (hp0 : P.coeff 0 = 1)
    (hasym : ∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0) :
    ∃ k, k ≤ P.reverse.natDegree ∧ P.reverse.coeff k ≠ 0 ∧
      P.reverse.coeff (P.reverse.natDegree - k) = 0 := by
  obtain ⟨k, hk, hknz, hkz⟩ := hasym
  refine ⟨P.natDegree - k, ?_, ?_, ?_⟩
  · rw [reverse_natDegree_eq hp0]; omega
  · rw [reverse_coeff_eq (by omega), Nat.sub_sub_self hk]; exact hknz
  · rw [reverse_natDegree_eq hp0, Nat.sub_sub_self hk, reverse_coeff_eq hk]; exact hkz

lemma not_totally_real_of_not_zero_one {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hTR : ∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) :
    ∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (Q.coeff n)) = 0 ∧ z.im ≠ 0 := by
  by_contra hQTR
  push Not at hQTR
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by
    rw [mul_comm]; exact hR
  have hQzo := zero_one_of_totally_real hQ hP hq hp hq0 hp0 hRQ hQTR
  have hPzo := zo_of_zo hq0 hQzo hp hRQ
  obtain ⟨n, z, hz, hzim⟩ := hTR
  rcases hPzo n with h0 | h1
  · rw [h0] at hz
    have hmp : minpoly ℚ (0 : ℝ) = Polynomial.X := by
      have : (0 : ℝ) = algebraMap ℚ ℝ 0 := by simp
      rw [this, minpoly.eq_X_sub_C]
      simp
    rw [hmp, aeval_X] at hz
    rw [hz] at hzim
    exact hzim rfl
  · rw [h1] at hz
    have hmp : minpoly ℚ (1 : ℝ) = Polynomial.X - 1 := by
      have : (1 : ℝ) = algebraMap ℚ ℝ 1 := by simp
      rw [this, minpoly.eq_X_sub_C]
      simp
    rw [hmp, map_sub, aeval_X, map_one, sub_eq_zero] at hz
    rw [hz] at hzim
    exact hzim rfl

lemma degree_gt_three {P : ℝ[X]}
    (hasym : ∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0)
    (hcard : 4 ≤ P.support.card) : 3 < P.natDegree := by
  by_contra hle
  obtain ⟨k, hk, _, hkz⟩ := hasym
  have hsupp : P.support = Finset.range 4 :=
    Finset.eq_of_subset_of_card_le (Polynomial.supp_subset_range (by omega)) (by simpa using hcard)
  have hmem : P.natDegree - k ∈ P.support := by
    rw [hsupp, Finset.mem_range]; omega
  exact Polynomial.mem_support_iff.mp hmem hkz

-- ## Section 2: General support-propagation toolbox (all degrees)

/-- If `P.coeff k = 1`, then for every `1 ≤ j ≤ k`, `P.coeff (k - j) * Q.coeff j = 0`. -/
lemma mul_zero_of_p_one {P Q : ℝ[X]}
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {k j : ℕ} (hpk : P.coeff k = 1) (hj0 : 0 < j) (hjk : j ≤ k) :
    P.coeff (k - j) * Q.coeff j = 0 := by
  have h2 := two_terms_le hp hq (N := k) (x := (k, 0)) (y := (k - j, j))
    (by simp) (by simp; omega) (by intro h; exact (Nat.pos_iff_ne_zero.mp hj0) (congrArg Prod.snd h).symm)
  simp only at h2
  rw [hpk, hq0, one_mul] at h2
  have hnn : 0 ≤ P.coeff (k - j) * Q.coeff j := mul_nonneg (hp _) (hq _)
  rcases hR k with h0 | h1 <;> linarith

/-- If `P.coeff k = 1`, `0 < j ≤ k`, and `P.coeff (k - j) ≠ 0`, then `Q.coeff j = 0`. -/
lemma q_zero_of_p_one {P Q : ℝ[X]}
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {k j : ℕ} (hpk : P.coeff k = 1) (hj0 : 0 < j) (hjk : j ≤ k)
    (hpos : P.coeff (k - j) ≠ 0) : Q.coeff j = 0 := by
  have h := mul_zero_of_p_one hp hq hq0 hR hpk hj0 hjk
  exact (mul_eq_zero.mp h).resolve_left hpos

/-- At `k = P.natDegree`: if `0 < j ≤ P.natDegree` and `P.coeff (P.natDegree - j) ≠ 0`, then `Q.coeff j = 0`. -/
lemma q_zero_of_top {P Q : ℝ[X]} (hP : P.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {j : ℕ} (hj0 : 0 < j) (hjd : j ≤ P.natDegree)
    (hpos : P.coeff (P.natDegree - j) ≠ 0) : Q.coeff j = 0 :=
  q_zero_of_p_one hp hq hq0 hR hP.coeff_natDegree hj0 hjd hpos

/-- If `P.coeff k = 1` and `P.coeff (k + w) ≠ 0` with `0 < w`, then `Q.coeff w < 1`. -/
lemma q_lt_one_of_p_one_add {P Q : ℝ[X]}
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {k w : ℕ} (hpk : P.coeff k = 1) (hw : 0 < w) (hpos : P.coeff (k + w) ≠ 0) :
    Q.coeff w < 1 := by
  have h2 := two_terms_le hp hq (N := k + w) (x := (k + w, 0)) (y := (k, w))
    (by simp) (by simp) (by intro h; exact (Nat.pos_iff_ne_zero.mp hw) (congrArg Prod.snd h).symm)
  simp only at h2
  rw [hpk, hq0, mul_one, one_mul] at h2
  have hlt : 0 < P.coeff (k + w) := lt_of_le_of_ne (hp _) (Ne.symm hpos)
  rcases hR (k + w) with h0 | h1 <;> linarith [hq w]

/-- Special case `k = 0`: if `0 < w` and `P.coeff w ≠ 0`, then `Q.coeff w < 1`. -/
lemma q_lt_one_of_p_pos {P Q : ℝ[X]}
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {w : ℕ} (hw : 0 < w) (hpos : P.coeff w ≠ 0) : Q.coeff w < 1 := by
  simpa using q_lt_one_of_p_one_add hp hq hq0 hR hp0 hw (by simpa using hpos)

/-- If `P.coeff k ≠ 0` and every `1 ≤ j ≤ k` has `P.coeff (k - j) * Q.coeff j = 0`, then `P.coeff k = 1`. -/
lemma p_eq_one_of_isolated {P Q : ℝ[X]}
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {k : ℕ} (hpos : P.coeff k ≠ 0)
    (hiso : ∀ j, 1 ≤ j → j ≤ k → P.coeff (k - j) * Q.coeff j = 0) :
    P.coeff k = 1 := by
  have hsum : (P * Q).coeff k = P.coeff k := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ']
    simp only [Nat.sub_zero, hq0, mul_one]
    have hzero : ∑ x ∈ range k, P.coeff (k - (x + 1)) * Q.coeff (x + 1) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := mem_range.mp hx
      exact hiso (x + 1) (by omega) (by omega)
    rw [hzero, zero_add]
  rcases hR k with h0 | h1
  · exact absurd (hsum.symm.trans h0) hpos
  · exact hsum.symm.trans h1

/-- If `P.coeff z = 0` and `w ∈ [1, z]` is the unique term that can contribute to `(P * Q).coeff z`,
then `(P * Q).coeff z = P.coeff (z - w) * Q.coeff w`. -/
lemma coeff_mul_single_term {P Q : ℝ[X]} {z w : ℕ}
    (hpz : P.coeff z = 0) (_hw1 : 1 ≤ w) (hwz : w ≤ z)
    (hother : ∀ j, 1 ≤ j → j ≤ z → j ≠ w → P.coeff (z - j) * Q.coeff j = 0) :
    (P * Q).coeff z = P.coeff (z - w) * Q.coeff w := by
  rw [coeff_mul_eq_sum_range]
  refine (Finset.sum_eq_single w ?_ ?_).trans rfl
  · intro j hj hne
    have hj' : j ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [hpz]
    · exact hother j hjpos hj' hne
  · intro hnot
    exact absurd (mem_range.mpr (by omega)) hnot

/-- Single-term dichotomy: if `(P * Q).coeff z = P.coeff (z - w) * Q.coeff w` with `P.coeff (z - w) ≠ 0`,
then either `Q.coeff w = 0`, or (`Q.coeff w = 1` and `P.coeff (z - w) = 1`). -/
lemma single_term_dichotomy {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {z w : ℕ} (hpz : P.coeff z = 0) (hw1 : 1 ≤ w) (hwz : w ≤ z)
    (hpw : P.coeff (z - w) ≠ 0)
    (hother : ∀ j, 1 ≤ j → j ≤ z → j ≠ w → P.coeff (z - j) * Q.coeff j = 0) :
    Q.coeff w = 0 ∨ (Q.coeff w = 1 ∧ P.coeff (z - w) = 1) := by
  have heq := coeff_mul_single_term hpz hw1 hwz hother
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
  have hp_le : P.coeff (z - w) ≤ 1 := coeff_le_one hQ hp hq hR (z - w)
  have hq_le : Q.coeff w ≤ 1 := coeff_le_one hP hq hp hRQ w
  have hp_pos : 0 < P.coeff (z - w) := lt_of_le_of_ne (hp _) (Ne.symm hpw)
  have hq_nn : 0 ≤ Q.coeff w := hq w
  rcases hR z with h0 | h1
  · left
    have hmul : P.coeff (z - w) * Q.coeff w = 0 := heq.symm.trans h0
    exact (mul_eq_zero.mp hmul).resolve_left hpw
  · right
    have hmul : P.coeff (z - w) * Q.coeff w = 1 := heq.symm.trans h1
    constructor <;> nlinarith

/-- Single-term kill: if in addition `Q.coeff w < 1`, then `Q.coeff w = 0`. -/
lemma q_zero_of_single_term_lt_one {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {z w : ℕ} (hpz : P.coeff z = 0) (hw1 : 1 ≤ w) (hwz : w ≤ z)
    (hpw : P.coeff (z - w) ≠ 0) (hqlt : Q.coeff w < 1)
    (hother : ∀ j, 1 ≤ j → j ≤ z → j ≠ w → P.coeff (z - j) * Q.coeff j = 0) :
    Q.coeff w = 0 := by
  rcases single_term_dichotomy hP hQ hp hq hR hpz hw1 hwz hpw hother with h0 | ⟨h1, _⟩
  · exact h0
  · linarith

/-- If `Q.coeff j = 0` for all `1 ≤ j ≤ P.natDegree`, then `P` is a `0, 1` polynomial. -/
lemma zero_one_of_q_prefix_zero {P Q : ℝ[X]}
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hqz : ∀ j, 1 ≤ j → j ≤ P.natDegree → Q.coeff j = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  intro n
  by_cases hn : n ≤ P.natDegree
  · by_cases hp0 : P.coeff n = 0
    · exact Or.inl hp0
    · right
      exact p_eq_one_of_isolated hq0 hR hp0 fun j hj1 hjn => by
        rw [hqz j hj1 (by omega), mul_zero]
  · left
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Two-step consecutive contraction: if `P_1 > 0`, `P_2 > 0`, `P_3 = 0`, `Q_3 = 0`, then
`P_1 = 1`, `P_2 = 1`, `Q_1 = 0`, `Q_2 = 0`. -/
lemma two_step_contraction {P Q : ℝ[X]} (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0)
    (hp3 : P.coeff 3 = 0) (hq3 : Q.coeff 3 = 0) :
    P.coeff 1 = 1 ∧ P.coeff 2 = 1 ∧ Q.coeff 1 = 0 ∧ Q.coeff 2 = 0 := by
  set a := P.coeff 1
  set b := P.coeff 2
  set q1 := Q.coeff 1
  set q2 := Q.coeff 2
  have ha0 : 0 < a := lt_of_le_of_ne (hp 1) (Ne.symm hp1)
  have hb0 : 0 < b := lt_of_le_of_ne (hp 2) (Ne.symm hp2)
  have ha1 : a ≤ 1 := coeff_le_one hQ hp hq hR 1
  have hb1 : b ≤ 1 := coeff_le_one hQ hp hq hR 2
  have hq1_nn : 0 ≤ q1 := hq 1
  have hq2_nn : 0 ≤ q2 := hq 2
  have hr1 : (P * Q).coeff 1 = a + q1 := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, hp0, hq0, one_mul, mul_one]; rfl
  have hq1_eq : q1 = 1 - a := by
    rcases hR 1 with h0 | h1 <;> linarith
  have hr2 : (P * Q).coeff 2 = b + a * q1 + q2 := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, hp0, hq0, one_mul, mul_one]
    change P.coeff 2 + P.coeff 1 * Q.coeff 1 + Q.coeff 2 = b + a * q1 + q2
    rfl
  have hq2_eq : q2 = 1 - b - a * q1 := by
    have : 0 ≤ a * q1 := mul_nonneg ha0.le hq1_nn
    rcases hR 2 with h0 | h1 <;> linarith
  have hr3 : (P * Q).coeff 3 = b * q1 + a * q2 := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, hp0, hq0, hp3, hq3, mul_one,
      mul_zero]
    have h31 : (3 : ℕ) - 1 = 2 := rfl
    have h32 : (3 : ℕ) - 2 = 1 := rfl
    rw [h31, h32]; ring
  have hr3_lt : b * q1 + a * q2 < 1 := by
    by_cases hhalf : a ≤ 1 / 2
    · have hid : b * q1 + a * q2 = (1 - a) - (1 - 2 * a) * q2 - a * (1 - a) * q1 := by
        rw [hq1_eq] at hq2_eq ⊢
        nlinarith
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * a by linarith) hq2_nn,
        mul_nonneg (mul_nonneg ha0.le (show 0 ≤ 1 - a by linarith)) hq1_nn]
    · push Not at hhalf
      have hid : b * q1 + a * q2 = a * (1 - a + a ^ 2) + b * (1 - 2 * a) := by
        rw [hq2_eq, hq1_eq]; ring
      have h1 : a * (1 - a + a ^ 2) ≤ 1 := by
        nlinarith [sq_nonneg (a - 1)]
      have h2 : b * (1 - 2 * a) < 0 := mul_neg_of_pos_of_neg hb0 (by linarith)
      linarith
  have hr3_zero : b * q1 + a * q2 = 0 := by
    rcases hR 3 with h0 | h1
    · linarith
    · linarith
  have hq1_zero : q1 = 0 := by
    nlinarith [mul_nonneg hb0.le hq1_nn, mul_nonneg ha0.le hq2_nn]
  have hq2_zero : q2 = 0 := by
    nlinarith [mul_nonneg hb0.le hq1_nn, mul_nonneg ha0.le hq2_nn]
  refine ⟨by linarith, by nlinarith, hq1_zero, hq2_zero⟩

-- ## Section 3: Infinite-degree general elimination theorems

/-- **Top-Zero-Run Theorem (all degrees):** if `2 * k ≤ P.natDegree`, every index `< d - k` lies in
`P.support`, and every index in `[d - k, d - 1]` is zero, then `P` is a `0, 1` polynomial. -/
lemma zero_one_of_top_zero_run {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {k : ℕ} (hk : 2 * k ≤ P.natDegree)
    (hpos : ∀ i, i < P.natDegree - k → P.coeff i ≠ 0)
    (hzero : ∀ i, P.natDegree - k ≤ i → i < P.natDegree → P.coeff i = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  set d := P.natDegree
  have hq_high : ∀ j, k < j → j ≤ d → Q.coeff j = 0 := by
    intro j hj1 hj2
    exact q_zero_of_top hP hp hq hq0 hR (by omega) hj2 (hpos (d - j) (by omega))
  -- Induct downward from m = k to m = 1 to show Q.coeff m = 0 (or handle Q.coeff k = 1 when 2*k = d)
  by_cases hqk1 : Q.coeff k = 1 ∧ 0 < k
  · -- When Q.coeff k = 1, [x^k](P*Q) = 1 + sum_{j=1}^{k-1} P_{k-j} Q_j <= 1 forces Q_1..Q_{k-1} = 0
    have hq_small : ∀ j, 1 ≤ j → j < k → Q.coeff j = 0 := by
      intro j hj1 hjk
      have h2 := two_terms_le hp hq (N := k) (x := (0, k)) (y := (k - j, j))
        (by simp) (by simp; omega)
        (by intro h; exact (by omega : j ≠ k) (congrArg Prod.snd h).symm)
      simp only at h2
      rw [hp0, hqk1.1, one_mul] at h2
      have hp_pos : 0 < P.coeff (k - j) :=
        lt_of_le_of_ne (hp _) (Ne.symm (hpos (k - j) (by omega)))
      have hnn : 0 ≤ P.coeff (k - j) * Q.coeff j := mul_nonneg hp_pos.le (hq j)
      have hmul0 : P.coeff (k - j) * Q.coeff j = 0 := by
        rcases hR k with h0 | h1 <;> linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hp_pos)
    -- Then every i < d - k has P.coeff i = 1 (note if i < k it is isolated; if i >= k then P_i + Q_k > 1 impossible)
    intro n
    by_cases hn : n < d - k
    · by_cases hnk : n < k
      · right
        exact p_eq_one_of_isolated hq0 hR (hpos n hn) fun j hj1 hjn => by
          rw [hq_small j hj1 (by omega), mul_zero]
      · -- n >= k and n < d - k: then n - k < d - k so P_{n-k} > 0, contradicting [x^n] >= P_n + P_{n-k} * Q_k = P_n + P_{n-k}
        -- Wait: if n = k, P_k + Q_k = P_k + 1 > 1!
        exfalso
        have h2 := two_terms_le hp hq (N := n) (x := (n, 0)) (y := (n - k, k))
          (by simp) (by simp; omega)
          (by intro h; exact (Nat.pos_iff_ne_zero.mp hqk1.2) (congrArg Prod.snd h).symm)
        simp only at h2
        rw [hq0, hqk1.1, mul_one, mul_one] at h2
        have hp_n : 0 < P.coeff n := lt_of_le_of_ne (hp n) (Ne.symm (hpos n hn))
        have hp_nk : 0 < P.coeff (n - k) := lt_of_le_of_ne (hp _) (Ne.symm (hpos (n - k) (by omega)))
        -- If n = k then P_0 = 1 so P_k + 1 > 1; if n > k wait: could P_n + P_{n-k} <= 1?
        -- Note n < d - k and 2*k <= d: actually if 2*k < d then P_k > 0, so at x^k we get P_k + 1 > 1!
        have h2k : 2 * k = d := by
          by_contra hne
          have hkl : k < d - k := by omega
          have h2' := two_terms_le hp hq (N := k) (x := (k, 0)) (y := (0, k))
            (by simp) (by simp)
            (by intro h; exact (Nat.pos_iff_ne_zero.mp hqk1.2) (congrArg Prod.snd h).symm)
          simp only at h2'
          rw [hp0, hq0, hqk1.1, mul_one, one_mul] at h2'
          have hpk : 0 < P.coeff k := lt_of_le_of_ne (hp k) (Ne.symm (hpos k hkl))
          rcases hR k with h0 | h1 <;> linarith
        omega
    · by_cases hnd : n = d
      · right; rw [hnd]; exact hP.coeff_natDegree
      · left
        by_cases hlt : n < d
        · exact hzero n (by omega) hlt
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · -- Q.coeff k < 1 (or k = 0): show by downward induction Q.coeff j = 0 for all 1 <= j <= d!
    have hq_all : ∀ m, m ≤ k → ∀ j, k - m < j → j ≤ d → Q.coeff j = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ j hj1 hj2
        exact hq_high j (by omega) hj2
      | succ m ih =>
        intro hmk j hj1 hj2
        by_cases hj_gt : k - m < j
        · exact ih (by omega) j hj_gt hj2
        · have hjeq : j = k - m := by omega
          subst hjeq
          have hj_pos : 1 ≤ k - m := by omega
          -- Use z = d - 1 - m (which is in [d - k, d - 1], so P_z = 0)
          -- Its unique term is w = k - m, since z - (k - m) = d - 1 - k < d - k!
          -- Any j' > k - m has Q_{j'} = 0 by ih; any 1 <= j' < k - m has z - j' >= d - k so P_{z - j'} = 0!
          have hq_lt : Q.coeff (k - m) < 1 := by
            by_cases hm0 : m = 0
            · subst hm0
              have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
              have hle : Q.coeff k ≤ 1 := coeff_le_one hP hq hp hRQ k
              exact lt_of_le_of_ne hle (fun heq => hqk1 ⟨by simpa using heq, by omega⟩)
            · exact q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) (hpos (k - m) (by omega))
          exact q_zero_of_single_term_lt_one hP hQ hp hq hR
            (z := d - 1 - m) (w := k - m)
            (hzero (d - 1 - m) (by omega) (by omega))
            hj_pos (by omega)
            (hpos (d - 1 - m - (k - m)) (by omega))
            hq_lt
            (fun j' hj'1 hj'z hj'ne => by
              by_cases hbig : k - m < j'
              · rw [ih (by omega) j' hbig (by omega), mul_zero]
              · rw [hzero (d - 1 - m - j') (by omega) (by omega), zero_mul])
    exact zero_one_of_q_prefix_zero hq0 hR fun j hj1 hjd => hq_all k (le_refl k) j (by omega) hjd

/-- **One-Zero Theorem (all degrees):** if `P.natDegree ≤ P.support.card`, then `P` is a `0, 1`
polynomial. -/
lemma zero_one_of_one_zero {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hcard : P.natDegree ≤ P.support.card) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  set d := P.natDegree
  by_cases hall : ∀ i, i ≤ d → P.coeff i ≠ 0
  · exact zero_one_of_top_zero_run hP hQ hp hq hp0 hq0 hR (k := 0) (by omega)
      (fun i hi => hall i (by omega)) (fun i h1 h2 => by omega)
  · push Not at hall
    obtain ⟨z, hzle, hpz⟩ := hall
    have hz0 : z ≠ 0 := by intro h; subst h; exact one_ne_zero (hp0.symm.trans hpz)
    have hzd : z ≠ d := by intro h; subst h; exact one_ne_zero (hP.coeff_natDegree.symm.trans hpz)
    -- Every i <= d with i != z has P.coeff i != 0 (otherwise support <= (range (d+1)).erase z \ {i} has card <= d - 1)
    have huniq : ∀ i, i ≤ d → i ≠ z → P.coeff i ≠ 0 := by
      intro i hile hiz hpi
      have hsub : P.support ⊆ ((Finset.range (d + 1)).erase z).erase i := by
        intro x hx
        have hxd : x < d + 1 := mem_range.mp (Polynomial.supp_subset_range (Nat.lt_succ_self d) hx)
        have hxz : x ≠ z := fun h => Polynomial.mem_support_iff.mp hx (h ▸ hpz)
        have hxi : x ≠ i := fun h => Polynomial.mem_support_iff.mp hx (h ▸ hpi)
        exact Finset.mem_erase.mpr ⟨hxi, Finset.mem_erase.mpr ⟨hxz, mem_range.mpr hxd⟩⟩
      have hc1 : (((Finset.range (d + 1)).erase z).erase i).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hiz, mem_range.mpr (by omega)⟩),
            Finset.card_erase_of_mem (mem_range.mpr (by omega)), Finset.card_range]
        omega
      have hc2 := Finset.card_le_card hsub
      omega
    -- If 2 * z = d then P has symmetric support!
    by_cases hmid : 2 * z = d
    · exact zero_one_of_symmetric_support hP hQ hp hq hp0 hq0 hR fun k hk hknz =>
        huniq (d - k) (by omega) (fun h => hknz (by rw [show k = z by omega]; exact hpz))
    · -- WLOG d - z < z (else reverse P and Q)
      by_cases hbig : d - z < z
      · set w := d - z
        have hq_other : ∀ j, 1 ≤ j → j ≤ d → j ≠ w → Q.coeff j = 0 := fun j hj1 hjd hne =>
          q_zero_of_top hP hp hq hq0 hR hj1 hjd (huniq (d - j) (by omega) (by omega))
        have hq_w_lt : Q.coeff w < 1 :=
          q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) (huniq w (by omega) (by omega))
        have hq_w_zero : Q.coeff w = 0 :=
          q_zero_of_single_term_lt_one hP hQ hp hq hR hpz (by omega) (by omega)
            (huniq (z - w) (by omega) (by omega)) hq_w_lt
            (fun j hj1 hjz hjne => by rw [hq_other j hj1 (by omega) hjne, mul_zero])
        exact zero_one_of_q_prefix_zero hq0 hR fun j hj1 hjd => by
          by_cases hjw : j = w
          · exact hjw ▸ hq_w_zero
          · exact hq_other j hj1 hjd hjw
      · -- Reverse P and Q!
        apply bin_of_reverse_bin hP hp0
        have hdrev : P.reverse.natDegree = d := reverse_natDegree_eq hp0
        set z' := d - z
        set w' := d - z'
        have hz'le : z' ≤ d := by omega
        have hbig' : w' < z' := by omega
        have hpz' : P.reverse.coeff z' = 0 := by
          rw [reverse_coeff_eq hz'le, Nat.sub_sub_self hzle]; exact hpz
        have huniq' : ∀ i, i ≤ d → i ≠ z' → P.reverse.coeff i ≠ 0 := by
          intro i hile hne
          rw [reverse_coeff_eq hile]
          exact huniq (d - i) (by omega) (by omega)
        have hPr := reverse_monic hp0
        have hQr := reverse_monic hq0
        have hpr := reverse_nonneg hp
        have hqr := reverse_nonneg hq
        have hpr0 := reverse_coeff_zero hP
        have hqr0 := reverse_coeff_zero hQ
        have hRr := reverse_mul_bin hP hQ hR
        have hq_other : ∀ j, 1 ≤ j → j ≤ d → j ≠ w' → Q.reverse.coeff j = 0 := fun j hj1 hjd hne =>
          q_zero_of_top hPr hpr hqr hqr0 hRr hj1 (by rw [hdrev]; exact hjd)
            (by rw [hdrev]; exact huniq' (d - j) (by omega) (by omega))
        have hq_w_lt : Q.reverse.coeff w' < 1 :=
          q_lt_one_of_p_pos hpr hqr hpr0 hqr0 hRr (by omega) (huniq' w' (by omega) (by omega))
        have hq_w_zero : Q.reverse.coeff w' = 0 :=
          q_zero_of_single_term_lt_one hPr hQr hpr hqr hRr hpz' (by omega) (by omega)
            (huniq' (z' - w') (by omega) (by omega)) hq_w_lt
            (fun j hj1 hjz hjne => by rw [hq_other j hj1 (by omega) hjne, mul_zero])
        exact zero_one_of_q_prefix_zero hqr0 hRr fun j hj1 hjd => by
          rw [hdrev] at hjd
          by_cases hjw : j = w'
          · exact hjw ▸ hq_w_zero
          · exact hq_other j hj1 hjd hjw

/-- **Two-Zero Half-Split Theorem (all degrees):** if `z1 < z2 < d`, `2 * z1 < d < z1 + z2`,
and `P` is nonzero at all `i ≤ d` except `z1, z2`, then `P` is a `0, 1` polynomial. -/
lemma zero_one_of_two_zeros_half_split {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {z1 z2 : ℕ} (hz10 : 0 < z1) (hz12 : z1 < z2) (hz2d : z2 < P.natDegree)
    (hsum : P.natDegree < z1 + z2) (hhalf : 2 * z1 < P.natDegree)
    (hpz1 : P.coeff z1 = 0) (hpz2 : P.coeff z2 = 0)
    (huniq : ∀ i, i ≤ P.natDegree → i ≠ z1 → i ≠ z2 → P.coeff i ≠ 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  set d := P.natDegree
  set w1 := d - z2
  set w2 := d - z1
  have hq_other : ∀ j, 1 ≤ j → j ≤ d → j ≠ w1 → j ≠ w2 → Q.coeff j = 0 := fun j hj1 hjd h1 h2 =>
    q_zero_of_top hP hp hq hq0 hR hj1 hjd (huniq (d - j) (by omega) (by omega) (by omega))
  have hq_w1_lt : Q.coeff w1 < 1 :=
    q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) (huniq w1 (by omega) (by omega) (by omega))
  have hq_w1_zero : Q.coeff w1 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hpz1 (by omega) (by omega)
      (huniq (z1 - w1) (by omega) (by omega) (by omega)) hq_w1_lt
      (fun j hj1 hjz hjne => by rw [hq_other j hj1 (by omega) hjne (by omega), mul_zero])
  have hq_w2_lt : Q.coeff w2 < 1 :=
    q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) (huniq w2 (by omega) (by omega) (by omega))
  have hq_w2_zero : Q.coeff w2 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hpz2 (by omega) (by omega)
      (huniq (z2 - w2) (by omega) (by omega) (by omega)) hq_w2_lt
      (fun j hj1 hjz hjne => by
        by_cases h1 : j = w1
        · rw [h1, hq_w1_zero, mul_zero]
        · rw [hq_other j hj1 (by omega) h1 hjne, mul_zero])
  exact zero_one_of_q_prefix_zero hq0 hR fun j hj1 hjd => by
    by_cases h1 : j = w1
    · exact h1 ▸ hq_w1_zero
    · by_cases h2 : j = w2
      · exact h2 ▸ hq_w2_zero
      · exact hq_other j hj1 hjd h1 h2

-- ## Section 4: Complete elimination of degrees 4, 5, and 6

lemma zero_one_of_deg_four {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 4) (hcard : 4 ≤ P.support.card) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 :=
  zero_one_of_one_zero hP hQ hp hq hp0 hq0 hR (by omega)

lemma card_support_eq_sum {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree = d) :
    P.support.card = ∑ i ∈ range (d + 1), if P.coeff i = 0 then 0 else 1 := by
  classical
  have hsub : P.support ⊆ range (d + 1) := Polynomial.supp_subset_range (by omega)
  rw [Finset.card_eq_sum_ones, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [Polynomial.mem_support_iff.mp hi]
  · intro i _ hi
    simp [Polynomial.notMem_support_iff.mp hi]

lemma zero_one_of_deg_five {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 5) (hcard : 4 ≤ P.support.card) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  by_cases h5 : 5 ≤ P.support.card
  · exact zero_one_of_one_zero hP hQ hp hq hp0 hq0 hR (by omega)
  · have hp5 : P.coeff 5 ≠ 0 := by rw [← hdeg, hP.coeff_natDegree]; exact one_ne_zero
    have hp0nz : P.coeff 0 ≠ 0 := by rw [hp0]; exact one_ne_zero
    have hcs := card_support_eq_sum hdeg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp0nz, hp5, ↓reduceIte, zero_add] at hcs
    by_cases h1 : P.coeff 1 = 0 <;> by_cases h2 : P.coeff 2 = 0 <;>
      by_cases h3 : P.coeff 3 = 0 <;> by_cases h4 : P.coeff 4 = 0
    all_goals
      try (simp only [h1, h2, h3, h4, ↓reduceIte] at hcs; omega)
    -- Remaining 6 cases with exactly 2 zeros in {1, 2, 3, 4}:
    -- 1. Z = {1, 2} -> reverse top-zero-run k = 2
    · apply bin_of_reverse_bin hP hp0
      have hd : P.reverse.natDegree = 5 := by rw [reverse_natDegree_eq hp0, hdeg]
      exact zero_one_of_top_zero_run (reverse_monic hp0) (reverse_monic hq0)
        (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
        (reverse_mul_bin hP hQ hR) (k := 2) (by omega)
        (fun i hi => by
          rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]
          interval_cases i <;> first | exact hp5 | assumption)
        (fun i hi1 hi2 => by
          rw [hd] at hi1 hi2; rw [reverse_coeff_eq (by omega), hdeg]
          interval_cases i <;> assumption)
    -- 2. Z = {1, 3} -> reverse two-zero half-split!
    · apply bin_of_reverse_bin hP hp0
      have hd : P.reverse.natDegree = 5 := by rw [reverse_natDegree_eq hp0, hdeg]
      exact zero_one_of_two_zeros_half_split (reverse_monic hp0) (reverse_monic hq0)
        (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
        (reverse_mul_bin hP hQ hR) (z1 := 2) (z2 := 4)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
        (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
        (fun i hi hi1 hi2 => by
          rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]
          interval_cases i <;> first | exact hp5 | exact hp0nz | assumption | omega)
    -- 3. Z = {1, 4} -> symmetric!
    · exact zero_one_of_symmetric_support hP hQ hp hq hp0 hq0 hR fun k hk hknz => by
        rw [hdeg] at hk ⊢
        interval_cases k <;>
          first | exact hp5 | exact hp0nz | exact absurd h1 hknz | exact absurd h4 hknz | assumption
    -- 4. Z = {2, 3} -> symmetric!
    · exact zero_one_of_symmetric_support hP hQ hp hq hp0 hq0 hR fun k hk hknz => by
        rw [hdeg] at hk ⊢
        interval_cases k <;>
          first | exact hp5 | exact hp0nz | exact absurd h2 hknz | exact absurd h3 hknz | assumption
    -- 5. Z = {2, 4} -> two-zero half-split!
    · exact zero_one_of_two_zeros_half_split hP hQ hp hq hp0 hq0 hR (z1 := 2) (z2 := 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) h2 h4
        (fun i hi hi1 hi2 => by
          rw [hdeg] at hi; interval_cases i <;> first | exact hp5 | exact hp0nz | assumption | omega)
    -- 6. Z = {3, 4} -> top-zero-run k = 2!
    · exact zero_one_of_top_zero_run hP hQ hp hq hp0 hq0 hR (k := 2) (by omega)
        (fun i hi => by rw [hdeg] at hi; interval_cases i <;> first | exact hp0nz | assumption)
        (fun i hi1 hi2 => by rw [hdeg] at hi1 hi2; interval_cases i <;> assumption)

/-- Helper: support `{0, 1, 3, 6}` of degree `6` forces `P` to be `0, 1`. -/
lemma deg6_0136 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 6)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 = 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp6 : P.coeff 6 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hpr0 := reverse_coeff_zero hP
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 6 := by rw [reverse_natDegree_eq hp0, hdeg]
  -- On P.reverse (support {0, 3, 5, 6}): qr_1 = 0, qr_3 = 0, and pr_1 = pr_2 = 0 so pr_3 is isolated -> p_3 = 1!
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hqr3 : Q.reverse.coeff 3 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp3)
  have hpr3_one : P.reverse.coeff 3 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp3)
      fun j hj1 hj3 => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp5]
        · rw [hqr3, mul_zero]
  have hp3_one : P.coeff 3 = 1 := by
    rwa [reverse_coeff_eq (by omega), hdeg] at hpr3_one
  -- On P: p_3 = 1 and p_1 != 0 kills q_2 = 0; then z = 2 gives q_1 = 0; then p_1 = 1!
  have hq2 : Q.coeff 2 = 0 := q_zero_of_p_one hp hq hq0 hR hp3_one (by omega) (by omega) hp1
  have hq1_lt : Q.coeff 1 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp1
  have hq1 : Q.coeff 1 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp2 (by omega) (by omega) hp1 hq1_lt
      fun j hj1 hj2 hjne => by interval_cases j; exact absurd rfl hjne; rw [hq2, mul_zero]
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by
      have : j = 1 := by omega
      subst this; rw [hq1, mul_zero]
  intro n
  by_cases hn : n ≤ 6
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inl hp2
    · exact Or.inr hp3_one
    · exact Or.inl hp4
    · exact Or.inl hp5
    · exact Or.inr hp6
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

/-- Helper: support `{0, 1, 4, 6}` of degree `6` forces `P` to be `0, 1`. -/
lemma deg6_0146 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 6)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 = 0) (hp3 : P.coeff 3 = 0)
    (hp4 : P.coeff 4 ≠ 0) (hp5 : P.coeff 5 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp6 : P.coeff 6 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq2 : Q.coeff 2 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp4)
  have hq5 : Q.coeff 5 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp1)
  have hq1_lt : Q.coeff 1 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp1
  have hq1 : Q.coeff 1 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp2 (by omega) (by omega) hp1 hq1_lt
      fun j hj1 hj2 hjne => by interval_cases j; exact absurd rfl hjne; rw [hq2, mul_zero]
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by
      have : j = 1 := by omega
      subst this; rw [hq1, mul_zero]
  have hq4_lt : Q.coeff 4 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp4
  have hq4 : Q.coeff 4 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp5 (by omega) (by omega) hp1 hq4_lt
      fun j hj1 hj5 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · rw [hq2, mul_zero]
        · rw [show (5 : ℕ) - 3 = 2 by rfl, hp2, zero_mul]
        · exact absurd rfl hjne
        · rw [hq5, mul_zero]
  have hq3_lt : Q.coeff 3 < 1 := q_lt_one_of_p_one_add hp hq hq0 hR hp1_one (by omega) hp4
  have hq3 : Q.coeff 3 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp3 (by omega) (by omega)
      (by simp [hp0]) hq3_lt
      fun j hj1 hj3 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · rw [hq2, mul_zero]
        · exact absurd rfl hjne
  have hp4_one : P.coeff 4 = 1 :=
    p_eq_one_of_isolated hq0 hR hp4 fun j hj1 hj4 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
      · rw [hq4, mul_zero]
  intro n
  by_cases hn : n ≤ 6
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inl hp2
    · exact Or.inl hp3
    · exact Or.inr hp4_one
    · exact Or.inl hp5
    · exact Or.inr hp6
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

/-- Helper: support `{0, 2, 3, 6}` of degree `6` forces `P` to be `0, 1`. -/
lemma deg6_0236 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 6)
    (hp1 : P.coeff 1 = 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp6 : P.coeff 6 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hpr0 := reverse_coeff_zero hP
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 6 := by rw [reverse_natDegree_eq hp0, hdeg]
  -- On P.reverse (support {0, 3, 4, 6}): qr_2 = 0, qr_3 = 0, so pr_3 is isolated -> p_3 = 1!
  have hqr2 : Q.reverse.coeff 2 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp2)
  have hqr3 : Q.reverse.coeff 3 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp3)
  have hpr3_one : P.reverse.coeff 3 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp3)
      fun j hj1 hj3 => by
        interval_cases j
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp4]
        · rw [hqr2, mul_zero]
        · rw [hqr3, mul_zero]
  have hp3_one : P.coeff 3 = 1 := by
    rwa [reverse_coeff_eq (by omega), hdeg] at hpr3_one
  have hq1 : Q.coeff 1 = 0 := q_zero_of_p_one hp hq hq0 hR hp3_one (by omega) (by omega) hp2
  have hq3 : Q.coeff 3 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp3)
  have hq4 : Q.coeff 4 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp2)
  have hq2_lt : Q.coeff 2 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp2
  have hq2 : Q.coeff 2 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp4 (by omega) (by omega) hp2 hq2_lt
      fun j hj1 hj4 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · exact absurd rfl hjne
        · rw [hq3, mul_zero]
        · rw [hq4, mul_zero]
  have hp2_one : P.coeff 2 = 1 :=
    p_eq_one_of_isolated hq0 hR hp2 fun j hj1 hj2 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
  intro n
  by_cases hn : n ≤ 6
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inl hp1
    · exact Or.inr hp2_one
    · exact Or.inr hp3_one
    · exact Or.inl hp4
    · exact Or.inl hp5
    · exact Or.inr hp6
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

/-- Helper: support `{0, 1, 2, 4, 6}` of degree `6` forces `P` to be `0, 1`. -/
lemma deg6_01246 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 6)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 = 0)
    (hp4 : P.coeff 4 ≠ 0) (hp5 : P.coeff 5 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp6 : P.coeff 6 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hpr0 := reverse_coeff_zero hP
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 6 := by rw [reverse_natDegree_eq hp0, hdeg]
  -- On P.reverse (support {0, 2, 4, 5, 6}): qr_1 = qr_2 = qr_4 = 0, so pr_2 = 1 (p_4 = 1) and pr_4 = 1 (p_2 = 1)
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hqr2 : Q.reverse.coeff 2 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp2)
  have hqr4 : Q.reverse.coeff 4 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp4)
  have hpr2_one : P.reverse.coeff 2 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp4)
      fun j hj1 hj2 => by interval_cases j; rw [hqr1, mul_zero]; rw [hqr2, mul_zero]
  have hp4_one : P.coeff 4 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr2_one
  have hpr4_one : P.reverse.coeff 4 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp2)
      fun j hj1 hj4 => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [hqr2, mul_zero]
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp5]
        · rw [hqr4, mul_zero]
  have hp2_one : P.coeff 2 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr4_one
  have hq1 : Q.coeff 1 = 0 := q_zero_of_p_one hp hq hq0 hR hp2_one (by omega) (by omega) hp1
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by
      have : j = 1 := by omega
      subst this; rw [hq1, mul_zero]
  intro n
  by_cases hn : n ≤ 6
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inr hp2_one
    · exact Or.inl hp3
    · exact Or.inr hp4_one
    · exact Or.inl hp5
    · exact Or.inr hp6
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

/-- Helper: support `{0, 1, 2, 5, 6}` of degree `6` forces `P` to be `0, 1`. -/
lemma deg6_01256 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 6)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 = 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 ≠ 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp6 : P.coeff 6 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq1 : Q.coeff 1 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp5)
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by
      have : j = 1 := by omega
      subst this; rw [hq1, mul_zero]
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hpr0 := reverse_coeff_zero hP
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 6 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hpr1_one : P.reverse.coeff 1 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5)
      fun j hj1 hj2 => by rw [show j = 1 by omega, hqr1, mul_zero]
  have hp5_one : P.coeff 5 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr1_one
  have hq3 : Q.coeff 3 = 0 := q_zero_of_p_one hp hq hq0 hR hp5_one (by omega) (by omega) hp2
  have hq2_lt : Q.coeff 2 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp2
  have hq2 : Q.coeff 2 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp3 (by omega) (by omega) hp1 hq2_lt
      fun j hj1 hj3 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · exact absurd rfl hjne
        · rw [hq3, mul_zero]
  have hp2_one : P.coeff 2 = 1 :=
    p_eq_one_of_isolated hq0 hR hp2 fun j hj1 hj2 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
  intro n
  by_cases hn : n ≤ 6
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inr hp2_one
    · exact Or.inl hp3
    · exact Or.inl hp4
    · exact Or.inr hp5_one
    · exact Or.inr hp6
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

/-- **Complete Degree 6 Theorem:** every normalized factor of degree `6` with at least `4` nonzero
coefficients is a `0, 1` polynomial. -/
lemma zero_one_of_deg_six {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 6) (hcard : 4 ≤ P.support.card) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  by_cases h6 : 6 ≤ P.support.card
  · exact zero_one_of_one_zero hP hQ hp hq hp0 hq0 hR (by omega)
  · have hp6 : P.coeff 6 ≠ 0 := by rw [← hdeg, hP.coeff_natDegree]; exact one_ne_zero
    have hp0nz : P.coeff 0 ≠ 0 := by rw [hp0]; exact one_ne_zero
    by_cases hsym : (P.coeff 1 = 0 ↔ P.coeff 5 = 0) ∧ (P.coeff 2 = 0 ↔ P.coeff 4 = 0)
    · exact zero_one_of_symmetric_support hP hQ hp hq hp0 hq0 hR fun k hk hknz => by
        rw [hdeg] at hk ⊢
        interval_cases k
        · exact hp6
        · exact fun h => hknz (hsym.1.mpr h)
        · exact fun h => hknz (hsym.2.mpr h)
        · exact hknz
        · exact fun h => hknz (hsym.2.mp h)
        · exact fun h => hknz (hsym.1.mp h)
        · exact hp0nz
    · have hcs := card_support_eq_sum hdeg
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp0nz, hp6, ↓reduceIte, zero_add] at hcs
      by_cases h1 : P.coeff 1 = 0 <;> by_cases h2 : P.coeff 2 = 0 <;>
        by_cases h3 : P.coeff 3 = 0 <;> by_cases h4 : P.coeff 4 = 0 <;> by_cases h5 : P.coeff 5 = 0
      all_goals
        try (simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hcs; omega)
      all_goals
        try (
          exfalso
          apply hsym
          constructor
          · constructor <;> intro h <;> first | assumption | contradiction
          · constructor <;> intro h <;> first | assumption | contradiction)
      -- Remaining 16 non-palindromic cases with 2 or 3 zeros in {1..5}:
      -- 1. Z = {1, 2, 3} (S = {0, 4, 5, 6}) -> reverse top-zero-run k = 3
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 6 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_top_zero_run (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (k := 3) (by omega)
          (fun i hi => by rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> first | exact hp6 | assumption)
          (fun i hi1 hi2 => by rw [hd] at hi1 hi2; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> assumption)
      -- 2. Z = {1, 2, 4} (S = {0, 3, 5, 6}) -> reverse of {0, 1, 3, 6}
      · apply bin_of_reverse_bin hP hp0
        exact deg6_0136 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 3. Z = {1, 2, 5} (S = {0, 3, 4, 6}) -> reverse of {0, 2, 3, 6}
      · apply bin_of_reverse_bin hP hp0
        exact deg6_0236 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 4. Z = {1, 2} (S = {0, 3, 4, 5, 6}) -> reverse top-zero-run k = 2
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 6 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_top_zero_run (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (k := 2) (by omega)
          (fun i hi => by rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> first | exact hp6 | assumption)
          (fun i hi1 hi2 => by rw [hd] at hi1 hi2; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> assumption)
      -- 5. Z = {1, 3, 4} (S = {0, 2, 5, 6}) -> reverse of {0, 1, 4, 6}
      · apply bin_of_reverse_bin hP hp0
        exact deg6_0146 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 6. Z = {1, 3} (S = {0, 2, 4, 5, 6}) -> reverse of {0, 1, 2, 4, 6}
      · apply bin_of_reverse_bin hP hp0
        exact deg6_01246 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 7. Z = {1, 4, 5} (S = {0, 2, 3, 6})
      · exact deg6_0236 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5
      -- 8. Z = {1, 4} (S = {0, 2, 3, 5, 6}) -> reverse has Z = {2, 5}, two-zero half-split!
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 6 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_two_zeros_half_split (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (z1 := 2) (z2 := 5)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
          (fun i hi hi1 hi2 => by
            rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]
            interval_cases i <;> first | exact hp6 | exact hp0nz | assumption | omega)
      -- 9. Z = {2, 3, 5} (S = {0, 1, 4, 6})
      · exact deg6_0146 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5
      -- 10. Z = {2, 3} (S = {0, 1, 4, 5, 6}) -> reverse of {0, 1, 2, 5, 6}
      · apply bin_of_reverse_bin hP hp0
        exact deg6_01256 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 11. Z = {2, 4, 5} (S = {0, 1, 3, 6})
      · exact deg6_0136 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5
      -- 12. Z = {2, 5} (S = {0, 1, 3, 4, 6}) -> two-zero half-split!
      · exact zero_one_of_two_zeros_half_split hP hQ hp hq hp0 hq0 hR (z1 := 2) (z2 := 5)
          (by omega) (by omega) (by omega) (by omega) (by omega) h2 h5
          (fun i hi hi1 hi2 => by
            rw [hdeg] at hi; interval_cases i <;> first | exact hp6 | exact hp0nz | assumption | omega)
      -- 13. Z = {3, 4, 5} (S = {0, 1, 2, 6}) -> top-zero-run k = 3
      · exact zero_one_of_top_zero_run hP hQ hp hq hp0 hq0 hR (k := 3) (by omega)
          (fun i hi => by rw [hdeg] at hi; interval_cases i <;> first | exact hp0nz | assumption)
          (fun i hi1 hi2 => by rw [hdeg] at hi1 hi2; interval_cases i <;> assumption)
      -- 14. Z = {3, 4} (S = {0, 1, 2, 5, 6})
      · exact deg6_01256 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5
      -- 15. Z = {3, 5} (S = {0, 1, 2, 4, 6})
      · exact deg6_01246 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5
      -- 16. Z = {4, 5} (S = {0, 1, 2, 3, 6}) -> top-zero-run k = 2
      · exact zero_one_of_top_zero_run hP hQ hp hq hp0 hq0 hR (k := 2) (by omega)
          (fun i hi => by rw [hdeg] at hi; interval_cases i <;> first | exact hp0nz | assumption)
          (fun i hi1 hi2 => by rw [hdeg] at hi1 hi2; interval_cases i <;> assumption)

-- ## Section 5: Complete elimination of degree 7 with at least 5 nonzero terms

lemma deg7_01247 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 = 0)
    (hp4 : P.coeff 4 ≠ 0) (hp5 : P.coeff 5 = 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq3 : Q.coeff 3 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp4)
  have hq5 : Q.coeff 5 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp2)
  obtain ⟨hp1_one, hp2_one, hq1, hq2⟩ := two_step_contraction hQ hp hq hp0 hq0 hR hp1 hp2 hp3 hq3
  have hq4_lt : Q.coeff 4 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp4
  have hq4 : Q.coeff 4 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp5 (by omega) (by omega) hp1 hq4_lt
      fun j hj1 hj5 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · rw [hq2, mul_zero]
        · rw [hq3, mul_zero]
        · exact absurd rfl hjne
        · rw [hq5, mul_zero]
  have hp4_one : P.coeff 4 = 1 :=
    p_eq_one_of_isolated hq0 hR hp4 fun j hj1 hj4 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
      · rw [hq4, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inr hp2_one
    · exact Or.inl hp3
    · exact Or.inr hp4_one
    · exact Or.inl hp5
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_01257 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 = 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 ≠ 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hpr0 := reverse_coeff_zero hP
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hqr2 : Q.reverse.coeff 2 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp2)
  have hqr5 : Q.reverse.coeff 5 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp5)
  have hpr2_one : P.reverse.coeff 2 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5)
      fun j hj1 hj2 => by interval_cases j; rw [hqr1, mul_zero]; rw [hqr2, mul_zero]
  have hp5_one : P.coeff 5 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr2_one
  have hqr3_lt : Q.reverse.coeff 3 < 1 :=
    q_lt_one_of_p_one_add hpr hqr hqr0 hRr hpr2_one (by omega)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp2)
  have hqr3 : Q.reverse.coeff 3 = 0 :=
    q_zero_of_single_term_lt_one hPr hQr hpr hqr hRr (z := 3)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp4) (by omega) (by omega)
      (by simp [hpr0]) hqr3_lt
      fun j hj1 hj3 hjne => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [hqr2, mul_zero]
        · exact absurd rfl hjne
  have hqr4_lt : Q.reverse.coeff 4 < 1 :=
    q_lt_one_of_p_one_add hpr hqr hqr0 hRr hpr2_one (by omega)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hqr4 : Q.reverse.coeff 4 = 0 :=
    q_zero_of_single_term_lt_one hPr hQr hpr hqr hRr (z := 4)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp3) (by omega) (by omega)
      (by simp [hpr0]) hqr4_lt
      fun j hj1 hj4 hjne => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [hqr2, mul_zero]
        · rw [hqr3, mul_zero]
        · exact absurd rfl hjne
  have hpr5_one : P.reverse.coeff 5 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp2)
      fun j hj1 hj5 => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [hqr2, mul_zero]
        · rw [hqr3, mul_zero]
        · rw [hqr4, mul_zero]
        · rw [hqr5, mul_zero]
  have hp2_one : P.coeff 2 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr5_one
  have hq1 : Q.coeff 1 = 0 := q_zero_of_p_one hp hq hq0 hR hp2_one (by omega) (by omega) hp1
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inr hp2_one
    · exact Or.inl hp3
    · exact Or.inl hp4
    · exact Or.inr hp5_one
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_01267 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 = 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 = 0) (hp6 : P.coeff 6 ≠ 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq1 : Q.coeff 1 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp6)
  have hq5 : Q.coeff 5 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp2)
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hpr0 := reverse_coeff_zero hP
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hpr1_one : P.reverse.coeff 1 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp6)
      fun j hj1 hj2 => by rw [show j = 1 by omega, hqr1, mul_zero]
  have hp6_one : P.coeff 6 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr1_one
  have hq4 : Q.coeff 4 = 0 := q_zero_of_p_one hp hq hq0 hR hp6_one (by omega) (by omega) hp2
  have hdich := single_term_dichotomy hP hQ hp hq hR hp5 (w := 3) (by omega) (by omega) hp2
    fun j hj1 hj5 hjne => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [show (5 : ℕ) - 2 = 3 by rfl, hp3, zero_mul]
      · exact absurd rfl hjne
      · rw [hq4, mul_zero]
      · rw [hq5, mul_zero]
  have hp2_one : P.coeff 2 = 1 := by
    rcases hdich with hq3 | ⟨_, h2one⟩
    · have hq2_lt : Q.coeff 2 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp2
      have hq2 : Q.coeff 2 = 0 :=
        q_zero_of_single_term_lt_one hP hQ hp hq hR hp3 (by omega) (by omega) hp1 hq2_lt
          fun j hj1 hj3 hjne => by
            interval_cases j
            · rw [hq1, mul_zero]
            · exact absurd rfl hjne
            · rw [hq3, mul_zero]
      exact p_eq_one_of_isolated hq0 hR hp2 fun j hj1 hj2 => by
        interval_cases j
        · rw [hq1, mul_zero]
        · rw [hq2, mul_zero]
    · exact h2one
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inr hp2_one
    · exact Or.inl hp3
    · exact Or.inl hp4
    · exact Or.inl hp5
    · exact Or.inr hp6_one
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_01347 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 = 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 ≠ 0) (hp5 : P.coeff 5 = 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hqr3 : Q.reverse.coeff 3 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp3)
  have hqr4 : Q.reverse.coeff 4 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp4)
  have hpr3_one : P.reverse.coeff 3 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp4)
      fun j hj1 hj3 => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp6]
        · rw [hqr3, mul_zero]
  have hp4_one : P.coeff 4 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr3_one
  have hpr4_one : P.reverse.coeff 4 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp3)
      fun j hj1 hj4 => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp5]
        · rw [hqr3, mul_zero]
        · rw [hqr4, mul_zero]
  have hp3_one : P.coeff 3 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr4_one
  have hq1 : Q.coeff 1 = 0 := q_zero_of_p_one hp hq hq0 hR hp4_one (by omega) (by omega) hp3
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inl hp2
    · exact Or.inr hp3_one
    · exact Or.inr hp4_one
    · exact Or.inl hp5
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_01357 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 = 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 ≠ 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq2 : Q.coeff 2 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp5)
  have hq4 : Q.coeff 4 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp3)
  have hq6 : Q.coeff 6 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp1)
  have hq1_lt : Q.coeff 1 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp1
  have hq1 : Q.coeff 1 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp2 (by omega) (by omega) hp1 hq1_lt
      fun j hj1 hj2 hjne => by interval_cases j; exact absurd rfl hjne; rw [hq2, mul_zero]
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  have hq3_lt : Q.coeff 3 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp3
  have hq3 : Q.coeff 3 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp4 (by omega) (by omega) hp1 hq3_lt
      fun j hj1 hj4 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · rw [hq2, mul_zero]
        · exact absurd rfl hjne
        · rw [hq4, mul_zero]
  have hp3_one : P.coeff 3 = 1 :=
    p_eq_one_of_isolated hq0 hR hp3 fun j hj1 hj3 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
  have hq5_lt : Q.coeff 5 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp5
  have hq5 : Q.coeff 5 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp6 (by omega) (by omega) hp1 hq5_lt
      fun j hj1 hj6 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · rw [hq2, mul_zero]
        · rw [hq3, mul_zero]
        · rw [hq4, mul_zero]
        · exact absurd rfl hjne
        · rw [hq6, mul_zero]
  have hp5_one : P.coeff 5 = 1 :=
    p_eq_one_of_isolated hq0 hR hp5 fun j hj1 hj5 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
      · rw [hq4, mul_zero]
      · rw [hq5, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inl hp2
    · exact Or.inr hp3_one
    · exact Or.inl hp4
    · exact Or.inr hp5_one
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_01367 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 = 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 = 0) (hp6 : P.coeff 6 ≠ 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq1 : Q.coeff 1 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp6)
  have hq4 : Q.coeff 4 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp3)
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  have hPr := reverse_monic hp0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hpr1_one : P.reverse.coeff 1 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp6)
      fun j hj1 hj2 => by rw [show j = 1 by omega, hqr1, mul_zero]
  have hp6_one : P.coeff 6 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr1_one
  have hq2_lt : Q.coeff 2 < 1 := q_lt_one_of_p_one_add hp hq hq0 hR hp1_one (by omega) hp3
  have hq2 : Q.coeff 2 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp2 (by omega) (by omega)
      (by simp [hp0]) hq2_lt
      fun j hj1 hj2 hjne => by interval_cases j; rw [hq1, mul_zero]; exact absurd rfl hjne
  have hq3_lt : Q.coeff 3 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp3
  have hq3 : Q.coeff 3 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp4 (by omega) (by omega) hp1 hq3_lt
      fun j hj1 hj4 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · rw [hq2, mul_zero]
        · exact absurd rfl hjne
        · rw [hq4, mul_zero]
  have hp3_one : P.coeff 3 = 1 :=
    p_eq_one_of_isolated hq0 hR hp3 fun j hj1 hj3 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inl hp2
    · exact Or.inr hp3_one
    · exact Or.inl hp4
    · exact Or.inl hp5
    · exact Or.inr hp6_one
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_01457 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 = 0) (hp3 : P.coeff 3 = 0)
    (hp4 : P.coeff 4 ≠ 0) (hp5 : P.coeff 5 ≠ 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq2 : Q.coeff 2 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp5)
  have hq1_lt : Q.coeff 1 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp1
  have hq1 : Q.coeff 1 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp2 (by omega) (by omega) hp1 hq1_lt
      fun j hj1 hj2 hjne => by interval_cases j; exact absurd rfl hjne; rw [hq2, mul_zero]
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  have hPr := reverse_monic hp0
  have hQr := reverse_monic hq0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hpr0 := reverse_coeff_zero hP
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hqr4 : Q.reverse.coeff 4 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp4)
  have hqr5 : Q.reverse.coeff 5 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp5)
  have hqr2_lt : Q.reverse.coeff 2 < 1 :=
    q_lt_one_of_p_pos hpr hqr hpr0 hqr0 hRr (by omega)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5)
  have hqr2 : Q.reverse.coeff 2 = 0 :=
    q_zero_of_single_term_lt_one hPr hQr hpr hqr hRr (z := 4)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp3) (by omega) (by omega)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5) hqr2_lt
      fun j hj1 hj4 hjne => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · exact absurd rfl hjne
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp6]
        · rw [hqr4, mul_zero]
  have hpr2_one : P.reverse.coeff 2 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5)
      fun j hj1 hj2 => by interval_cases j; rw [hqr1, mul_zero]; rw [hqr2, mul_zero]
  have hp5_one : P.coeff 5 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr2_one
  have hqr3_lt : Q.reverse.coeff 3 < 1 :=
    q_lt_one_of_p_pos hpr hqr hpr0 hqr0 hRr (by omega)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp4)
  have hqr3 : Q.reverse.coeff 3 = 0 :=
    q_zero_of_single_term_lt_one hPr hQr hpr hqr hRr (z := 5)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp2) (by omega) (by omega)
      (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5) hqr3_lt
      fun j hj1 hj5 hjne => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [hqr2, mul_zero]
        · exact absurd rfl hjne
        · rw [hqr4, mul_zero]
        · rw [hqr5, mul_zero]
  have hpr3_one : P.reverse.coeff 3 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp4)
      fun j hj1 hj3 => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [hqr2, mul_zero]
        · rw [hqr3, mul_zero]
  have hp4_one : P.coeff 4 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr3_one
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inl hp2
    · exact Or.inl hp3
    · exact Or.inr hp4_one
    · exact Or.inr hp5_one
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_02347 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 = 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 ≠ 0) (hp5 : P.coeff 5 = 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hPr := reverse_monic hp0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr2 : Q.reverse.coeff 2 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp2)
  have hqr3 : Q.reverse.coeff 3 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp3)
  have hpr3_one : P.reverse.coeff 3 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp4)
      fun j hj1 hj3 => by
        interval_cases j
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp5]
        · rw [hqr2, mul_zero]
        · rw [hqr3, mul_zero]
  have hp4_one : P.coeff 4 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr3_one
  have hq1 : Q.coeff 1 = 0 := q_zero_of_p_one hp hq hq0 hR hp4_one (by omega) (by omega) hp3
  have hq2 : Q.coeff 2 = 0 := q_zero_of_p_one hp hq hq0 hR hp4_one (by omega) (by omega) hp2
  have hq3 : Q.coeff 3 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp4)
  have hp2_one : P.coeff 2 = 1 :=
    p_eq_one_of_isolated hq0 hR hp2 fun j hj1 hj2 => by
      interval_cases j; rw [hq1, mul_zero]; rw [hq2, mul_zero]
  have hp3_one : P.coeff 3 = 1 :=
    p_eq_one_of_isolated hq0 hR hp3 fun j hj1 hj3 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inl hp1
    · exact Or.inr hp2_one
    · exact Or.inr hp3_one
    · exact Or.inr hp4_one
    · exact Or.inl hp5
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_02357 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 = 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 ≠ 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq2 : Q.coeff 2 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp5)
  have hp2_one : P.coeff 2 = 1 :=
    p_eq_one_of_isolated hq0 hR hp2 fun j hj1 hj2 => by
      interval_cases j
      · simp [hp1]
      · rw [hq2, mul_zero]
  have hPr := reverse_monic hp0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr2 : Q.reverse.coeff 2 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp2)
  have hpr2_one : P.reverse.coeff 2 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5)
      fun j hj1 hj2 => by
        interval_cases j
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp6]
        · rw [hqr2, mul_zero]
  have hp5_one : P.coeff 5 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr2_one
  have hq1_lt : Q.coeff 1 < 1 := q_lt_one_of_p_one_add hp hq hq0 hR hp2_one (by omega) hp3
  have hq1 : Q.coeff 1 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp1 (by omega) (by omega)
      (by simp [hp0]) hq1_lt
      fun j hj1 hj2 hjne => by omega
  have hq3 : Q.coeff 3 = 0 := q_zero_of_p_one hp hq hq0 hR hp5_one (by omega) (by omega) hp2
  have hp3_one : P.coeff 3 = 1 :=
    p_eq_one_of_isolated hq0 hR hp3 fun j hj1 hj3 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inl hp1
    · exact Or.inr hp2_one
    · exact Or.inr hp3_one
    · exact Or.inl hp4
    · exact Or.inr hp5_one
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_012357 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 ≠ 0) (hp6 : P.coeff 6 = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hPr := reverse_monic hp0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hqr2 : Q.reverse.coeff 2 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp2)
  have hqr3 : Q.reverse.coeff 3 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp3)
  have hqr5 : Q.reverse.coeff 5 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp5)
  have hpr2_one : P.reverse.coeff 2 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp5)
      fun j hj1 hj2 => by interval_cases j; rw [hqr1, mul_zero]; rw [hqr2, mul_zero]
  have hp5_one : P.coeff 5 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr2_one
  have hpr5_one : P.reverse.coeff 5 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp2)
      fun j hj1 hj5 => by
        interval_cases j
        · rw [hqr1, mul_zero]
        · rw [hqr2, mul_zero]
        · rw [hqr3, mul_zero]
        · rw [reverse_coeff_eq (by omega), hdeg]; simp [hp6]
        · rw [hqr5, mul_zero]
  have hp2_one : P.coeff 2 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr5_one
  have hq1 : Q.coeff 1 = 0 := q_zero_of_p_one hp hq hq0 hR hp2_one (by omega) (by omega) hp1
  have hq2 : Q.coeff 2 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp5)
  have hq3 : Q.coeff 3 = 0 := q_zero_of_p_one hp hq hq0 hR hp5_one (by omega) (by omega) hp2
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  have hp3_one : P.coeff 3 = 1 :=
    p_eq_one_of_isolated hq0 hR hp3 fun j hj1 hj3 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inr hp2_one
    · exact Or.inr hp3_one
    · exact Or.inl hp4
    · exact Or.inr hp5_one
    · exact Or.inl hp6
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

lemma deg7_012367 {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7)
    (hp1 : P.coeff 1 ≠ 0) (hp2 : P.coeff 2 ≠ 0) (hp3 : P.coeff 3 ≠ 0)
    (hp4 : P.coeff 4 = 0) (hp5 : P.coeff 5 = 0) (hp6 : P.coeff 6 ≠ 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hp7 : P.coeff 7 = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
  have hq1 : Q.coeff 1 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp6)
  have hq4 : Q.coeff 4 = 0 := q_zero_of_top hP hp hq hq0 hR (by omega) (by omega) (by rw [hdeg]; exact hp3)
  have hp1_one : P.coeff 1 = 1 :=
    p_eq_one_of_isolated hq0 hR hp1 fun j hj1 hj2 => by rw [show j = 1 by omega, hq1, mul_zero]
  have hPr := reverse_monic hp0
  have hpr := reverse_nonneg hp
  have hqr := reverse_nonneg hq
  have hqr0 := reverse_coeff_zero hQ
  have hRr := reverse_mul_bin hP hQ hR
  have hdrev : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
  have hqr1 : Q.reverse.coeff 1 = 0 :=
    q_zero_of_top hPr hpr hqr hqr0 hRr (by omega) (by omega)
      (by rw [hdrev, reverse_coeff_eq (by omega), hdeg]; exact hp1)
  have hpr1_one : P.reverse.coeff 1 = 1 :=
    p_eq_one_of_isolated hqr0 hRr (by rw [reverse_coeff_eq (by omega), hdeg]; exact hp6)
      fun j hj1 hj2 => by rw [show j = 1 by omega, hqr1, mul_zero]
  have hp6_one : P.coeff 6 = 1 := by rwa [reverse_coeff_eq (by omega), hdeg] at hpr1_one
  have hq3 : Q.coeff 3 = 0 := q_zero_of_p_one hp hq hq0 hR hp6_one (by omega) (by omega) hp3
  have hq2_lt : Q.coeff 2 < 1 := q_lt_one_of_p_pos hp hq hp0 hq0 hR (by omega) hp2
  have hq2 : Q.coeff 2 = 0 :=
    q_zero_of_single_term_lt_one hP hQ hp hq hR hp4 (by omega) (by omega) hp2 hq2_lt
      fun j hj1 hj4 hjne => by
        interval_cases j
        · rw [hq1, mul_zero]
        · exact absurd rfl hjne
        · rw [hq3, mul_zero]
        · rw [hq4, mul_zero]
  have hp2_one : P.coeff 2 = 1 :=
    p_eq_one_of_isolated hq0 hR hp2 fun j hj1 hj2 => by
      interval_cases j; rw [hq1, mul_zero]; rw [hq2, mul_zero]
  have hp3_one : P.coeff 3 = 1 :=
    p_eq_one_of_isolated hq0 hR hp3 fun j hj1 hj3 => by
      interval_cases j
      · rw [hq1, mul_zero]
      · rw [hq2, mul_zero]
      · rw [hq3, mul_zero]
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n
    · exact Or.inr hp0
    · exact Or.inr hp1_one
    · exact Or.inr hp2_one
    · exact Or.inr hp3_one
    · exact Or.inl hp4
    · exact Or.inl hp5
    · exact Or.inr hp6_one
    · exact Or.inr hp7
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))

/-- **Complete Degree 7 Theorem (`≥ 5` terms):** every normalized factor of degree `7` with at least
`5` nonzero coefficients is a `0, 1` polynomial. -/
lemma zero_one_of_deg_seven_card_ge_five {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hdeg : P.natDegree = 7) (hcard : 5 ≤ P.support.card) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  by_cases h7 : 7 ≤ P.support.card
  · exact zero_one_of_one_zero hP hQ hp hq hp0 hq0 hR (by omega)
  · have hp7 : P.coeff 7 ≠ 0 := by rw [← hdeg, hP.coeff_natDegree]; exact one_ne_zero
    have hp0nz : P.coeff 0 ≠ 0 := by rw [hp0]; exact one_ne_zero
    by_cases hsym : (P.coeff 1 = 0 ↔ P.coeff 6 = 0) ∧ (P.coeff 2 = 0 ↔ P.coeff 5 = 0) ∧
        (P.coeff 3 = 0 ↔ P.coeff 4 = 0)
    · exact zero_one_of_symmetric_support hP hQ hp hq hp0 hq0 hR fun k hk hknz => by
        rw [hdeg] at hk ⊢
        interval_cases k
        · exact hp7
        · exact fun h => hknz (hsym.1.mpr h)
        · exact fun h => hknz (hsym.2.1.mpr h)
        · exact fun h => hknz (hsym.2.2.mpr h)
        · exact fun h => hknz (hsym.2.2.mp h)
        · exact fun h => hknz (hsym.2.1.mp h)
        · exact fun h => hknz (hsym.1.mp h)
        · exact hp0nz
    · have hcs := card_support_eq_sum hdeg
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp0nz, hp7, ↓reduceIte, zero_add] at hcs
      by_cases h1 : P.coeff 1 = 0 <;> by_cases h2 : P.coeff 2 = 0 <;>
        by_cases h3 : P.coeff 3 = 0 <;> by_cases h4 : P.coeff 4 = 0 <;>
        by_cases h5 : P.coeff 5 = 0 <;> by_cases h6 : P.coeff 6 = 0
      all_goals
        try (simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at hcs; omega)
      all_goals
        try (
          exfalso
          apply hsym
          refine ⟨?_, ?_, ?_⟩
          · constructor <;> intro h <;> first | assumption | contradiction
          · constructor <;> intro h <;> first | assumption | contradiction
          · constructor <;> intro h <;> first | assumption | contradiction)
      -- 1. Z=[1,2,3] -> rev top_zero_run k=3
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_top_zero_run (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (k := 3) (by omega)
          (fun i hi => by rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> first | exact hp7 | assumption)
          (fun i hi1 hi2 => by rw [hd] at hi1 hi2; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> assumption)
      -- 2. Z=[1,2,4] -> rev deg7_01247
      · apply bin_of_reverse_bin hP hp0
        exact deg7_01247 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 3. Z=[1,2,5] -> rev deg7_01347
      · apply bin_of_reverse_bin hP hp0
        exact deg7_01347 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 4. Z=[1,2,6] -> rev deg7_02347
      · apply bin_of_reverse_bin hP hp0
        exact deg7_02347 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 5. Z=[1,2] -> rev top_zero_run k=2
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_top_zero_run (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (k := 2) (by omega)
          (fun i hi => by rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> first | exact hp7 | assumption)
          (fun i hi1 hi2 => by rw [hd] at hi1 hi2; rw [reverse_coeff_eq (by omega), hdeg]; interval_cases i <;> assumption)
      -- 6. Z=[1,3,4] -> rev deg7_01257
      · apply bin_of_reverse_bin hP hp0
        exact deg7_01257 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 7. Z=[1,3,5] -> rev deg7_01357
      · apply bin_of_reverse_bin hP hp0
        exact deg7_01357 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 8. Z=[1,3,6] -> rev deg7_02357
      · apply bin_of_reverse_bin hP hp0
        exact deg7_02357 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 9. Z=[1,3] -> rev deg7_012357
      · apply bin_of_reverse_bin hP hp0
        exact deg7_012357 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 10. Z=[1,4,5] -> rev deg7_01457
      · apply bin_of_reverse_bin hP hp0
        exact deg7_01457 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 11. Z=[1,4,6] -> deg7_02357
      · exact deg7_02357 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 12. Z=[1,4] -> rev two_zeros_half_split [3, 6]
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_two_zeros_half_split (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (z1 := 3) (z2 := 6)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
          (fun i hi hi1 hi2 => by
            rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]
            interval_cases i <;> first | exact hp7 | exact hp0nz | assumption | omega)
      -- 13. Z=[1,5,6] -> deg7_02347
      · exact deg7_02347 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 14. Z=[1,5] -> rev two_zeros_half_split [2, 6]
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_two_zeros_half_split (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (z1 := 2) (z2 := 6)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
          (fun i hi hi1 hi2 => by
            rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]
            interval_cases i <;> first | exact hp7 | exact hp0nz | assumption | omega)
      -- 15. Z=[2,3,4] -> rev deg7_01267
      · apply bin_of_reverse_bin hP hp0
        exact deg7_01267 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 16. Z=[2,3,5] -> rev deg7_01367
      · apply bin_of_reverse_bin hP hp0
        exact deg7_01367 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 17. Z=[2,3,6] -> deg7_01457
      · exact deg7_01457 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 18. Z=[2,3] -> rev deg7_012367
      · apply bin_of_reverse_bin hP hp0
        exact deg7_012367 (reverse_monic hp0) (reverse_monic hq0) (reverse_nonneg hp) (reverse_nonneg hq)
          (reverse_coeff_zero hP) (reverse_coeff_zero hQ) (reverse_mul_bin hP hQ hR)
          (by rw [reverse_natDegree_eq hp0, hdeg])
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h6)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h5)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h3)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h1)
      -- 19. Z=[2,4,5] -> deg7_01367
      · exact deg7_01367 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 20. Z=[2,4,6] -> deg7_01357
      · exact deg7_01357 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 21. Z=[2,4] -> rev two_zeros_half_split [3, 5]
      · apply bin_of_reverse_bin hP hp0
        have hd : P.reverse.natDegree = 7 := by rw [reverse_natDegree_eq hp0, hdeg]
        exact zero_one_of_two_zeros_half_split (reverse_monic hp0) (reverse_monic hq0)
          (reverse_nonneg hp) (reverse_nonneg hq) (reverse_coeff_zero hP) (reverse_coeff_zero hQ)
          (reverse_mul_bin hP hQ hR) (z1 := 3) (z2 := 5)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h4)
          (by rw [reverse_coeff_eq (by omega), hdeg]; exact h2)
          (fun i hi hi1 hi2 => by
            rw [hd] at hi; rw [reverse_coeff_eq (by omega), hdeg]
            interval_cases i <;> first | exact hp7 | exact hp0nz | assumption | omega)
      -- 22. Z=[2,5,6] -> deg7_01347
      · exact deg7_01347 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 23. Z=[2,6] -> two_zeros_half_split [2, 6]
      · exact zero_one_of_two_zeros_half_split hP hQ hp hq hp0 hq0 hR (z1 := 2) (z2 := 6)
          (by omega) (by omega) (by omega) (by omega) (by omega) h2 h6
          (fun i hi hi1 hi2 => by
            rw [hdeg] at hi; interval_cases i <;> first | exact hp7 | exact hp0nz | assumption | omega)
      -- 24. Z=[3,4,5] -> deg7_01267
      · exact deg7_01267 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 25. Z=[3,4,6] -> deg7_01257
      · exact deg7_01257 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 26. Z=[3,5,6] -> deg7_01247
      · exact deg7_01247 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 27. Z=[3,5] -> two_zeros_half_split [3, 5]
      · exact zero_one_of_two_zeros_half_split hP hQ hp hq hp0 hq0 hR (z1 := 3) (z2 := 5)
          (by omega) (by omega) (by omega) (by omega) (by omega) h3 h5
          (fun i hi hi1 hi2 => by
            rw [hdeg] at hi; interval_cases i <;> first | exact hp7 | exact hp0nz | assumption | omega)
      -- 28. Z=[3,6] -> two_zeros_half_split [3, 6]
      · exact zero_one_of_two_zeros_half_split hP hQ hp hq hp0 hq0 hR (z1 := 3) (z2 := 6)
          (by omega) (by omega) (by omega) (by omega) (by omega) h3 h6
          (fun i hi hi1 hi2 => by
            rw [hdeg] at hi; interval_cases i <;> first | exact hp7 | exact hp0nz | assumption | omega)
      -- 29. Z=[4,5,6] -> top_zero_run k=3
      · exact zero_one_of_top_zero_run hP hQ hp hq hp0 hq0 hR (k := 3) (by omega)
          (fun i hi => by rw [hdeg] at hi; interval_cases i <;> first | exact hp0nz | assumption)
          (fun i hi1 hi2 => by rw [hdeg] at hi1 hi2; interval_cases i <;> assumption)
      -- 30. Z=[4,5] -> deg7_012367
      · exact deg7_012367 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 31. Z=[4,6] -> deg7_012357
      · exact deg7_012357 hP hQ hp hq hp0 hq0 hR hdeg h1 h2 h3 h4 h5 h6
      -- 32. Z=[5,6] -> top_zero_run k=2
      · exact zero_one_of_top_zero_run hP hQ hp hq hp0 hq0 hR (k := 2) (by omega)
          (fun i hi => by rw [hdeg] at hi; interval_cases i <;> first | exact hp0nz | assumption)
          (fun i hi1 hi2 => by rw [hdeg] at hi1 hi2; interval_cases i <;> assumption)

-- ## Section 6: Reduction hypotheses and main theorem

/-- Tetranomial core: at least one factor has exactly `4` nonzero coefficients, with both degrees
strictly greater than `6` and each factor having at least two zero coefficients below its degree. -/
def H1 : Prop :=
  ∀ (P Q : ℝ[X]), 6 < P.natDegree → 6 < Q.natDegree →
    P.support.card < P.natDegree → Q.support.card < Q.natDegree →
    P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → IsZeroOne (P * Q) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ P.natDegree ∧ ∀ k, t ≤ k → k < t + l → P.coeff k = 0) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ Q.natDegree ∧ ∀ k, t ≤ k → k < t + l → Q.coeff k = 0) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    (∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0) →
    (∃ k, k ≤ Q.natDegree ∧ Q.coeff k ≠ 0 ∧ Q.coeff (Q.natDegree - k) = 0) →
    4 ≤ P.support.card → 4 ≤ Q.support.card →
    (P.support.card = 4 ∨ Q.support.card = 4) → IsZeroOne P

/-- Five-or-more-term core: both factors have at least `5` nonzero coefficients, degrees strictly
greater than `7`, and at least two zero coefficients below their degrees. -/
def H2 : Prop :=
  ∀ (P Q : ℝ[X]), 7 < P.natDegree → 7 < Q.natDegree →
    P.support.card < P.natDegree → Q.support.card < Q.natDegree →
    P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → IsZeroOne (P * Q) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ P.natDegree ∧ ∀ k, t ≤ k → k < t + l → P.coeff k = 0) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ Q.natDegree ∧ ∀ k, t ≤ k → k < t + l → Q.coeff k = 0) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    (∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0) →
    (∃ k, k ≤ Q.natDegree ∧ Q.coeff k ≠ 0 ∧ Q.coeff (Q.natDegree - k) = 0) →
    5 ≤ P.support.card → 5 ≤ Q.support.card → IsZeroOne P

lemma zero_one_of_deg_le_six {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hasym : ∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0)
    (hcard : 4 ≤ P.support.card) (hle : P.natDegree ≤ 6) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hgt3 := degree_gt_three hasym hcard
  have h456 : P.natDegree = 4 ∨ P.natDegree = 5 ∨ P.natDegree = 6 := by omega
  rcases h456 with h4 | h5 | h6
  · exact zero_one_of_deg_four hP hQ hp hq hp0 hq0 hR h4 hcard
  · exact zero_one_of_deg_five hP hQ hp hq hp0 hq0 hR h5 hcard
  · exact zero_one_of_deg_six hP hQ hp hq hp0 hq0 hR h6 hcard

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1.H2 := by
  intro h1 h2 P Q _hdegP hP hQ hp hq hp0 hq0 hR hZP hZQ hTR hsP hsQ hcP hcQ
  have hRb : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1 := (isZeroOne_iff _).mp hR
  have hRQb : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hRb
  by_cases hleP : P.natDegree ≤ 6
  · exact (isZeroOne_iff _).mpr (zero_one_of_deg_le_six hP hQ hp hq hp0 hq0 hRb hsP hcP hleP)
  by_cases hleQ : Q.natDegree ≤ 6
  · have hQzo := zero_one_of_deg_le_six hQ hP hq hp hq0 hp0 hRQb hsQ hcQ hleQ
    exact (isZeroOne_iff _).mpr (zo_of_zo hq0 hQzo hp hRQb)
  by_cases h1zP : P.natDegree ≤ P.support.card
  · exact (isZeroOne_iff _).mpr (zero_one_of_one_zero hP hQ hp hq hp0 hq0 hRb h1zP)
  by_cases h1zQ : Q.natDegree ≤ Q.support.card
  · have hQzo := zero_one_of_one_zero hQ hP hq hp hq0 hp0 hRQb h1zQ
    exact (isZeroOne_iff _).mpr (zo_of_zo hq0 hQzo hp hRQb)
  by_cases h4 : P.support.card = 4 ∨ Q.support.card = 4
  · exact h1 P Q (by omega) (by omega) (by omega) (by omega) hP hQ hp hq hp0 hq0 hR hZP hZQ hTR hsP hsQ hcP hcQ h4
  · push Not at h4
    have hcP5 : 5 ≤ P.support.card := by omega
    have hcQ5 : 5 ≤ Q.support.card := by omega
    by_cases hP7 : P.natDegree = 7
    · exact (isZeroOne_iff _).mpr (zero_one_of_deg_seven_card_ge_five hP hQ hp hq hp0 hq0 hRb hP7 hcP5)
    by_cases hQ7 : Q.natDegree = 7
    · have hQzo := zero_one_of_deg_seven_card_ge_five hQ hP hq hp hq0 hp0 hRQb hQ7 hcQ5
      exact (isZeroOne_iff _).mpr (zo_of_zo hq0 hQzo hp hRQb)
    exact h2 P Q (by omega) (by omega) (by omega) (by omega) hP hQ hp hq hp0 hq0 hR hZP hZQ hTR hsP hsQ hcP5 hcQ5

end OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1_H2_R1
