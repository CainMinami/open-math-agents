import OMAStatements.S_mo_480673_c2
import Mathlib

namespace Mo480673
open OMA.S_mo_480673_c2 Finset

lemma e_eq (x : ℝ) : e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold e; congr 1; push_cast; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by rw [e_eq, Complex.norm_exp_I_mul_ofReal]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_nat (n : ℕ) : e n = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

lemma e_zero : e 0 = 1 := by simpa using e_nat 0

lemma e_add_nat (x : ℝ) (n : ℕ) : e (x + n) = e x := by rw [e_add, e_nat, mul_one]

lemma e_conj (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1; simp
  left; exact map_ofNat _ 2

lemma e_pow (x : ℝ) (n : ℕ) : e x ^ n = e (n * x) := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 7 * |x - y| := by
  have h : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, ← e_add]; simp
  rw [h, norm_mul, norm_e, one_mul, e_eq]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  have := Real.pi_lt_d2
  gcongr; linarith

/-- The sum of the first `n` terms. -/
noncomputable def S (n : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range n, e (2 ^ i * x)

lemma S_add (m n : ℕ) (x : ℝ) : S (m + n) x = S m x + S n (2 ^ m * x) := by
  unfold S; rw [sum_range_add]; congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1; rw [pow_add]; ring

lemma S_add_nat (n : ℕ) (x : ℝ) (k : ℕ) : S n (x + k) = S n x := by
  unfold S
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add]
  have : (2 : ℝ) ^ i * k = ((2 ^ i * k : ℕ) : ℝ) := by push_cast; ring
  rw [this, e_add_nat]

lemma S_norm (n : ℕ) (x : ℝ) : ‖S n x‖ ≤ n := by
  unfold S
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma S_close (n : ℕ) (x y : ℝ) : ‖S n x - S n y‖ ≤ 7 * (2 ^ n * |x - y|) := by
  unfold S
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ range n, ‖e (2 ^ i * x) - e (2 ^ i * y)‖ ≤ 2 ^ i * (7 * |x - y|) := by
    intro i _
    refine (e_sub_le _ _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]; ring
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul]
  have h2 : ∑ i ∈ range n, (2 : ℝ) ^ i ≤ 2 ^ n := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  calc _ ≤ (2 : ℝ) ^ n * (7 * |x - y|) := by gcongr
    _ = _ := by ring

/-- The sum along a finite binary word of length `l`, read as the integer `w`. -/
noncomputable def D (l w : ℕ) : ℂ := S l (w / 2 ^ l)

lemma D_norm (l w : ℕ) : ‖D l w‖ ≤ l := S_norm _ _

lemma append (l l' w v : ℕ) (hv : v < 2 ^ l') :
    ‖D (l + l') (w * 2 ^ l' + v) - D l w - D l' v‖ ≤ 7 := by
  unfold D
  rw [S_add]
  have h1 : (2 : ℝ) ^ l * (((w * 2 ^ l' + v : ℕ) : ℝ) / 2 ^ (l + l')) = (v : ℝ) / 2 ^ l' + w := by
    push_cast; rw [pow_add]; field_simp; ring
  rw [h1, S_add_nat]
  have h2 : ((w * 2 ^ l' + v : ℕ) : ℝ) / 2 ^ (l + l') - w / 2 ^ l = v / 2 ^ l' / 2 ^ l := by
    push_cast; rw [pow_add]; field_simp; ring
  have h3 := S_close l (((w * 2 ^ l' + v : ℕ) : ℝ) / 2 ^ (l + l')) (w / 2 ^ l)
  rw [h2, abs_of_nonneg (by positivity)] at h3
  have h4 : (v : ℝ) / 2 ^ l' ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hv.le
  have h5 : (2 : ℝ) ^ l * ((v : ℝ) / 2 ^ l' / 2 ^ l) = v / 2 ^ l' := by field_simp
  rw [h5] at h3
  calc _ = ‖S l (((w * 2 ^ l' + v : ℕ) : ℝ) / 2 ^ (l + l')) - S l (w / 2 ^ l)‖ := by
        congr 1; ring
    _ ≤ _ := by linarith

/-! ### Steering -/

lemma S_mul3 (x : ℝ) (k : ℕ) (hx : (2 : ℝ) ^ 3 * x = x + k) (m : ℕ) : S (3 * m) x = m * S 3 x := by
  induction m with
  | zero => simp [S]
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 + 3 * m by ring, S_add, hx, S_add_nat, ih]; push_cast; ring

lemma S3_re_im : ∃ c : ℝ, c ^ 2 = 7 ∧ S 3 (1 / 7) = ⟨-1 / 2, c / 2⟩ ∧
    S 3 (6 / 7) = ⟨-1 / 2, -c / 2⟩ := by
  set z := e (1 / 7) with hz
  have hp : ∀ n : ℕ, e (n / 7) = z ^ n := fun n => by rw [hz, e_pow]; congr 1; ring
  have h7 : z ^ 7 = 1 := by rw [← hp]; simpa using e_nat 1
  have hne : z ≠ 1 := by
    intro h
    rw [hz, e, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2 : ((1 / 7 : ℝ) : ℂ) = (n : ℂ) := by
      have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      apply mul_left_cancel₀ this; rw [hn]; ring
    have h3 : (1 / 7 : ℝ) = n := by exact_mod_cast h2
    have h4 : (1 : ℝ) = 7 * n := by linarith
    have h5 : (1 : ℤ) = 7 * n := by exact_mod_cast h4
    omega
  have hs : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0 := by
    have : (z - 1) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6) = 0 := by
      linear_combination h7
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  have hg : S 3 (1 / 7) = z + z ^ 2 + z ^ 4 := by
    simp only [S, sum_range_succ, sum_range_zero, zero_add]
    rw [← hp 2, ← hp 4]; norm_num [hz]
  have hh : S 3 (6 / 7) = z ^ 6 + z ^ 5 + z ^ 3 := by
    simp only [S, sum_range_succ, sum_range_zero, zero_add]
    rw [← hp 6, ← hp 5, ← hp 3, ← e_add_nat ((5 : ℕ) / 7 : ℝ) 1, ← e_add_nat ((3 : ℕ) / 7 : ℝ) 3]
    norm_num
  have hc : S 3 (6 / 7) = (starRingEnd ℂ) (S 3 (1 / 7)) := by
    simp only [S, map_sum, e_conj]
    refine sum_congr rfl fun i _ => ?_
    have := e_add_nat (-(2 ^ i * (1 / 7))) (2 ^ i)
    rw [← this]; congr 1; push_cast; ring
  have h1 : S 3 (1 / 7) + S 3 (6 / 7) = -1 := by rw [hg, hh]; linear_combination hs
  have h2 : S 3 (1 / 7) * S 3 (6 / 7) = 2 := by
    rw [hg, hh]; linear_combination hs + (z ^ 3 + z + 3 + z ^ 2) * h7
  rw [hc] at h1 h2
  have h3 := congrArg Complex.re h1
  have h4 := congrArg Complex.re h2
  simp at h3 h4
  have h5 : (S 3 (1 / 7)).re = -1 / 2 := by simp; linarith
  refine ⟨2 * (S 3 (1 / 7)).im, ?_, ?_, ?_⟩
  · simp at h5 ⊢; rw [h5] at h4; nlinarith
  · apply Complex.ext
    · exact h5
    · simp
  · rw [hc]; apply Complex.ext
    · simpa using h5
    · simp; ring

lemma planar (a b c r : ℝ) (hc : c ^ 2 = 7) (hr : r ^ 2 = a ^ 2 + b ^ 2) (h : 1872 ≤ r) :
    (a + 312) ^ 2 + b ^ 2 ≤ (r - 26) ^ 2 ∨ (a - 52) ^ 2 + (b + 52 * c) ^ 2 ≤ (r - 26) ^ 2 ∨
      (a - 52) ^ 2 + (b - 52 * c) ^ 2 ≤ (r - 26) ^ 2 := by
  by_cases ha : a ≤ -r / 6
  · left; nlinarith
  · right
    push Not at ha
    have key : r ≤ a + |c * b| := by
      have h1 : |c * b| ^ 2 = 7 * b ^ 2 := by rw [sq_abs, mul_pow, hc]
      have h0 := abs_nonneg (c * b)
      by_contra hcon
      push Not at hcon
      have h2 : |c * b| ^ 2 < (r - a) ^ 2 := by nlinarith
      rw [h1] at h2
      have h3 : 0 < r - a := by linarith
      have h4 : 7 * (r + a) < r - a := by
        have : (r - a) * (7 * (r + a)) < (r - a) * (r - a) := by nlinarith
        exact lt_of_mul_lt_mul_left this h3.le
      linarith
    rcases abs_cases (c * b) with ⟨h1, _⟩ | ⟨h1, _⟩
    · right; nlinarith
    · left; nlinarith

lemma word7 (m : ℕ) : ∃ t : ℕ, 7 * t + 1 = 2 ^ (3 * m) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨8 * t + 1, by rw [show 3 * (m + 1) = 3 * m + 3 by ring, pow_add, ← ht]; ring⟩

lemma steer1 (s : ℂ) : ∃ z < 2 ^ 312, ‖s + D 312 z‖ ≤ max 2184 (‖s‖ - 19) := by
  by_cases hs : ‖s‖ < 1872
  · refine ⟨0, by positivity, le_max_of_le_left ?_⟩
    have := D_norm 312 0
    have h2 := norm_add_le s (D 312 0)
    push_cast at this; linarith
  push Not at hs
  obtain ⟨c, hc, h1, h6⟩ := S3_re_im
  have hsq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have fin : ∀ g : ℂ, ∀ z : ℕ, ‖D 312 z - g‖ ≤ 7 →
      (s.re + g.re) ^ 2 + (s.im + g.im) ^ 2 ≤ (‖s‖ - 26) ^ 2 →
      ‖s + D 312 z‖ ≤ max 2184 (‖s‖ - 19) := by
    intro g z h7 h
    apply le_max_of_le_right
    have h2 : ‖s + g‖ ≤ ‖s‖ - 26 := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im]
      nlinarith
    calc ‖s + D 312 z‖ = ‖(s + g) + (D 312 z - g)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have near : ∀ x : ℝ, ∀ z : ℕ, |(z : ℝ) / 2 ^ 312 - x| ≤ 1 / 2 ^ 312 →
      ‖D 312 z - S 312 x‖ ≤ 7 := by
    intro x z h
    refine (S_close _ _ _).trans ?_
    calc _ ≤ 7 * ((2 : ℝ) ^ 312 * (1 / 2 ^ 312)) := by gcongr
      _ = 7 := by rw [mul_one_div_cancel (by positivity)]; norm_num
  obtain ⟨t, ht⟩ := word7 104
  rw [show 3 * 104 = 312 by norm_num] at ht
  have htR : (t : ℝ) = (2 ^ 312 - 1) / 7 := by
    have : (7 * (t : ℝ) + 1) = 2 ^ 312 := by exact_mod_cast ht
    linarith
  have hP : (0 : ℝ) < 2 ^ 312 := by positivity
  rcases planar s.re s.im c ‖s‖ hc hsq hs with h | h | h
  · refine ⟨0, by positivity, fin (S 312 0) 0 (near _ _ (by simp)) ?_⟩
    have : S 312 0 = 312 := by simp [S, e_zero]
    rw [this]; simpa using h
  · refine ⟨t, by omega, fin (S 312 (1 / 7)) _ (near _ _ ?_) ?_⟩
    · have h4 : (t : ℝ) / 2 ^ 312 - 1 / 7 = -(1 / 7 * (1 / 2 ^ 312)) := by
        rw [htR]; field_simp; ring
      rw [h4, abs_neg, abs_of_nonneg (by positivity)]
      have : (0 : ℝ) < 1 / 2 ^ 312 := by positivity
      linarith
    · have h3 := S_mul3 (1 / 7) 1 (by norm_num) 104
      norm_num at h3
      norm_num at h1
      rw [h1] at h3
      norm_num
      rw [h3]
      simp
      convert h using 2 <;> ring
  · refine ⟨6 * t, by omega, fin (S 312 (6 / 7)) _ (near _ _ ?_) ?_⟩
    · have h4 : ((6 * t : ℕ) : ℝ) / 2 ^ 312 - 6 / 7 = -(6 / 7 * (1 / 2 ^ 312)) := by
        push_cast; rw [htR]; field_simp; ring
      rw [h4, abs_neg, abs_of_nonneg (by positivity)]
      have : (0 : ℝ) < 1 / 2 ^ 312 := by positivity
      linarith
    · have h3 := S_mul3 (6 / 7) 6 (by norm_num) 104
      norm_num at h3
      norm_num at h6
      rw [h6] at h3
      norm_num
      rw [h3]
      simp
      convert h using 2 <;> ring

lemma steer (q : ℕ) (s : ℂ) :
    ∃ z < 2 ^ (312 * q), ‖s + D (312 * q) z‖ ≤ max 2191 (‖s‖ - 12 * q) := by
  induction q with
  | zero => exact ⟨0, by simp, by simp [D, S]⟩
  | succ q ih =>
    obtain ⟨z, hz, h⟩ := ih
    obtain ⟨v, hv, h'⟩ := steer1 (s + D (312 * q) z)
    refine ⟨z * 2 ^ 312 + v, ?_, ?_⟩
    · rw [show 312 * (q + 1) = 312 * q + 312 by ring, pow_add]
      calc _ < z * 2 ^ 312 + 2 ^ 312 := by omega
        _ = (z + 1) * 2 ^ 312 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hz
    · have ha := append (312 * q) 312 z v hv
      rw [show 312 * (q + 1) = 312 * q + 312 by ring]
      have : ‖s + D (312 * q + 312) (z * 2 ^ 312 + v)‖ ≤
          ‖s + D (312 * q) z + D 312 v‖ + 7 := by
        calc _ = ‖(s + D (312 * q) z + D 312 v) +
              (D (312 * q + 312) (z * 2 ^ 312 + v) - D (312 * q) z - D 312 v)‖ := by
              congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ ≤ _ := by linarith
      refine this.trans ?_
      push_cast
      rcases le_max_iff.mp h with h1 | h1 <;> rcases le_max_iff.mp h' with h2 | h2
      · apply le_max_of_le_left; linarith
      · apply le_max_of_le_left; linarith
      · apply le_max_of_le_left; linarith
      · apply le_max_of_le_right; linarith

/-! ### Most words have a small sum -/

lemma e_ne_one (a b : ℕ) (h0 : 0 < a) (h : a < b) : e (a / b) ≠ 1 := by
  intro h1
  rw [e, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : ((a / b : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero; rw [hn]; ring
  have h3 : (a / b : ℝ) = n := by exact_mod_cast h2
  have hb : (0 : ℝ) < b := by exact_mod_cast h0.trans h
  rw [div_eq_iff hb.ne'] at h3
  have h4 : (a : ℤ) = n * b := by exact_mod_cast h3
  have h5 : 0 < n := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

lemma orth_lt (L i j : ℕ) (hij : i < j) (hj : j < L) :
    ∑ w ∈ range (2 ^ L), e (2 ^ j * ((w : ℝ) / 2 ^ L) - 2 ^ i * ((w : ℝ) / 2 ^ L)) = 0 := by
  have hlt : (2 : ℕ) ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
  have hlt' : (2 : ℕ) ^ j < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hj
  set z := e (((2 ^ j - 2 ^ i : ℕ) : ℝ) / (2 ^ L : ℕ)) with hz
  have hne : z ≠ 1 := e_ne_one _ _ (Nat.sub_pos_of_lt hlt) ((Nat.sub_le _ _).trans_lt hlt')
  have h1 : ∀ w ∈ range (2 ^ L),
      e (2 ^ j * ((w : ℝ) / 2 ^ L) - 2 ^ i * ((w : ℝ) / 2 ^ L)) = z ^ w := by
    intro w _
    rw [hz, e_pow, Nat.cast_sub hlt.le]; congr 1; push_cast; ring
  rw [sum_congr rfl h1, geom_sum_eq hne]
  have : z ^ (2 ^ L) = 1 := by
    rw [hz, e_pow, mul_div_cancel₀ _ (by positivity), e_nat]
  rw [this]; simp

lemma orth (L i j : ℕ) (hi : i < L) (hj : j < L) :
    ∑ w ∈ range (2 ^ L), e (2 ^ j * ((w : ℝ) / 2 ^ L) - 2 ^ i * ((w : ℝ) / 2 ^ L)) =
      if i = j then 2 ^ L else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [orth_lt L i j h hj, if_neg h.ne]
  · subst h; simp [e_zero]
  · rw [if_neg h.ne']
    have := congrArg (starRingEnd ℂ) (orth_lt L j i h hi)
    rw [map_sum, map_zero] at this
    rw [← this]
    refine sum_congr rfl fun w _ => ?_
    rw [e_conj]; congr 1; ring

lemma second_moment (L : ℕ) : ∑ w ∈ range (2 ^ L), ‖D L w‖ ^ 2 = L * 2 ^ L := by
  have h : ((∑ w ∈ range (2 ^ L), ‖D L w‖ ^ 2 : ℝ) : ℂ) = ((L * 2 ^ L : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ w ∈ range (2 ^ L), (‖D L w‖ : ℂ) ^ 2 = ∑ j ∈ range L, ∑ i ∈ range L,
        e (2 ^ j * ((w : ℝ) / 2 ^ L) - 2 ^ i * ((w : ℝ) / 2 ^ L)) := by
      intro w _
      rw [← Complex.mul_conj', D, S, map_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [e_conj, ← e_add, sub_eq_add_neg]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ j ∈ range L, ∑ w ∈ range (2 ^ L), ∑ i ∈ range L,
        e (2 ^ j * ((w : ℝ) / 2 ^ L) - 2 ^ i * ((w : ℝ) / 2 ^ L)) = 2 ^ L := by
      intro j hj
      rw [sum_comm, sum_congr rfl fun i hi => orth L i j (mem_range.mp hi) (mem_range.mp hj)]
      rw [sum_ite_eq' , if_pos hj]
    rw [sum_congr rfl h2]; simp
  exact_mod_cast h

lemma few_bad (l : ℕ) (hl : 1 ≤ l) :
    4 * ({w ∈ range (2 ^ l ^ 2) | 2 * (l : ℝ) < ‖D (l ^ 2) w‖} : Finset ℕ).card ≤ 2 ^ l ^ 2 := by
  set T := {w ∈ range (2 ^ l ^ 2) | 2 * (l : ℝ) < ‖D (l ^ 2) w‖}
  have h := second_moment (l ^ 2)
  have h1 : ∑ w ∈ T, (2 * (l : ℝ)) ^ 2 ≤ ∑ w ∈ range (2 ^ l ^ 2), ‖D (l ^ 2) w‖ ^ 2 := by
    refine (sum_le_sum fun w hw => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    have := (mem_filter.mp hw).2
    gcongr
  rw [h, sum_const, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have h3 : (4 * T.card : ℝ) ≤ 2 ^ l ^ 2 := by
    apply le_of_mul_le_mul_left _ h2
    push_cast at h1; nlinarith
  exact_mod_cast h3

/-- Words in the middle part with a small sum. -/
noncomputable def good (l : ℕ) : Finset ℕ :=
  {w ∈ Ico (2 ^ (l ^ 2 - 3)) (7 * 2 ^ (l ^ 2 - 3)) | ‖D (l ^ 2) w‖ ≤ 2 * (l : ℝ)}

lemma good_card (l : ℕ) (hl : 2 ≤ l) : 2 ^ (l ^ 2 - 1) ≤ (good l).card := by
  have h := few_bad l (by omega)
  have hL : 4 ≤ l ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, l ^ 2 = m + 3 := ⟨l ^ 2 - 3, by omega⟩
  have h2 : Ico (2 ^ (l ^ 2 - 3)) (7 * 2 ^ (l ^ 2 - 3)) ⊆
      good l ∪ {w ∈ range (2 ^ l ^ 2) | 2 * (l : ℝ) < ‖D (l ^ 2) w‖} := by
    intro w hw
    rw [mem_union, good, mem_filter, mem_filter]
    by_cases hc : ‖D (l ^ 2) w‖ ≤ 2 * (l : ℝ)
    · exact Or.inl ⟨hw, hc⟩
    · right
      refine ⟨mem_range.mpr ?_, not_le.mp hc⟩
      have := (mem_Ico.mp hw).2
      rw [hm] at this ⊢
      simp only [Nat.add_sub_cancel] at this
      rw [pow_add]; omega
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h3
  generalize ({w ∈ range (2 ^ l ^ 2) | 2 * (l : ℝ) < ‖D (l ^ 2) w‖} : Finset ℕ).card = X at h h3
  rw [hm] at h h3 ⊢
  simp only [Nat.add_sub_cancel] at h3
  rw [show m + 3 - 1 = m + 2 by omega]
  rw [pow_add] at h ⊢
  omega

lemma tri (a b c d : ℂ) (h : ‖d - b - c‖ ≤ 7) : ‖a + d‖ ≤ ‖a + b + c‖ + 7 := by
  calc ‖a + d‖ = ‖(a + b + c) + (d - b - c)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

/-! ### One stage -/

/-- Stage length. -/
def La (l : ℕ) : ℕ := l ^ 2 + 312 * (l + 1)

lemma stage (l : ℕ) (hl : 2 ≤ l) : ∃ F : ℂ → Fin (2 ^ (l ^ 2 - 1)) → ℕ,
    (∀ s, Function.Injective (F s)) ∧ (∀ s u, 2 ^ La l ≤ 8 * F s u) ∧
    (∀ s u, 8 * F s u ≤ 7 * 2 ^ La l) ∧
    ∀ s u, ‖s‖ ≤ 2205 → ‖s + D (La l) (F s u)‖ ≤ 2198 := by
  obtain ⟨W, hW⟩ : ∃ W : Fin (2 ^ (l ^ 2 - 1)) → ℕ,
      Function.Injective W ∧ ∀ u, W u ∈ good l := by
    have hc : Fintype.card (Fin (2 ^ (l ^ 2 - 1))) ≤ Fintype.card (good l) := by
      simpa using good_card l hl
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    exact ⟨fun u => (f u : ℕ), fun a b h => f.injective (Subtype.ext h), fun u => (f u).2⟩
  choose Z hZ hZ' using steer (l + 1)
  have hL : 4 ≤ l ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, l ^ 2 = m + 3 := ⟨l ^ 2 - 3, by omega⟩
  have hpow : 2 ^ La l = 8 * (2 ^ (l ^ 2 - 3) * 2 ^ (312 * (l + 1))) := by
    rw [La, pow_add, hm]; simp only [Nat.add_sub_cancel]; rw [pow_add]; ring
  refine ⟨fun s u => W u * 2 ^ (312 * (l + 1)) + Z (s + D (l ^ 2) (W u)), ?_, ?_, ?_, ?_⟩
  · intro s u v h
    apply hW.1
    have h1 := congrArg (· / 2 ^ (312 * (l + 1))) h
    have hp : 0 < 2 ^ (312 * (l + 1)) := by positivity
    simpa [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (hZ _)] using h1
  · intro s u
    have h1 := (mem_Ico.mp (mem_filter.mp (hW.2 u)).1).1
    rw [hpow]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h1).trans (Nat.le_add_right _ _))
  · intro s u
    have h1 := (mem_Ico.mp (mem_filter.mp (hW.2 u)).1).2
    rw [hpow]
    have h2 : (W u + 1) * 2 ^ (312 * (l + 1)) ≤ 7 * 2 ^ (l ^ 2 - 3) * 2 ^ (312 * (l + 1)) :=
      Nat.mul_le_mul_right _ h1
    have h3 := hZ (s + D (l ^ 2) (W u))
    nlinarith
  · intro s u hs
    have h1 := (mem_filter.mp (hW.2 u)).2
    have h2 := hZ' (s + D (l ^ 2) (W u))
    have h3 := append (l ^ 2) (312 * (l + 1)) (W u) _ (hZ (s + D (l ^ 2) (W u)))
    have h4 := norm_add_le s (D (l ^ 2) (W u))
    have h5 : ‖s + D (l ^ 2) (W u) + D (312 * (l + 1)) (Z (s + D (l ^ 2) (W u)))‖ ≤ 2191 := by
      refine h2.trans (max_le le_rfl ?_)
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      push_cast; linarith
    exact (tri _ _ _ _ h3).trans (by linarith)

/-! ### The points -/

section points
variable {M l : ℕ} (F : ℂ → Fin M → ℕ)

/-- The integer whose binary word is the concatenation of the first `k` stages. -/
noncomputable def P (l : ℕ) (u : ℕ → Fin M) : ℕ → ℕ
  | 0 => 0
  | k + 1 => P l u k * 2 ^ l + F (D (l * k) (P l u k)) (u k)

/-- The word of stage `k`. -/
noncomputable def wd (l : ℕ) (u : ℕ → Fin M) (k : ℕ) : ℕ := F (D (l * k) (P F l u k)) (u k)

variable (h2 : ∀ s u, 8 * F s u ≤ 7 * 2 ^ l)
include h2

lemma wd_lt (u : ℕ → Fin M) (k : ℕ) : wd F l u k < 2 ^ l := by
  have := h2 (D (l * k) (P F l u k)) (u k)
  have h : 0 < 2 ^ l := by positivity
  unfold wd; omega

/-- The digits in base `2 ^ l`. -/
noncomputable def dg (u : ℕ → Fin M) (k : ℕ) : Fin (2 ^ l) := ⟨wd F l u k, wd_lt F h2 u k⟩

lemma prefix_eq (u : ℕ → Fin M) (k : ℕ) :
    ∑ i ∈ range k, Real.ofDigitsTerm (dg F h2 u) i = (P F l u k : ℝ) / 2 ^ (l * k) := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [sum_range_succ, ih, Real.ofDigitsTerm, dg, P]
    simp only [wd]
    push_cast
    rw [← pow_mul, show l * (k + 1) = l * k + l by ring, pow_add]
    field_simp

lemma point_eq (u : ℕ → Fin M) (k : ℕ) :
    Real.ofDigits (dg F h2 u) = (P F l u k : ℝ) / 2 ^ (l * k) +
      (2 ^ (l * k))⁻¹ * Real.ofDigits (fun i => dg F h2 u (i + k)) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ k, prefix_eq]
  push_cast; rw [← pow_mul]

variable (h4 : ∀ s u, ‖s‖ ≤ 2205 → ‖s + D l (F s u)‖ ≤ 2198)
include h4

lemma prefix_bound (u : ℕ → Fin M) (k : ℕ) : ‖D (l * k) (P F l u k)‖ ≤ 2205 := by
  induction k with
  | zero => simp [D, S]
  | succ k ih =>
    have h := h4 _ (u k) ih
    have h3 := append (l * k) l (P F l u k) _ (wd_lt F h2 u k)
    rw [P, show l * (k + 1) = l * k + l by ring]
    change ‖D (l * k + l) (P F l u k * 2 ^ l + wd F l u k)‖ ≤ _
    change ‖_ + D l (wd F l u k)‖ ≤ _ at h
    calc _ = ‖(D (l * k) (P F l u k) + D l (wd F l u k)) +
          (D (l * k + l) (P F l u k * 2 ^ l + wd F l u k) - D (l * k) (P F l u k)
            - D l (wd F l u k))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith

lemma point_bounded (hl : 0 < l) (u : ℕ → Fin M) :
    Real.ofDigits (dg F h2 u) ∈ boundedSet := by
  refine ⟨⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, 2212 + l, fun N => ?_⟩
  change ‖S (N + 1) _‖ ≤ _
  set x := Real.ofDigits (dg F h2 u) with hx
  have h1 := Nat.div_add_mod (N + 1) l
  set k := (N + 1) / l
  rw [← h1, S_add]
  have h3 := S_close (l * k) x ((P F l u k : ℝ) / 2 ^ (l * k))
  have h5 : x - (P F l u k : ℝ) / 2 ^ (l * k) =
      (2 ^ (l * k))⁻¹ * Real.ofDigits (fun i => dg F h2 u (i + k)) := by
    rw [hx, point_eq F h2 u k]; ring
  have h6 := Real.ofDigits_nonneg (fun i => dg F h2 u (i + k))
  have h7 := Real.ofDigits_le_one (fun i => dg F h2 u (i + k))
  rw [h5, abs_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)] at h3
  have h8 := prefix_bound F h2 h4 u k
  have h9 := S_norm ((N + 1) % l) (2 ^ (l * k) * x)
  have h10 : (((N + 1) % l : ℕ) : ℝ) ≤ l := by exact_mod_cast (Nat.mod_lt _ hl).le
  have h11 : ‖S (l * k) x‖ ≤ 2212 := by
    calc _ = ‖(S (l * k) x - S (l * k) ((P F l u k : ℝ) / 2 ^ (l * k))) + D (l * k) (P F l u k)‖ := by
          rw [D]; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  exact (norm_add_le _ _).trans (by linarith)

omit h4
variable (h1 : ∀ s, Function.Injective (F s)) (h3 : ∀ s u, 2 ^ l ≤ 8 * F s u)
include h3

lemma tail_mem (hl : 4 ≤ l) (u : ℕ → Fin M) (k : ℕ) :
    Real.ofDigits (fun i => dg F h2 u (i + k)) ∈ Set.Icc (1 / 8 : ℝ) (15 / 16) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  have h6 := Real.ofDigits_nonneg (fun i => dg F h2 u (i + 1 + k))
  have h7 := Real.ofDigits_le_one (fun i => dg F h2 u (i + 1 + k))
  have ha := h3 (D (l * k) (P F l u k)) (u k)
  have hb := h2 (D (l * k) (P F l u k)) (u k)
  change _ ≤ 8 * wd F l u k at ha
  change 8 * wd F l u k ≤ _ at hb
  have ha' : (2 : ℝ) ^ l ≤ 8 * wd F l u k := by exact_mod_cast ha
  have hb' : 8 * (wd F l u k : ℝ) ≤ 7 * 2 ^ l := by exact_mod_cast hb
  have hQ : (16 : ℝ) ≤ 2 ^ l := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hl
  simp only [sum_range_one, Real.ofDigitsTerm, zero_add, dg, pow_one, Nat.cast_pow,
    Nat.cast_ofNat] at *
  generalize Real.ofDigits _ = y at *
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  generalize (2 : ℝ) ^ l = Q at *
  have e1 : (wd F l u k : ℝ) * Q⁻¹ + Q⁻¹ * y = (wd F l u k + y) / Q := by field_simp
  rw [e1]
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith

include h1 in
lemma separated (hl : 4 ≤ l) (u v : ℕ → Fin M) (k : ℕ) (huv : ∀ i < k, u i = v i)
    (hk : u k ≠ v k) :
    (2 ^ (l * (k + 1)))⁻¹ / 8 ≤ |Real.ofDigits (dg F h2 u) - Real.ofDigits (dg F h2 v)| := by
  have hP : ∀ j ≤ k, P F l u j = P F l v j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [P, P, ih (by omega), huv j (by omega)]
  have hw : wd F l u k ≠ wd F l v k := by
    unfold wd; rw [hP k le_rfl]; exact fun h => hk (h1 _ h)
  have hP1 : ∀ u : ℕ → Fin M, P F l u (k + 1) = P F l u k * 2 ^ l + wd F l u k := fun u => rfl
  rw [point_eq F h2 u (k + 1), point_eq F h2 v (k + 1), hP1, hP1, hP k le_rfl]
  obtain ⟨a1, a2⟩ := tail_mem F h2 h3 hl u (k + 1)
  obtain ⟨b1, b2⟩ := tail_mem F h2 h3 hl v (k + 1)
  generalize Real.ofDigits (fun i => dg F h2 u (i + (k + 1))) = y at *
  generalize Real.ofDigits (fun i => dg F h2 v (i + (k + 1))) = y' at *
  generalize wd F l u k = a at *
  generalize wd F l v k = b at *
  have hpos : (0 : ℝ) < (2 ^ (l * (k + 1)))⁻¹ := by positivity
  have e1 : ((P F l v k * 2 ^ l + a : ℕ) : ℝ) / 2 ^ (l * (k + 1)) + (2 ^ (l * (k + 1)))⁻¹ * y -
      (((P F l v k * 2 ^ l + b : ℕ) : ℝ) / 2 ^ (l * (k + 1)) + (2 ^ (l * (k + 1)))⁻¹ * y') =
      (2 ^ (l * (k + 1)))⁻¹ * ((a - b) + (y - y')) := by
    push_cast; ring
  rw [e1, abs_mul, abs_of_pos hpos, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  rcases lt_or_gt_of_ne hw with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
end points

/-! ### Lower bound for the dimension -/

lemma dim_lower (l : ℕ) (hl : 2 ≤ l) :
    ENNReal.ofReal (((l ^ 2 - 1 : ℕ) : ℝ) / La l) ≤ dimH boundedSet := by
  have hst := stage l hl
  have hL : 4 ≤ l ^ 2 := by nlinarith
  have hLa : 4 ≤ La l := by unfold La; omega
  obtain ⟨m, hm⟩ : ∃ m, m = l ^ 2 - 1 := ⟨_, rfl⟩
  rw [← hm] at hst ⊢
  obtain ⟨F, h1, h3, h2, h4⟩ := hst
  have hm3 : 3 ≤ m := by omega
  have hM1 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  set α : ℝ := (m : ℝ) / La l with hα
  have hLa0 : (0 : ℝ) < La l := by exact_mod_cast (by omega : 0 < La l)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hα0 : 0 < α := by positivity
  let g : ℝ → ℝ := fun t => Real.ofDigits (dg F h2 (Real.digits t (2 ^ m)))
  let I : Set ℝ := Set.Ico 0 1
  have key : ∀ t ∈ I, ∀ t' ∈ I, |t - t'| ≤ (8 * 2 ^ La l) ^ α * |g t - g t'| ^ α := by
    intro t ht t' ht'
    by_cases h : t = t'
    · rw [h, sub_self, abs_zero]; positivity
    have hd : ∃ k, Real.digits t (2 ^ m) k ≠ Real.digits t' (2 ^ m) k := by
      by_contra hc
      push Not at hc
      apply h
      rw [← Real.ofDigits_digits hM1 ht, ← Real.ofDigits_digits hM1 ht', funext hc]
    classical
    have hk := Nat.find_spec hd
    have hk' : ∀ i < Nat.find hd, Real.digits t (2 ^ m) i = Real.digits t' (2 ^ m) i :=
      fun i hi => not_not.mp (Nat.find_min hd hi)
    generalize Nat.find hd = k at hk hk'
    have a1 := Real.abs_ofDigits_sub_ofDigits_le hk'
    rw [Real.ofDigits_digits hM1 ht, Real.ofDigits_digits hM1 ht'] at a1
    have a2 := separated F h2 h1 h3 hLa _ _ k hk' hk
    change _ ≤ |g t - g t'| at a2
    refine a1.trans ?_
    rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
    have a3 : ((2 : ℝ) ^ (La l * k))⁻¹ ≤ 8 * 2 ^ La l * |g t - g t'| := by
      calc ((2 : ℝ) ^ (La l * k))⁻¹ = 8 * 2 ^ La l * ((2 ^ (La l * (k + 1)))⁻¹ / 8) := by
            rw [mul_add, pow_add, mul_one]; field_simp
        _ ≤ _ := by gcongr
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) a3 hα0.le)
    push_cast
    rw [← pow_mul, Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 (La l * k),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 2
    rw [hα]; push_cast; field_simp
  have hinj : Set.InjOn g I := by
    intro t ht t' ht' h
    have := key t ht t' ht'
    rw [h, sub_self, abs_zero, Real.zero_rpow hα0.ne', mul_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  let f := Function.invFunOn g I
  have hf : Set.LeftInvOn f g I := hinj.leftInvOn_invFunOn
  have hH : HolderOnWith (Real.toNNReal ((8 * 2 ^ La l) ^ α)) (Real.toNNReal α) f (g '' I) := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    rw [hf ht, hf ht', edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ hα0.le, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
    change _ ≤ ENNReal.ofReal _ * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (key t ht t' ht')
  have hdim := hH.dimH_image_le (Real.toNNReal_pos.mpr hα0)
  rw [hf.image_image, Real.dimH_of_nonempty_interior (by simp [I])] at hdim
  simp only [Module.finrank_self, Nat.cast_one] at hdim
  have hsub : g '' I ⊆ boundedSet := by
    rintro _ ⟨t, _, rfl⟩
    exact point_bounded F h2 h4 (by omega) _
  refine le_trans ?_ (dimH_mono hsub)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hα0)) (Or.inl (by simp)), one_mul] at hdim
  exact hdim

lemma dim_eq : dimH boundedSet = 1 := by
  apply le_antisymm
  · refine (dimH_mono (Set.subset_univ _)).trans ?_
    rw [Real.dimH_univ]
  · have h1 : Filter.Tendsto (fun l : ℕ => ENNReal.ofReal (1 - 625 / (l : ℝ))) Filter.atTop
        (nhds (ENNReal.ofReal (1 - 0))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 625))
    rw [sub_zero, ENNReal.ofReal_one] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with l hl
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (dim_lower l hl)
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    rw [Nat.cast_sub (by nlinarith), La]
    push_cast
    rw [le_div_iff₀ (by positivity), sub_mul, sub_le_iff_le_add, div_mul_eq_mul_div, one_mul,
      ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith

/-! ### Lebesgue measure zero -/

lemma long_run (r n : ℕ) (x d K : ℝ) (j : ℤ) (hx : 2 ^ n * x = d + j) (h0 : 0 < d)
    (h1 : d < (2 ^ r)⁻¹) (hK : ∀ N, ‖S N x‖ ≤ K) : (r : ℝ) ≤ 2 * K + 7 := by
  have e1 : S r (2 ^ n * x) = S r d := by
    obtain ⟨a, rfl | rfl⟩ := j.eq_nat_or_neg
    · rw [hx]; exact_mod_cast S_add_nat r d a
    · have : d = 2 ^ n * x + a := by rw [hx]; push_cast; ring
      rw [this, S_add_nat]
  have e2 : S r 0 = r := by simp [S, e_zero]
  have e3 := S_close r 0 d
  have e4 : (2 : ℝ) ^ r * |0 - d| ≤ 1 := by
    rw [zero_sub, abs_neg, abs_of_pos h0]
    calc _ ≤ (2 : ℝ) ^ r * (2 ^ r)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have e5 : S r 0 = (S r 0 - S r d) + (S (n + r) x - S n x) := by rw [S_add, e1]; ring
  have e6 : ‖S r 0‖ = r := by rw [e2]; simp
  have e7 := norm_add_le (S r 0 - S r d) (S (n + r) x - S n x)
  have e8 := norm_sub_le (S (n + r) x) (S n x)
  rw [← e5, e6] at e7
  linarith [hK (n + r), hK n]

open MeasureTheory

lemma ae_visit (r : ℕ) : ∀ᵐ y : UnitAddCircle, ∃ n : ℕ,
    (2 ^ n) • y ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 (2 ^ r)⁻¹ := by
  set V : Set UnitAddCircle := (↑) '' Set.Ioo (0 : ℝ) (2 ^ r)⁻¹
  have hV : IsOpen V := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  set U : Set UnitAddCircle := {y | ∃ n : ℕ, (2 ^ n) • y ∈ V}
  have hU : IsOpen U := by
    have : U = ⋃ n : ℕ, (fun y : UnitAddCircle => (2 ^ n) • y) ⁻¹' V := by ext; simp [U]
    rw [this]
    exact isOpen_iUnion fun n => hV.preimage (continuous_nsmul _)
  have hne : U.Nonempty := by
    obtain ⟨d, hd⟩ : (Set.Ioo (0 : ℝ) (2 ^ r)⁻¹).Nonempty := Set.nonempty_Ioo.mpr (by positivity)
    exact ⟨d, 0, by rw [pow_zero, one_smul]; exact ⟨d, hd, rfl⟩⟩
  have hE := AddCircle.ergodic_nsmul (T := 1) (n := 2) (by norm_num)
  have hs : (fun y : UnitAddCircle => 2 • y) ⁻¹' U ≤ᵐ[volume] U := by
    refine Filter.Eventually.of_forall fun y hy => ?_
    obtain ⟨n, hn⟩ := hy
    refine ⟨n + 1, ?_⟩
    rw [pow_succ, mul_nsmul']; exact hn
  rcases hE.ae_empty_or_univ_of_preimage_ae_le hU.measurableSet.nullMeasurableSet hs with h | h
  · exact absurd (ae_eq_empty.mp h) (hU.measure_pos _ hne).ne'
  · exact Filter.eventuallyEq_univ.mp h

lemma vol_zero : volume boundedSet = 0 := by
  have h := ae_all_iff.mpr ae_visit
  have h2 := (AddCircle.measurePreserving_mk 1 0).quasiMeasurePreserving.ae h
  rw [ae_restrict_iff' measurableSet_Ioc] at h2
  have h3 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  rw [← ae_eq_empty, Filter.eventuallyEq_empty]
  filter_upwards [h2, h3] with x hx hx0 hB
  obtain ⟨⟨h0, h1⟩, K, hK⟩ := hB
  have hv := hx ⟨lt_of_le_of_ne h0 (Ne.symm hx0), by simpa using h1⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * K + 7)
  obtain ⟨n, d, ⟨hd0, hd1⟩, hd⟩ := hv r
  have hd' : (d : UnitAddCircle) = ((2 ^ n * x : ℝ) : UnitAddCircle) := by
    rw [hd, ← AddCircle.coe_nsmul]; congr 1; simp
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hd'
  obtain ⟨j, hj⟩ := hd'
  have hK0 : ∀ N, ‖S N x‖ ≤ K := by
    intro N
    cases N with
    | zero => exact (by simp [S] : ‖S 0 x‖ = 0).le.trans ((norm_nonneg _).trans (hK 0))
    | succ N => exact hK N
  have := long_run r n x d K (-j) (by push_cast; simp at hj; linarith) hd0 hd1 hK0
  linarith
end Mo480673

theorem OMA.solution : type_of% @OMA.S_mo_480673_c2.main :=
  ⟨Mo480673.dim_eq, Mo480673.vol_zero⟩
