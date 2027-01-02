import OMAStatements.S_mo_496406_c2
import Mathlib

namespace P496406

open UpperHalfPlane MatrixGroups OMA.S_mo_496406_c2

lemma disp (γ : SL(2, ℤ)) (z : ℍ) :
    Real.cosh (dist z (γ • z)) = ((γ.1.trace : ℝ) ^ 2 / 2 - 1)
      + ((γ 1 0 : ℝ) * (z.re ^ 2 + z.im ^ 2) + ((γ 1 1 : ℝ) - γ 0 0) * z.re - γ 0 1) ^ 2
        / (2 * z.im ^ 2) := by
  have hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.det_fin_two γ.1
    rw [γ.2] at this
    exact_mod_cast this.symm
  have hw := coe_specialLinearGroup_apply γ z
  have htr : (γ.1.trace : ℝ) = γ 0 0 + γ 1 1 := by rw [Matrix.trace_fin_two]; push_cast; rfl
  rw [UpperHalfPlane.cosh_dist, htr, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  have hy := z.im_pos
  have hv := (γ • z).im_pos
  generalize γ • z = w at *
  simp only [algebraMap_int_eq, eq_intCast] at hw
  generalize (γ 0 0) = a at *
  generalize (γ 0 1) = b at *
  generalize (γ 1 0) = c at *
  generalize (γ 1 1) = d at *
  have hq : ((c : ℤ) : ℝ) * (z : ℂ) + ((d : ℤ) : ℝ) ≠ (0 : ℂ) := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2 hdet; simp at h2; rw [h2] at hdet; simp at hdet
    · exact hy.ne' h1
  rw [eq_div_iff (by simpa using hq)] at hw
  have h1 := congrArg Complex.re hw
  have h2 := congrArg Complex.im hw
  simp at h1 h2
  simp only [Complex.sub_re, Complex.sub_im, coe_re, coe_im]
  generalize z.re = x at *
  generalize z.im = y at *
  generalize w.re = u at *
  generalize w.im = v at *
  generalize (a : ℝ) = a at *
  generalize (b : ℝ) = b at *
  generalize (c : ℝ) = c at *
  generalize (d : ℝ) = d at *
  have hN : v * ((c * x + d) ^ 2 + (c * y) ^ 2) = y := by
    linear_combination (c * x + d) * h2 - c * y * h1 + y * hdet
  have hNpos : 0 < (c * x + d) ^ 2 + (c * y) ^ 2 := by
    by_contra hn
    nlinarith
  have hp : ((x - u) * (x - u) + (y - v) * (y - v)) * ((c * x + d) ^ 2 + (c * y) ^ 2)
      = (c * (x ^ 2 + y ^ 2) + (d - a) * x - b) ^ 2 + y ^ 2 * ((a + d) ^ 2 - 4) := by
    have e1 : (x - u) * (c * x + d) - (y - v) * (c * y) = c * (x ^ 2 - y ^ 2) + (d - a) * x - b := by
      linear_combination -h1
    have e2 : (x - u) * (c * y) + (y - v) * (c * x + d) = 2 * c * x * y + (d - a) * y := by
      linear_combination -h2
    have : ((x - u) * (x - u) + (y - v) * (y - v)) * ((c * x + d) ^ 2 + (c * y) ^ 2)
      = ((x - u) * (c * x + d) - (y - v) * (c * y)) ^ 2
        + ((x - u) * (c * y) + (y - v) * (c * x + d)) ^ 2 := by ring
    rw [this, e1, e2]
    linear_combination (-4 * y ^ 2) * hdet
  have hkey : ((x - u) * (x - u) + (y - v) * (y - v)) / (2 * y * v)
      = ((c * (x ^ 2 + y ^ 2) + (d - a) * x - b) ^ 2 + y ^ 2 * ((a + d) ^ 2 - 4)) / (2 * y ^ 2) := by
    rw [← hp, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * y * ((x - u) * (x - u) + (y - v) * (y - v))) * hN
  rw [hkey]
  field_simp
  ring

/-- The length attached to a trace. -/
noncomputable def len (t : ℝ) : ℝ := 2 * Real.arcosh (t / 2)

lemma cosh_len_half {t : ℝ} (ht : 2 ≤ t) : 2 * Real.cosh (len t / 2) = t := by
  rw [len, mul_div_cancel_left₀ _ (two_ne_zero), Real.cosh_arcosh (by linarith)]; ring

lemma len_nonneg {t : ℝ} (ht : 2 ≤ t) : 0 ≤ len t :=
  mul_nonneg zero_le_two (Real.arcosh_nonneg (by linarith))

lemma cosh_len {t : ℝ} (ht : 2 ≤ t) : Real.cosh (len t) = t ^ 2 / 2 - 1 := by
  have h := cosh_len_half ht
  have : len t = 2 * (len t / 2) := by ring
  rw [this, Real.cosh_two_mul, Real.sinh_sq]
  have h2 : Real.cosh (len t / 2) = t / 2 := by linarith
  rw [h2]; ring

lemma isLeast_len (γ : SL(2, ℤ)) (h : 2 < |γ.1.trace|) :
    IsLeast (Set.range fun z : ℍ => dist z (γ • z)) (len |(γ.1.trace : ℝ)|) := by
  have ht : (2 : ℝ) < |(γ.1.trace : ℝ)| := by exact_mod_cast h
  constructor
  · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := Matrix.det_fin_two γ.1
      rw [γ.2] at this; exact this.symm
    have htr : γ.1.trace = γ 0 0 + γ 1 1 := Matrix.trace_fin_two _
    have hc : γ 1 0 ≠ 0 := by
      intro hc
      rw [hc, mul_zero, sub_zero] at hdet
      rw [htr] at h
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2] at h <;> norm_num at h
    have hcR : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    have hdR : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast hdet
    have hΔ : 0 < (γ.1.trace : ℝ) ^ 2 - 4 := by
      have := sq_abs (γ.1.trace : ℝ)
      nlinarith
    have hy : 0 < √((γ.1.trace : ℝ) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|) := by positivity
    refine ⟨⟨⟨((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0),
      √((γ.1.trace : ℝ) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|)⟩, hy⟩, ?_⟩
    have hd := disp γ ⟨⟨((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0),
      √((γ.1.trace : ℝ) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|)⟩, hy⟩
    have hQ : (γ 1 0 : ℝ) * ((((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0)) ^ 2
        + (√((γ.1.trace : ℝ) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|)) ^ 2)
        + ((γ 1 1 : ℝ) - γ 0 0) * (((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0)) - γ 0 1 = 0 := by
      rw [div_pow (√_), Real.sq_sqrt hΔ.le, mul_pow, sq_abs, htr]
      push_cast
      field_simp
      linear_combination 4 * hdR
    have hre : (⟨⟨((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0),
      √((γ.1.trace : ℝ) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|)⟩, hy⟩ : ℍ).re
        = ((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0) := rfl
    have him : (⟨⟨((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0),
      √((γ.1.trace : ℝ) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|)⟩, hy⟩ : ℍ).im
        = √((γ.1.trace : ℝ) ^ 2 - 4) / (2 * |(γ 1 0 : ℝ)|) := rfl
    rw [hre, him, hQ] at hd
    refine (Real.cosh_strictMonoOn.injOn) dist_nonneg (len_nonneg ht.le) ?_
    rw [cosh_len ht.le, sq_abs]
    refine hd.trans ?_
    simp
  · rintro _ ⟨z, rfl⟩
    have := disp γ z
    have h2 : Real.cosh (len |(γ.1.trace : ℝ)|) ≤ Real.cosh (dist z (γ • z)) := by
      rw [this, cosh_len ht.le, sq_abs]
      have : 0 ≤ ((γ 1 0 : ℝ) * (z.re ^ 2 + z.im ^ 2) + ((γ 1 1 : ℝ) - γ 0 0) * z.re - γ 0 1) ^ 2
        / (2 * z.im ^ 2) := by positivity
      linarith
    rwa [Real.cosh_le_cosh, abs_of_nonneg (len_nonneg ht.le), abs_of_nonneg dist_nonneg] at h2

lemma lengths_eq : modularLengths = {l | ∃ t : ℕ, 3 ≤ t ∧ l = 2 * Real.arcosh (t / 2)} := by
  ext l
  constructor
  · rintro ⟨γ, h, hl⟩
    refine ⟨γ.1.trace.natAbs, by have h' := h; rw [Int.abs_eq_natAbs] at h'; omega, ?_⟩
    rw [hl.unique (isLeast_len γ h), len, Nat.cast_natAbs, Int.cast_abs]
  · rintro ⟨t, ht, rfl⟩
    let γ : SL(2, ℤ) := ⟨!![(t : ℤ), -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    have htr : γ.1.trace = t := by simp [γ, Matrix.trace_fin_two]
    have h : 2 < |γ.1.trace| := by rw [htr, Nat.abs_cast]; exact_mod_cast ht
    refine ⟨γ, h, ?_⟩
    have := isLeast_len γ h
    rw [htr] at this
    simpa [len] using this

lemma len_le {t : ℝ} (ht : 2 ≤ t) {M : ℝ} (hM : 0 ≤ M) : len t ≤ M ↔ t ≤ 2 * Real.cosh (M / 2) := by
  have h := cosh_len_half ht
  have h2 : Real.cosh (len t / 2) ≤ Real.cosh (M / 2) ↔ len t / 2 ≤ M / 2 := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by have := len_nonneg ht; linarith),
      abs_of_nonneg (by linarith)]
  constructor
  · intro h3; have := h2.2 (by linarith); linarith
  · intro h3; have := h2.1 (by linarith); linarith

lemma le_len {t : ℝ} (ht : 2 ≤ t) {M : ℝ} (hM : 0 ≤ M) : M ≤ len t ↔ 2 * Real.cosh (M / 2) ≤ t := by
  have h := cosh_len_half ht
  have h2 : Real.cosh (M / 2) ≤ Real.cosh (len t / 2) ↔ M / 2 ≤ len t / 2 := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith),
      abs_of_nonneg (by have := len_nonneg ht; linarith)]
  constructor
  · intro h3; have := h2.2 (by linarith); linarith
  · intro h3; have := h2.1 (by linarith); linarith

lemma inter_eq {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    modularLengths ∩ Set.Icc L M = (fun t : ℕ => len t) ''
      (Finset.Icc (max 3 ⌈2 * Real.cosh (L / 2)⌉₊) ⌊2 * Real.cosh (M / 2)⌋₊ : Finset ℕ) := by
  rw [lengths_eq]
  ext l
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_image, Finset.coe_Icc, max_le_iff]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h1, h2⟩
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
    exact ⟨t, ⟨⟨ht, Nat.ceil_le.2 ((le_len ht' hL).1 h1)⟩,
      Nat.le_floor ((len_le ht' hM).1 h2)⟩, rfl⟩
  · rintro ⟨t, ⟨⟨ht, h1⟩, h2⟩, rfl⟩
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
    refine ⟨⟨t, ht, rfl⟩, (le_len ht' hL).2 (Nat.ceil_le.1 h1), (len_le ht' hM).2 ?_⟩
    exact (Nat.le_floor_iff (by positivity)).1 h2

lemma ncard_eq {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    (modularLengths ∩ Set.Icc L M).ncard
      = ⌊2 * Real.cosh (M / 2)⌋₊ + 1 - max 3 ⌈2 * Real.cosh (L / 2)⌉₊ := by
  rw [inter_eq hL hM, Set.ncard_image_of_injOn, Set.ncard_coe_finset, Nat.card_Icc]
  intro s hs t ht hst
  have hs' : 3 ≤ s := (le_max_left _ _).trans (Finset.mem_Icc.1 hs).1
  have ht' : 3 ≤ t := (le_max_left _ _).trans (Finset.mem_Icc.1 ht).1
  have h1 := cosh_len_half (t := s) (by exact_mod_cast (by omega : 2 ≤ s))
  have h2 := cosh_len_half (t := t) (by exact_mod_cast (by omega : 2 ≤ t))
  simp only at hst
  rw [hst, h2] at h1
  exact_mod_cast h1.symm

lemma count {L M : ℝ} (hL : 0 ≤ L) (hM : L ≤ M) :
    |((modularLengths ∩ Set.Icc L M).ncard : ℝ)
        - (2 * Real.cosh (M / 2) - 2 * Real.cosh (L / 2))| ≤ 1 := by
  rw [ncard_eq hL (hL.trans hM)]
  have hA : 2 ≤ 2 * Real.cosh (L / 2) := by linarith [Real.one_le_cosh (L / 2)]
  have hAB : 2 * Real.cosh (L / 2) ≤ 2 * Real.cosh (M / 2) := by
    have : Real.cosh (L / 2) ≤ Real.cosh (M / 2) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    linarith
  generalize 2 * Real.cosh (L / 2) = A at *
  generalize 2 * Real.cosh (M / 2) = B at *
  have f1 := Nat.floor_le (by linarith : 0 ≤ B)
  have f2 := Nat.lt_floor_add_one B
  have c1 := Nat.le_ceil A
  have c2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  have hB2 : 2 ≤ ⌊B⌋₊ := Nat.le_floor (by push_cast; linarith)
  by_cases h3 : 3 ≤ ⌈A⌉₊
  · rw [max_eq_right h3]
    have : ⌈A⌉₊ ≤ ⌊B⌋₊ + 1 := by
      have : (⌈A⌉₊ : ℝ) < ⌊B⌋₊ + 2 := by linarith
      have : ⌈A⌉₊ < ⌊B⌋₊ + 2 := by exact_mod_cast this
      omega
    rw [Nat.cast_sub this, abs_le]
    push_cast
    constructor <;> linarith
  · rw [max_eq_left (by omega)]
    have hA2 : A = 2 := by
      have : (⌈A⌉₊ : ℝ) ≤ 2 := by exact_mod_cast (by omega : ⌈A⌉₊ ≤ 2)
      linarith
    rw [Nat.cast_sub (by omega), abs_le, hA2]
    push_cast
    constructor <;> linarith

lemma pos_of_mem {l : ℝ} (hl : l ∈ modularLengths) : 0 ≤ l := by
  rw [lengths_eq] at hl
  obtain ⟨t, ht, rfl⟩ := hl
  exact len_nonneg (t := t) (by exact_mod_cast (by omega : 2 ≤ t))

lemma iic_eq (T : ℝ) : modularLengths ∩ Set.Iic T = modularLengths ∩ Set.Icc 0 T := by
  ext l
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, pos_of_mem h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.2⟩

lemma upto (T : ℝ) : (modularLengths ∩ Set.Iic T).Finite ∧
    ((modularLengths ∩ Set.Iic T).ncard : ℝ) ≤ Real.exp (T / 2) := by
  rw [iic_eq]
  rcases lt_or_ge T 0 with hT | hT
  · rw [Set.Icc_eq_empty (by linarith)]
    simp [Real.exp_nonneg]
  · refine ⟨by rw [inter_eq le_rfl hT]; exact (Finset.finite_toSet _).image _, ?_⟩
    rw [ncard_eq le_rfl hT]
    have hc : 2 * Real.cosh (T / 2) ≤ Real.exp (T / 2) + 1 := by
      rw [Real.cosh_eq]
      have : Real.exp (-(T / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have f1 := Nat.floor_le (by positivity : 0 ≤ 2 * Real.cosh (T / 2))
    have h3 : ⌊2 * Real.cosh (T / 2)⌋₊ + 1 - max 3 ⌈2 * Real.cosh (0 / 2)⌉₊
        ≤ ⌊2 * Real.cosh (T / 2)⌋₊ - 1 := by
      have := le_max_left 3 ⌈2 * Real.cosh (0 / 2)⌉₊
      omega
    have h1 : 1 ≤ ⌊2 * Real.cosh (T / 2)⌋₊ :=
      Nat.le_floor (by push_cast; linarith [Real.one_le_cosh (T / 2)])
    calc _ ≤ ((⌊2 * Real.cosh (T / 2)⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast h3
      _ ≤ _ := by rw [Nat.cast_sub h1]; push_cast; linarith

lemma gap {l : ℝ} (hl : l ∈ modularLengths) :
    modularLengths ∩ Set.Ioo (l - 2 * Real.exp (-l / 2)) l = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro m ⟨hm, h1, h2⟩
  have hm0 := pos_of_mem hm
  rw [lengths_eq] at hl hm
  obtain ⟨t, ht, rfl⟩ := hl
  obtain ⟨s, hs, rfl⟩ := hm
  have ct := cosh_len_half (t := t) (by exact_mod_cast (by omega : 2 ≤ t))
  have cs := cosh_len_half (t := s) (by exact_mod_cast (by omega : 2 ≤ s))
  change len s < len t at h2
  change len t - 2 * Real.exp (-len t / 2) < len s at h1
  change 0 ≤ len s at hm0
  generalize len s = x at *
  generalize len t = y at *
  have hst : (s : ℝ) + 1 ≤ t := by
    have : Real.cosh (x / 2) < Real.cosh (y / 2) := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have : (s : ℝ) < t := by linarith
    exact_mod_cast this

  have e1 : Real.exp (y / 2) - Real.exp (x / 2) ≤ (y / 2 - x / 2) * Real.exp (y / 2) := by
    have := Real.add_one_le_exp (x / 2 - y / 2)
    have h3 : Real.exp (x / 2) = Real.exp (x / 2 - y / 2) * Real.exp (y / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    nlinarith [Real.exp_pos (y / 2)]
  have e2 : Real.exp (-(y / 2)) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-y / 2) * Real.exp (y / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  rw [Real.cosh_eq] at ct cs
  have e4 : 1 ≤ (y / 2 - x / 2) * Real.exp (y / 2) := by linarith
  have e5 : (y / 2 - x / 2) * Real.exp (y / 2) < Real.exp (-y / 2) * Real.exp (y / 2) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  linarith

end P496406

open P496406 in
theorem OMA.solution : type_of% @OMA.S_mo_496406_c2.main := by
  refine ⟨lengths_eq, fun L δ hL hδ => ⟨?_, count hL (by linarith)⟩, upto, fun l hl => gap hl⟩
  rw [inter_eq hL (by linarith)]
  exact (Finset.finite_toSet _).image _
