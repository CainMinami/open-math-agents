import OMAReductions.R_arxiv_2609_39917_R1

/-!
# arxiv-2609.39917.R1.H1: the case of at most one row

With `m ≤ 1` every fiber is the fiber of one row `r` (the sum of the rows) over one integer, and
unimodularity puts the entries of `r` in `{-1, 0, 1}`. The fiber over the mean is nonempty. If
two entries of `r` cancel (a zero entry counts), that fiber is infinite. Otherwise the row is
`σ (1, …, 1)`: with no columns every fiber has at most one point, and else the fiber has
`C(p + L, p)` points (stars and bars, `n = p + 1`). The logarithm of this count lies below its
tangent line at the mean; summing the tangent bounds against the weights gives the claim.
-/

namespace OMA.W7_arxiv_2609_39917

open scoped BigOperators ENNReal
open Finset

noncomputable def cnt {n : ℕ} (r : Fin n → ℤ) (k : ℤ) : ℝ≥0∞ :=
  ({y : Fin n → ℕ | ∑ j, r j * y j = k} : Set _).encard.toENNReal

theorem single_row {ι : Type} {n : ℕ} (r : Fin n → ℤ) (A : ι → ℤ) (b : ι) (w : ι → ℝ)
    (hr : ∀ j, r j = -1 ∨ r j = 0 ∨ r j = 1) (hw0 : ∀ a, 0 ≤ w a) (hw1 : HasSum w 1)
    (hwb : HasSum (fun a => w a * A a) (A b))
    (hne : ∀ a, 0 < w a → ∃ y : Fin n → ℕ, ∑ j, r j * y j = A a) (s : Finset ι) :
    ∏ a ∈ s, cnt r (A a) ^ w a ≤ cnt r (A b) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℕ, ∑ j, r j * y j = A b := by
    by_cases h : ∃ j, 0 < r j * A b
    · obtain ⟨j, hj⟩ := h
      refine ⟨Pi.single j (r j * A b).toNat, ?_⟩
      simp [Pi.single_apply]
      rcases hr j with h | h | h <;> simp [h] at hj ⊢ <;> omega
    · push_neg at h
      have : (A b : ℝ) * A b ≤ 0 := hasSum_le (fun a => ?_) (hwb.mul_right _) hasSum_zero
      · have h0 : (A b : ℝ) = 0 := mul_self_eq_zero.mp (this.antisymm (mul_self_nonneg _))
        exact ⟨0, by simpa [eq_comm] using h0⟩
      rcases (hw0 a).eq_or_lt with h' | h'
      · simp [← h']
      obtain ⟨y, hy⟩ := hne a h'
      have : A a * A b ≤ 0 := by
        rw [← hy, sum_mul]
        exact sum_nonpos fun j _ => by
          rw [mul_right_comm]
          exact mul_nonpos_of_nonpos_of_nonneg (h j) (by positivity)
      rw [mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos h'.le (mod_cast this)
  by_cases hk : ∃ j k, r j + r k = 0
  · obtain ⟨j, k, hk⟩ := hk
    let z : Fin n → ℕ := Pi.single j 1 + Pi.single k 1
    have hz : ∑ i, r i * z i = 0 := by simp [z, mul_add, sum_add_distrib, Pi.single_apply, hk]
    rw [cnt.eq_def r (A b), Set.Infinite.encard_eq]
    · exact le_top
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => y + t • z) (fun t u h => ?_)
      fun t => ?_
    · have := congrFun h j
      simp [z, Pi.single_apply] at this
      split_ifs at this <;> omega
    · simp [mul_add, sum_add_distrib, mul_left_comm _ (t : ℤ), ← mul_sum, hy, hz]
  push_neg at hk
  rcases n with _ | p
  · refine (prod_le_one' fun a _ => ENNReal.rpow_le_one ?_ (hw0 a)).trans ?_
    all_goals rw [cnt, ← ENat.toENNReal_one, ENat.toENNReal_le]
    · exact Set.encard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton
    · exact Set.one_le_encard_iff_nonempty.mpr ⟨y, hy⟩
  have hall : ∀ j, r j = r 0 := fun j => by
    have := hk j 0
    have := hk j j
    have := hk 0 0
    rcases hr j with h | h | h <;> rcases hr 0 with h' | h' | h' <;> omega
  have hσ : r 0 * r 0 = 1 := by
    have := hk 0 0
    rcases hr 0 with h | h | h <;> simp [h] at this ⊢
  have hcount : ∀ k, (∃ y : Fin (p + 1) → ℕ, ∑ j, r j * y j = k) →
      ∃ L : ℕ, (L : ℤ) = r 0 * k ∧ cnt r k = (p + L).choose p := by
    rintro k ⟨y, rfl⟩
    have key (y : Fin (p + 1) → ℕ) : ∑ j, r j * y j = r 0 * (∑ j, y j : ℕ) := by
      simp [hall, mul_sum]
    refine ⟨∑ j, y j, by rw [key, ← mul_assoc, hσ, one_mul], ?_⟩
    have : {y' : Fin (p + 1) → ℕ | ∑ j, r j * y' j = ∑ j, r j * y j} =
        {y' | ∑ j, y' j = ∑ j, y j} := by
      ext y'
      simp only [Set.mem_setOf_eq, key, mul_right_inj' (left_ne_zero_of_mul_eq_one hσ),
        Nat.cast_inj]
    rw [cnt, this]
    refine (congrArg ENat.toENNReal
      (ENat.card_congr (Sym.equivNatSumOfFintype (Fin (p + 1)) _).symm)).trans ?_
    rw [ENat.card_eq_coe_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin, add_right_comm,
      Nat.add_sub_cancel, ← Nat.choose_symm_add, ENat.toENNReal_coe]
  obtain ⟨B, hB, hCB⟩ := hcount _ ⟨y, hy⟩
  have hpos (L : ℕ) : (0 : ℝ) < (p + L).choose p :=
    mod_cast Nat.choose_pos (Nat.le_add_right p L)
  have hlog (L : ℕ) : Real.log ((p + L).choose p) =
      ∑ j ∈ range p, Real.log (L + 1 + j) - Real.log p.factorial := by
    have : p.factorial * (p + L).choose p = ∏ j ∈ range p, (L + 1 + j) := by
      rw [add_comm p, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    rw [eq_sub_iff_add_eq', ← Real.log_mul (by positivity) (hpos L).ne',
      ← Real.log_prod fun j _ => by positivity]
    exact congrArg _ (mod_cast this)
  set c := ∑ j ∈ range p, 1 / ((B : ℝ) + 1 + j)
  have htan (L : ℕ) : Real.log ((p + L).choose p) ≤
      Real.log ((p + B).choose p) + c * (L - B) := by
    rw [hlog, hlog, sub_add_eq_add_sub, sum_mul, ← sum_add_distrib]
    refine sub_le_sub_right (sum_le_sum fun j _ => ?_) _
    have h := Real.log_le_sub_one_of_pos (x := ((L : ℝ) + 1 + j) / (B + 1 + j)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), div_sub_one (by positivity),
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at h
    rw [one_div_mul_eq_div]
    linarith
  let g : ι → ℝ := fun a => w a * (Real.log ((p + B).choose p) + c * (r 0 * A a - B))
  have hg : HasSum g (Real.log ((p + B).choose p)) := by
    have h2 := (hw1.mul_left (Real.log ((p + B).choose p) - c * B)).add
      ((hwb.mul_left (r 0 : ℝ)).mul_left c)
    rw [show (r 0 : ℝ) * A b = B by exact_mod_cast hB.symm, mul_one, sub_add_cancel] at h2
    exact h2.congr_fun fun a => by
      simp only [g]
      ring
  have key : ∀ a, 0 ≤ g a ∧ cnt r (A a) ^ w a ≤ ENNReal.ofReal (Real.exp (g a)) := by
    intro a
    rcases (hw0 a).eq_or_lt with h | h
    · simp [g, ← h]
    obtain ⟨L, hL, hCL⟩ := hcount _ (hne a h)
    have := mul_le_mul_of_nonneg_left (htan L) h.le
    rw [show (L : ℝ) = r 0 * A a by exact_mod_cast hL] at this
    refine ⟨(mul_nonneg h.le (Real.log_natCast_nonneg _)).trans this, ?_⟩
    rw [hCL, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (hpos L),
      Real.rpow_def_of_pos (hpos L), mul_comm]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr this)
  refine (prod_le_prod' fun a _ => (key a).2).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun a _ => (Real.exp_pos _).le, ← Real.exp_sum, hCB,
    ← ENNReal.ofReal_natCast, ← Real.exp_log (hpos B)]
  exact ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (sum_le_hasSum s (fun a _ => (key a).1) hg))

theorem solution_H1 : OMA.R_arxiv_2609_39917_R1.H1 := by
  intro m n hm M hU w b hw0 hw1 hwb
  have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr hm
  set r : Fin n → ℤ := fun j => ∑ i, M i j with hr
  have hfib (a : Fin m → ℤ) :
      ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal =
        cnt r (∑ i, a i) := by
    unfold cnt
    congr 2
    ext y
    have h1 : ∑ j, r j * y j = ∑ i, M.mulVec (fun j => (y j : ℤ)) i := by
      simp only [hr, sum_mul, Matrix.mulVec, dotProduct]
      exact sum_comm
    simp only [Set.mem_setOf_eq, h1]
    refine ⟨fun h => h ▸ rfl, fun h => funext fun i => ?_⟩
    simpa only [Fintype.sum_subsingleton _ i] using h
  split_ifs with h
  · exact bot_le
  simp only [hfib, ENNReal.rpow_eq_pow]
  refine iSup_le fun s =>
    single_row r (fun a : Fin m → ℤ => ∑ i, a i) b w (fun j => ?_) hw0 hw1 ?_ (fun a ha => ?_) s
  · rcases eq_or_ne (r j) 0 with h0 | h0
    · exact .inr (.inl h0)
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h0
    have h1 := Matrix.rank_submatrix_le (M.map fun x : ℤ => (x : ℚ)) (fun _ : Fin 1 => i)
      fun _ : Fin 1 => j
    have h2 := (M.map fun x : ℤ => (x : ℚ)).rank_le_height
    rw [Matrix.rank_of_det_ne_zero, Fintype.card_fin] at h1
    rw [show (M.map fun x : ℤ => (x : ℚ)).rank = 1 by omega] at hU
    · simpa [hr, Fintype.sum_subsingleton _ i] using
        hU ⟨_, Function.injective_of_subsingleton fun _ => i⟩
          ⟨_, Function.injective_of_subsingleton fun _ => j⟩
    · simpa
  · simpa [mul_sum] using hasSum_sum (s := univ) fun i _ => hwb i
  · exact Set.nonempty_of_encard_ne_zero fun h0 =>
      h ⟨a, ha, (hfib a).trans ((congrArg _ h0).trans ENat.toENNReal_zero)⟩

end OMA.W7_arxiv_2609_39917

theorem OMA.solution : OMA.R_arxiv_2609_39917_R1.H1 := OMA.W7_arxiv_2609_39917.solution_H1
