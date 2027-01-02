import OMAStatements.S_mo_499217_c2
import Mathlib

open OMA.S_mo_499217_c2 Matrix

namespace SDP


variable {n : ℕ} [NeZero n]

lemma le_sub_iff (i d : Fin n) : i - d ≤ i ↔ d ≤ i := by
  rw [Fin.le_def, Fin.le_def, Fin.sub_def]
  have h1 := i.isLt
  have h2 := d.isLt
  simp only
  constructor
  · intro h
    by_contra hc
    have : n - d.val + i.val < n := by omega
    rw [Nat.mod_eq_of_lt this] at h; omega
  · intro h
    have : n - d.val + i.val = (i.val - d.val) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- reindex a double sum by cyclic diagonals -/
lemma sum_diag (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, f i j = ∑ d, ∑ i, f i (i - d) := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun d i => f i (i - d))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Equiv.sum_comp (Equiv.subLeft i) (f i)).symm

lemma sgn_count (d : Fin n) :
    ∑ i : Fin n, (if d ≤ i then (1 : ℝ) else -1) = n - 2 * d.val := by
  have h1 : ∀ i : Fin n, (if d ≤ i then (1 : ℝ) else -1) = 1 - 2 * (if i < d then 1 else 0) := by
    intro i
    by_cases h : d ≤ i
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]; norm_num
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  have : (Finset.univ.filter fun i : Fin n => i < d).card = d.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [this]; simp

lemma skew_entry {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (ha : ∀ i j, A i j = if j ≤ i then a (i - j) else -a (i - j)) (i d : Fin n) :
    A i (i - d) = (if d ≤ i then 1 else -1) * a d := by
  rw [ha, sub_sub_cancel]
  by_cases h : d ≤ i
  · rw [if_pos ((le_sub_iff i d).2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h ((le_sub_iff i d).1 h')), if_neg h]; ring

lemma skew_sum {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (ha : ∀ i j, A i j = if j ≤ i then a (i - j) else -a (i - j)) :
    ∑ i, ∑ j, A i j = ∑ d : Fin n, (n - 2 * d.val) * a d := by
  rw [sum_diag (fun i j => A i j)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_congr rfl fun i _ => skew_entry ha i d, ← Finset.sum_mul, sgn_count]

lemma quad_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (h : M.PosSemidef) (v : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * M i j := by
  have := h.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum] at this
  refine this.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- Dual certificates give the lower bound `1`. -/
lemma lower_of_cert (D : Fin n → ℚ) (L : Fin n → Fin n → ℚ) (X : Fin n → Fin n → ℚ)
    (hX : ∀ i j, X i j = ∑ k, D k * L k i * L k j) (hD : ∀ k, 0 ≤ D k)
    (hc : ∀ d : Fin n, ∑ i, X i (i - d) = if d = 0 then 1 else 0)
    (hs : ∀ d : Fin n, ∑ i : Fin n, (if d ≤ i then 1 else -1) * X i (i - d) * n = n - 2 * d.val)
    (A B : Matrix (Fin n) (Fin n) ℝ) (h : Feasible A B) : 1 ≤ objective A := by
  obtain ⟨⟨a, ha⟩, ⟨b, rfl⟩, h1, h2⟩ := h
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have e1 : 0 ≤ ∑ i, ∑ j, (X i j : ℝ) * (A - circulant b) i j := by
    have : ∑ i, ∑ j, (X i j : ℝ) * (A - circulant b) i j =
        ∑ k, (D k : ℝ) * ∑ i, ∑ j, (L k i : ℝ) * (L k j : ℝ) * (A - circulant b) i j := by
      simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hX]; push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (by exact_mod_cast hD k) (quad_nonneg h1 fun i => (L k i : ℝ))
  have e2 : ∑ i, ∑ j, (X i j : ℝ) * A i j = objective A := by
    rw [objective, skew_sum ha, sum_diag, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eq_div_iff hn.ne', Finset.sum_mul]
    have := hs d
    have h3 : ∑ i : Fin n, (if d ≤ i then (1 : ℝ) else -1) * (X i (i - d) : ℝ) * n = n - 2 * d.val := by
      have h4 := congrArg (fun q : ℚ => (q : ℝ)) this
      push_cast at h4
      convert h4 using 4
      split_ifs <;> simp
    rw [← h3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [skew_entry ha]; ring
  have e3 : ∑ i, ∑ j, (X i j : ℝ) * circulant b i j = b 0 := by
    rw [sum_diag]
    have : ∀ d : Fin n, ∑ i, (X i (i - d) : ℝ) * circulant b i (i - d) = if d = 0 then b d else 0 := by
      intro d
      have h3 : ∑ i : Fin n, (X i (i - d) : ℝ) = if d = 0 then 1 else 0 := by
        have h4 := congrArg (fun q : ℚ => (q : ℝ)) (hc d)
        push_cast at h4
        rw [h4]; split_ifs <;> simp
      simp only [circulant_apply, sub_sub_cancel]
      rw [← Finset.sum_mul, h3]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun d _ => this d]; simp
  have e4 : 1 ≤ b 0 := by
    have := h2.diag_nonneg (i := (0 : Fin n))
    simp [circulant_apply] at this
    linarith
  have e5 : ∑ i, ∑ j, (X i j : ℝ) * (A - circulant b) i j = objective A - b 0 := by
    rw [← e2, ← e3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sub_apply]; ring
  linarith

lemma low1 (A B : Matrix (Fin 1) (Fin 1) ℝ) (h : Feasible A B) : 1 ≤ objective A :=
  lower_of_cert ![1] ![![1]] _ (fun _ _ => rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) A B h

lemma low2 (A B : Matrix (Fin 2) (Fin 2) ℝ) (h : Feasible A B) : 1 ≤ objective A :=
  lower_of_cert ![1/2, 1/2] ![![1, 0], ![0, 1]] _ (fun _ _ => rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) A B h

lemma low3 (A B : Matrix (Fin 3) (Fin 3) ℝ) (h : Feasible A B) : 1 ≤ objective A :=
  lower_of_cert ![1/2, 7/36, 5/28] ![![1, 1/3, -1/3], ![0, 1, 2/7], ![0, 0, 1]] _
    (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) A B h

lemma low4 (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : Feasible A B) : 1 ≤ objective A :=
  lower_of_cert ![1/3, 7/48, 5/42, 1/10]
    ![![1, 1/4, 0, -3/4], ![0, 1, 4/7, 3/7], ![0, 0, 1, 2/5], ![0, 0, 0, 1]] _
    (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) A B h

lemma low5 (A B : Matrix (Fin 5) (Fin 5) ℝ) (h : Feasible A B) : 1 ≤ objective A :=
  lower_of_cert ![17/48, 547/6800, 1721/26256, 543/13768, 7753/156384]
    ![![1, 22/85, 9/85, -14/85, -72/85], ![0, 1, 359/547, 386/547, 734/1641],
      ![0, 0, 1, 825/1721, 761/1721], ![0, 0, 0, 1, -443/3258], ![0, 0, 0, 0, 1]] _
    (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) A B h

lemma low6 (A B : Matrix (Fin 6) (Fin 6) ℝ) (h : Feasible A B) : 1 ≤ objective A :=
  lower_of_cert ![43/120, 81/1720, 311/7290, 913/37320, 413/36520, 977/148680]
    ![![1, 12/43, 5/43, 0, -10/43, -40/43], ![0, 1, 155/243, 215/243, 163/243, 50/243],
      ![0, 0, 1, 110/311, 455/622, 707/1244], ![0, 0, 0, 1, 100/913, 915/913],
      ![0, 0, 0, 0, 1, 853/2478], ![0, 0, 0, 0, 0, 1]] _
    (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) A B h

/-- the cosine polynomial -/
noncomputable def P (n : ℕ) (t : ℝ) : ℝ :=
  1 + ∑ d ∈ Finset.Ico 1 n, (1 - 2 * (d : ℝ) / n) * Real.cos (d * t)

noncomputable def s (n : ℕ) (t : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 1 else (Real.cos (d * t) - Real.cos (((n : ℝ) - d) * t)) / 2

noncomputable def r (n : ℕ) (t : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else -(Real.cos (d * t) + Real.cos (((n : ℝ) - d) * t)) / 2

lemma sum_s (t : ℝ) : ∑ d : Fin n, ((n : ℝ) - 2 * d.val) * s n t d.val = n * P n t := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Fin.sum_univ_eq_sum_range (fun d => ((n : ℝ) - 2 * d) * s n t d) n,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn1]
  have h1 : ∑ d ∈ Finset.Ico 1 n, ((n : ℝ) - 2 * d) * Real.cos (((n : ℝ) - d) * t) =
      - ∑ d ∈ Finset.Ico 1 n, ((n : ℝ) - 2 * d) * Real.cos (d * t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun d => n - d) (fun d => n - d) ?_ ?_ ?_ ?_ ?_
    · intro d hd; have := Finset.mem_Ico.1 hd; exact Finset.mem_Ico.2 (by omega)
    · intro d hd; have := Finset.mem_Ico.1 hd; exact Finset.mem_Ico.2 (by omega)
    · intro d hd; have := Finset.mem_Ico.1 hd; omega
    · intro d hd; have := Finset.mem_Ico.1 hd; omega
    intro d hd
    have : d ≤ n := (Finset.mem_Ico.1 hd).2.le
    push_cast [Nat.cast_sub this]
    ring
  have h2 : ∑ d ∈ Finset.Ico (0 + 1) n, ((n : ℝ) - 2 * d) * s n t d =
      ∑ d ∈ Finset.Ico 1 n, ((n : ℝ) - 2 * d) * Real.cos (d * t) := by
    have : ∑ d ∈ Finset.Ico (0 + 1) n, ((n : ℝ) - 2 * d) * s n t d =
      (∑ d ∈ Finset.Ico 1 n, ((n : ℝ) - 2 * d) * Real.cos (d * t) -
        ∑ d ∈ Finset.Ico 1 n, ((n : ℝ) - 2 * d) * Real.cos (((n : ℝ) - d) * t)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      have : d ≠ 0 := by have := (Finset.mem_Ico.1 hd).1; omega
      rw [s, if_neg this]; ring
    rw [this, h1]; ring
  rw [h2, P, mul_add, Finset.mul_sum]
  congr 1
  · simp [s]
  · refine Finset.sum_congr rfl fun d _ => ?_
    field_simp

lemma r_bound (t : ℝ) (d : ℕ) : |r n t d| ≤ 1 := by
  unfold r
  split_ifs
  · simp
  · have h1 := Real.cos_le_one (d * t)
    have h2 := Real.neg_one_le_cos (d * t)
    have h3 := Real.cos_le_one (((n : ℝ) - d) * t)
    have h4 := Real.neg_one_le_cos (((n : ℝ) - d) * t)
    rw [abs_le]; constructor <;> linarith

/-- difference of the two structured matrices is the positive Toeplitz kernel `cos ((i-j)t)` -/
lemma diff_entry (t : ℝ) (i j : Fin n) :
    (if j ≤ i then s n t (i - j).val else -s n t (i - j).val) - r n t (i - j).val =
      Real.cos (i.val * t) * Real.cos (j.val * t) + Real.sin (i.val * t) * Real.sin (j.val * t) := by
  rw [← Real.cos_sub]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : j ≤ i
  · have h' : j.val ≤ i.val := h
    have hv : (i - j).val = i.val - j.val := Fin.sub_val_of_le h
    rw [if_pos h, hv]
    by_cases h0 : i.val - j.val = 0
    · have : i.val = j.val := by omega
      simp [s, r, this]
    · rw [s, r, if_neg h0, if_neg h0, Nat.cast_sub h', ← sub_mul]; ring
  · have h' : i.val < j.val := not_le.1 h
    have hv : (i - j).val = n - (j.val - i.val) := by
      rw [Fin.sub_def]; simp only
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h0 : n - (j.val - i.val) ≠ 0 := by omega
    rw [if_neg h, hv, s, r, if_neg h0, if_neg h0, Nat.cast_sub (by omega), Nat.cast_sub h'.le,
      sub_sub_cancel, ← sub_mul, ← Real.cos_neg ((i.val - j.val : ℝ) * t)]
    ring_nf

lemma r_symm (t : ℝ) (i j : Fin n) : r n t (i - j).val = r n t (j - i).val := by
  have hi := i.isLt
  have hj := j.isLt
  have key : ∀ i j : Fin n, j < i → r n t (i - j).val = r n t (j - i).val := by
    intro i j h
    have hi := i.isLt
    have h' : j.val < i.val := h
    have hv : (i - j).val = i.val - j.val := Fin.sub_val_of_le h.le
    have hw : (j - i).val = n - (i.val - j.val) := by
      rw [Fin.sub_def]; simp only
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h0 : n - (i.val - j.val) ≠ 0 := by omega
    have h1 : i.val - j.val ≠ 0 := by omega
    rw [hv, hw, r, r, if_neg h0, if_neg h1, Nat.cast_sub (show i.val - j.val ≤ n by omega), sub_sub_cancel]; ring
  rcases lt_trichotomy i j with h | h | h
  · exact (key j i h).symm
  · rw [h]
  · exact key i j h

lemma below (t : ℝ) (ht : P n t < 0) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, Feasible A B ∧ objective A < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / (2 * n) ∧ 2 * n * e ≤ -P n t / 2 := by
    refine ⟨min (1 / (2 * n)) (-P n t / (4 * n)), lt_min (by positivity)
      (div_pos (by linarith) (by positivity)), min_le_left _ _, ?_⟩
    have := min_le_right (1 / (2 * (n : ℝ))) (-P n t / (4 * n))
    calc 2 * n * min (1 / (2 * (n : ℝ))) (-P n t / (4 * n)) ≤ 2 * n * (-P n t / (4 * n)) := by gcongr
      _ = -P n t / 2 := by field_simp; ring
  set q : ℝ := 1 + 2 * n * e ^ 2 with hq
  let a : Fin n → ℝ := fun d => (if d = 0 then q else 0) + e * s n t d.val
  let b : Fin n → ℝ := fun d => (if d = 0 then q else 0) + e * r n t d.val
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j ≤ i then a (i - j) else -a (i - j)
  have hA : ∀ i j, A i j = if j ≤ i then a (i - j) else -a (i - j) := fun i j => rfl
  have hB : ∀ i j, circulant b i j = (if i = j then q else 0) + e * r n t (i - j).val := by
    intro i j; simp [circulant_apply, b, sub_eq_zero]
  refine ⟨A, circulant b, ⟨⟨a, hA⟩, ⟨b, rfl⟩, ?_, ?_⟩, ?_⟩
  · have h1 : ∀ i j, (A - circulant b) i j = e *
        (Real.cos (i.val * t) * Real.cos (j.val * t) + Real.sin (i.val * t) * Real.sin (j.val * t)) := by
      intro i j
      rw [← diff_entry, Matrix.sub_apply, hA]
      by_cases h : j ≤ i
      · rw [if_pos h, if_pos h]; simp only [circulant_apply, a, b]; ring
      · have h0 : i - j ≠ 0 := by rw [sub_ne_zero]; rintro rfl; exact h le_rfl
        rw [if_neg h, if_neg h]; simp only [circulant_apply, a, b, if_neg h0]; ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j; rw [conjTranspose_apply, star_trivial, h1, h1]; ring
    · intro x
      have : star x ⬝ᵥ (A - circulant b) *ᵥ x =
          e * ((∑ i, x i * Real.cos (i.val * t)) ^ 2 + (∑ i, x i * Real.sin (i.val * t)) ^ 2) := by
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        simp only [star_trivial, dotProduct, mulVec, h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [this]; positivity
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      rw [conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.sub_apply, hB, hB, r_symm]
      simp [Matrix.single_apply, eq_comm, and_comm]
    · intro x
      have h1 : star x ⬝ᵥ (circulant b - Matrix.single 0 0 (1 : ℝ)) *ᵥ x =
          q * ∑ i, x i ^ 2 + e * (∑ i, ∑ j, x i * x j * r n t (i - j).val) - x 0 ^ 2 := by
        have h2 : x 0 ^ 2 = ∑ i, ∑ j, x i * x j * (Matrix.single 0 0 (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ) i j := by
          rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
          · simp [sq]
          · intro j _ hj; simp [Matrix.single_apply, hj.symm]
          · simp
          · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; simp [Matrix.single_apply, hi.symm]
          · simp
        have h3 : q * ∑ i, x i ^ 2 = ∑ i, ∑ j, x i * x j * (if i = j then q else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp; ring
        rw [h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.sub_apply, hB]; ring
      rw [h1]
      set u := |x 0| with hu
      set w := ∑ i ∈ Finset.univ.erase (0 : Fin n), |x i| with hw
      have hsum : ∑ i, |x i| = u + w := (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      have hw0 : 0 ≤ w := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h4 : ∑ i, x i ^ 2 = u ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin n), |x i| ^ 2 := by
        rw [hu, Finset.add_sum_erase _ (fun i => |x i| ^ 2) (Finset.mem_univ _)]
        simp
      have h5 : w ^ 2 / n ≤ ∑ i ∈ Finset.univ.erase (0 : Fin n), |x i| ^ 2 := by
        rw [div_le_iff₀ hn, mul_comm]
        refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase (0 : Fin n)) (f := fun i => |x i|)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
        have : (Finset.univ.erase (0 : Fin n)).card ≤ n := by
          refine (Finset.card_le_univ _).trans (by simp)
        exact_mod_cast this
      have h6 : -((u + w) ^ 2 - u ^ 2) ≤ ∑ i, ∑ j, x i * x j * r n t (i - j).val := by
        have h7 : ∀ i j : Fin n, -(|x i| * |x j| - if i = 0 ∧ j = 0 then u ^ 2 else 0) ≤
            x i * x j * r n t (i - j).val := by
          intro i j
          by_cases h : i = 0 ∧ j = 0
          · obtain ⟨rfl, rfl⟩ := h
            simp [r, hu]; rw [← sq]
          · rw [if_neg h, sub_zero]
            have : |x i * x j * r n t (i - j).val| ≤ |x i| * |x j| := by
              rw [abs_mul, abs_mul]
              exact mul_le_of_le_one_right (by positivity) (r_bound t _)
            exact (abs_le.1 this).1
        have h8 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h7 i j
        refine le_trans (le_of_eq ?_) h8
        simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul_sum, hsum]
        congr 2
        · ring
        · rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0] <;> simp +contextual
      have h9 : x 0 ^ 2 = u ^ 2 := by rw [hu, sq_abs]
      have hq1 : 1 ≤ q := by rw [hq]; nlinarith [mul_pos hn (pow_pos he0 2)]
      rw [h9, h4]
      have g1 : q * (u ^ 2 + w ^ 2 / n) ≤
          q * (u ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin n), |x i| ^ 2) := by gcongr
      have g2 := mul_le_mul_of_nonneg_left h6 he0.le
      have g3 : w ^ 2 / n ≤ q * (w ^ 2 / n) := le_mul_of_one_le_left (by positivity) hq1
      have g4 : e * w ^ 2 ≤ 1 / (2 * n) * w ^ 2 := by gcongr
      have g5 : 0 ≤ 1 / (2 * n) * (2 * n * e * u - w) ^ 2 := by positivity
      have g6 : 1 / (2 * n) * (2 * n * e * u - w) ^ 2 =
          2 * n * e ^ 2 * u ^ 2 - 2 * e * u * w + 1 / (2 * n) * w ^ 2 := by field_simp; ring
      have g7 : w ^ 2 / n = 1 / (2 * n) * w ^ 2 + 1 / (2 * n) * w ^ 2 := by field_simp; ring
      have g8 : q * (u ^ 2 + w ^ 2 / n) = u ^ 2 + 2 * n * e ^ 2 * u ^ 2 + q * (w ^ 2 / n) := by
        rw [hq]; ring
      nlinarith
  · have h1 : objective A = q + e * P n t := by
      rw [objective, skew_sum hA, div_eq_iff hn.ne']
      simp only [a, mul_add, Finset.sum_add_distrib]
      have : ∑ d : Fin n, ((n : ℝ) - 2 * d.val) * (e * s n t d.val) = e * (n * P n t) := by
        rw [← sum_s, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [this, Finset.sum_eq_single 0] <;> simp +contextual
      ring
    rw [h1, hq]
    have h2 : e * (2 * n * e) ≤ e * (-P n t / 2) := by gcongr
    nlinarith [mul_neg_of_pos_of_neg he0 ht]

/-- closed form of the cosine polynomial -/
lemma closed (m : ℕ) (t : ℝ) (β : ℝ) :
    2 * (1 - Real.cos t) * ∑ d ∈ Finset.range (m + 1), (1 - β * d) * Real.cos (d * t) =
      Real.cos (m * t) - Real.cos ((m + 1) * t) + 1 - Real.cos t
      - β * ((m + 1) * (Real.cos (m * t) - Real.cos ((m + 1) * t)) + Real.cos ((m + 1) * t) - 1) := by
  induction m with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have h1 : Real.cos ((k : ℝ) * t) = Real.cos ((k + 1) * t) * Real.cos t + Real.sin ((k + 1) * t) * Real.sin t := by
      rw [← Real.cos_sub]; ring_nf
    have h2 : Real.cos (((k : ℝ) + 1 + 1) * t) =
        Real.cos ((k + 1) * t) * Real.cos t - Real.sin ((k + 1) * t) * Real.sin t := by
      rw [← Real.cos_add]; ring_nf
    rw [h1, h2]; ring

set_option maxHeartbeats 1000000 in
lemma P_neg (hn : 7 ≤ n) : P n (5 * Real.pi / (2 * n)) < 0 := by
  set t := 5 * Real.pi / (2 * n) with ht
  have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpi := Real.pi_pos
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d4
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := closed m t (2 / ((m + 1 : ℕ) : ℝ))
  have h2 : ∑ d ∈ Finset.range (m + 1), (1 - 2 / ((m + 1 : ℕ) : ℝ) * d) * Real.cos (d * t) = P (m + 1) t := by
    rw [P, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun d _ => by ring
  rw [h2] at h1
  have hnt : ((m : ℝ) + 1) * t = Real.pi / 2 + 2 * Real.pi := by
    rw [ht]; push_cast at hn0 ⊢; field_simp; ring
  have h3 : Real.cos (((m : ℝ) + 1) * t) = 0 := by rw [hnt, Real.cos_add_two_pi, Real.cos_pi_div_two]
  have h4 : Real.cos ((m : ℝ) * t) = Real.sin t := by
    rw [show (m : ℝ) * t = (Real.pi / 2 - t) + 2 * Real.pi by linarith, Real.cos_add_two_pi,
      Real.cos_pi_div_two_sub]
  rw [h3, h4] at h1
  push_cast at h1 hn0 hn7
  have h5 : 2 * (1 - Real.cos t) * P (m + 1) t = 1 - Real.cos t - Real.sin t + 2 / ((m : ℝ) + 1) := by
    rw [h1]; field_simp; ring
  set u := t / 2 with hu
  have hu0 : 0 < u := by rw [hu, ht]; push_cast; positivity
  have hun : 1 / ((m : ℝ) + 1) = 4 * u / (5 * Real.pi) := by
    rw [hu, ht]; push_cast; field_simp; ring
  have hu1 : u ≤ 0.561 := by
    rw [hu, ht]; push_cast
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have hsn : u - u ^ 3 / 4 < Real.sin u := by
    have := Real.sin_gt_sub_cube hu0
    have := pow_pos hu0 3
    linarith
  have hsn2 : Real.sin u < u := Real.sin_lt hu0
  have hcs := Real.one_sub_sq_div_two_le_cos (x := u)
  have e1 : Real.cos t = 1 - 2 * Real.sin u ^ 2 := by
    rw [show t = 2 * u by rw [hu]; ring, Real.cos_two_mul, Real.cos_sq']; ring
  have e2 : Real.sin t = 2 * Real.sin u * Real.cos u := by
    rw [show t = 2 * u by rw [hu]; ring, Real.sin_two_mul]
  have e3 : 1 / ((m : ℝ) + 1) < 0.2548 * u := by
    rw [hun, div_lt_iff₀ (by positivity)]; nlinarith
  have hsp : 0 < u - u ^ 3 / 4 := by nlinarith [pow_pos hu0 3, pow_pos hu0 2]
  have e4 : (u - u ^ 3 / 4) * (1 - u ^ 2 / 2 - u) ≤ Real.sin u * (Real.cos u - Real.sin u) := by
    refine mul_le_mul hsn.le (by linarith) (by nlinarith) (by linarith)
  have e5 : 0.2548 * u ≤ (u - u ^ 3 / 4) * (1 - u ^ 2 / 2 - u) := by
    have f1 : 0.9213 ≤ 1 - u ^ 2 / 4 := by nlinarith
    have f2 : 0.2816 ≤ 1 - u ^ 2 / 2 - u := by nlinarith
    have f3 : 0.9213 * 0.2816 ≤ (1 - u ^ 2 / 4) * (1 - u ^ 2 / 2 - u) := by
      apply mul_le_mul f1 f2 (by norm_num) (by linarith)
    have : (u - u ^ 3 / 4) * (1 - u ^ 2 / 2 - u) = u * ((1 - u ^ 2 / 4) * (1 - u ^ 2 / 2 - u)) := by ring
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have e6 : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
  have h6 : 2 * (1 - Real.cos t) * P (m + 1) t < 0 := by
    have e7 : Real.sin u * (Real.cos u - Real.sin u) = Real.sin u * Real.cos u - Real.sin u ^ 2 := by ring
    rw [h5, e1, e2, e6]; linarith
  have h7 : 0 < 2 * (1 - Real.cos t) := by
    rw [e1]; have : 0 < Real.sin u := by linarith
    have h8 := pow_pos this 2
    clear_value u t; linarith only [h8]
  exact (pos_iff_neg_of_mul_neg h6).1 h7

lemma triv : Feasible (1 : Matrix (Fin n) (Fin n) ℝ) 1 ∧ objective (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨⟨⟨fun d => if d = 0 then 1 else 0, ?_⟩, ⟨Pi.single 0 1, by simp⟩, ?_, ?_⟩, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, sub_eq_zero]
  · rw [sub_self]; exact Matrix.PosSemidef.zero
  · have : (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.single 0 0 1 =
        Matrix.diagonal (fun i => if i = 0 then 0 else 1) := by
      ext i j
      by_cases h : i = j
      · subst h; by_cases h0 : i = 0
        · subst h0; simp
        · simp [h0, Matrix.single_apply, Ne.symm h0]
      · simp only [Matrix.sub_apply, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h,
          Matrix.single_apply]
        rw [if_neg]; · simp
        rintro ⟨rfl, rfl⟩; exact h rfl
    rw [this]
    refine Matrix.PosSemidef.diagonal fun i => ?_
    dsimp only; split_ifs <;> simp
  · simp [objective, Matrix.one_apply, hn.ne']

lemma least_of (h : ∀ A B : Matrix (Fin n) (Fin n) ℝ, Feasible A B → 1 ≤ objective A) :
    IsLeast (values n) 1 := by
  refine ⟨⟨1, 1, triv⟩, ?_⟩
  rintro y ⟨A, B, h1, rfl⟩
  exact h A B h1

lemma least_small (hn : n ≤ 6) : IsLeast (values n) 1 := by
  refine least_of fun A B h => ?_
  have h0 : n ≠ 0 := NeZero.ne n
  interval_cases n
  · exact absurd rfl h0
  · exact low1 A B h
  · exact low2 A B h
  · exact low3 A B h
  · exact low4 A B h
  · exact low5 A B h
  · exact low6 A B h

lemma nonneg_of_least (h : IsLeast (values n) 1) (t : ℝ) : 0 ≤ P n t := by
  by_contra hc
  obtain ⟨A, B, h1, h2⟩ := below t (not_le.1 hc)
  exact absurd (h.2 ⟨A, B, h1, rfl⟩) (not_le.2 h2)

lemma small_of_nonneg (h : ∀ t, 0 ≤ P n t) : n ≤ 6 := by
  by_contra hc
  exact absurd (h _) (not_le.2 (P_neg (by omega)))

end SDP

theorem OMA.solution : type_of% @OMA.S_mo_499217_c2.main := by
  intro n _
  exact ⟨SDP.triv, ⟨fun h => SDP.small_of_nonneg (SDP.nonneg_of_least h), SDP.least_small⟩,
    ⟨SDP.nonneg_of_least, fun h => SDP.least_small (SDP.small_of_nonneg h)⟩⟩
