import OMAStatements.S_mo_490216_c2
import Mathlib

namespace Mo490216Proof

open OMA.S_mo_490216_c2
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical RealInnerProductSpace

/-! ### Part 1: Mixed-radix fat Cantor set `K ⊂ [0, 1]` avoiding `(1 / N m) ℤ` -/

/-- Base at stage `m`: `M m = 2 ^ (m + 3)`. -/
private def M (m : ℕ) : ℕ := 2 ^ (m + 3)

/-- Grid denominator at stage `m`: `N 0 = 1`, `N (m + 1) = M m * N m`. -/
private def N : ℕ → ℕ
  | 0 => 1
  | m + 1 => M m * N m

private lemma M_ge_eight (m : ℕ) : 8 ≤ M m := by
  unfold M
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma M_pos (m : ℕ) : 0 < M m := lt_of_lt_of_le (by norm_num) (M_ge_eight m)

private lemma N_pos (m : ℕ) : 0 < N m := by
  induction m with
  | zero => simp [N]
  | succ m ih => exact Nat.mul_pos (M_pos m) ih

private lemma N_pos_real (m : ℕ) : (0 : ℝ) < (N m : ℝ) :=
  Nat.cast_pos.mpr (N_pos m)

private lemma N_ge_pow (m : ℕ) : 8 ^ m ≤ N m := by
  induction m with
  | zero => simp [N]
  | succ m ih =>
      calc 8 ^ (m + 1) = 8 * 8 ^ m := by ring
        _ ≤ M m * N m := Nat.mul_le_mul (M_ge_eight m) ih
        _ = N (m + 1) := rfl

private lemma N_dvd_N_add (m k : ℕ) : N m ∣ N (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc]
      exact dvd_mul_of_dvd_right ih (M (m + k))

private lemma N_le_N_add (m k : ℕ) : N m ≤ N (m + k) :=
  Nat.le_of_dvd (N_pos (m + k)) (N_dvd_N_add m k)

private lemma inv_N_le_pow (m : ℕ) : ((N m : ℝ))⁻¹ ≤ (8⁻¹ : ℝ) ^ m := by
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (by exact_mod_cast N_ge_pow m)

private lemma inv_N_tendsto_nhdsGT :
    Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun m => inv_pos.mpr (N_pos_real m)⟩
  refine squeeze_zero (fun m => (inv_pos.mpr (N_pos_real m)).le) inv_N_le_pow ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Allowed mixed-radix digits at stage `m`: `1 ≤ d ≤ M m - 2`. -/
private abbrev Digit (m : ℕ) := {d : ℕ // 1 ≤ d ∧ d ≤ M m - 2}

private instance digitFinite (m : ℕ) : Finite (Digit m) := by
  refine Finite.of_injective (fun d : Digit m => (⟨d.1, by have := d.2.2; omega⟩ : Fin (M m))) ?_
  intro a b h; exact Subtype.ext (congr_arg Fin.val h)

private instance digitCompactSpace (m : ℕ) : CompactSpace (Digit m) :=
  Finite.compactSpace

/-- Mixed-radix evaluation `φ d = ∑' m, d m / N (m + 1)`. -/
private noncomputable def phi (d : ∀ m, Digit m) : ℝ :=
  ∑' m : ℕ, ((d m).1 : ℝ) / (N (m + 1) : ℝ)

private lemma phi_term_nonneg (d : ∀ m, Digit m) (m : ℕ) :
    0 ≤ ((d m).1 : ℝ) / (N (m + 1) : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (N_pos_real _).le

private lemma phi_term_le (d : ∀ m, Digit m) (m : ℕ) :
    ((d m).1 : ℝ) / (N (m + 1) : ℝ) ≤ (8⁻¹ : ℝ) ^ m := by
  have hle : ((d m).1 : ℝ) ≤ (M m : ℝ) := by
    have := (d m).2.2; exact_mod_cast (by omega : (d m).1 ≤ M m)
  have hN : (N (m + 1) : ℝ) = (M m : ℝ) * (N m : ℝ) := by simp [N]
  calc ((d m).1 : ℝ) / (N (m + 1) : ℝ)
      ≤ (M m : ℝ) / ((M m : ℝ) * (N m : ℝ)) := by
        rw [hN]; exact div_le_div_of_nonneg_right hle (by positivity)
    _ = ((N m : ℝ))⁻¹ := by
        have hM : (M m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos m).ne'
        field_simp
    _ ≤ (8⁻¹ : ℝ) ^ m := inv_N_le_pow m

private lemma phi_summable (d : ∀ m, Digit m) :
    Summable (fun m : ℕ => ((d m).1 : ℝ) / (N (m + 1) : ℝ)) :=
  Summable.of_nonneg_of_le (phi_term_nonneg d) (phi_term_le d)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma phi_continuous : Continuous phi := by
  refine continuous_tsum (fun m => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 8⁻¹) (by norm_num))
    (fun m d => by rw [Real.norm_eq_abs, abs_of_nonneg (phi_term_nonneg d m)]; exact phi_term_le d m)
  exact (continuous_of_discreteTopology (α := Digit m)
    (f := fun x : Digit m => (x.1 : ℝ) / (N (m + 1) : ℝ))).comp
    (continuous_apply (ι := ℕ) (A := fun m => Digit m) m)

/-- The mixed-radix fat Cantor set `K = range phi ⊆ [0, 1]`. -/
private def K : Set ℝ := Set.range phi

private lemma isCompact_K : IsCompact K := by
  rw [K, ← Set.image_univ]; exact isCompact_univ.image phi_continuous
private lemma isClosed_K : IsClosed K := isCompact_K.isClosed

/-- Telescoping tail bound: `∑' j, (M (m + j) - 1) / N (m + j + 1) = 1 / N m`. -/
private lemma partial_sum_max_digits (m L : ℕ) :
    ∑ j ∈ Finset.range L, ((M (m + j) - 1 : ℕ) : ℝ) / (N (m + j + 1) : ℝ) =
      ((N m : ℝ))⁻¹ - ((N (m + L) : ℝ))⁻¹ := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      have hM : 1 ≤ M (m + L) := M_pos (m + L)
      have hN1 : (N (m + L + 1) : ℝ) = (M (m + L) : ℝ) * (N (m + L) : ℝ) := by
        simp [N]
      have hNpos : (N (m + L) : ℝ) ≠ 0 := (N_pos_real _).ne'
      have hMpos : (M (m + L) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos _).ne'
      rw [Nat.cast_sub hM, Nat.cast_one, show m + (L + 1) = m + L + 1 by omega, hN1]
      field_simp
      ring

private lemma tsum_tail_bounds (d : ∀ m, Digit m) (m : ℕ) :
    ((N (m + 1) : ℝ))⁻¹ ≤ ∑' j : ℕ, ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ) ∧
    ∑' j : ℕ, ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ) ≤
      ((N m : ℝ))⁻¹ - ((N (m + 1) : ℝ))⁻¹ := by
  have hsum : Summable (fun j : ℕ => ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ)) :=
    (phi_summable d).comp_injective (add_right_injective m)
  constructor
  · have h0 : ((d m).1 : ℝ) / (N (m + 1) : ℝ) ≤
        ∑' j : ℕ, ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ) :=
      hsum.le_tsum 0 (fun j _ => phi_term_nonneg d (m + j))
    have hd1 : (1 : ℝ) ≤ ((d m).1 : ℝ) := by exact_mod_cast (d m).2.1
    calc ((N (m + 1) : ℝ))⁻¹ = 1 / (N (m + 1) : ℝ) := by rw [one_div]
      _ ≤ ((d m).1 : ℝ) / (N (m + 1) : ℝ) :=
          div_le_div_of_nonneg_right hd1 (N_pos_real _).le
      _ ≤ _ := h0
  · rw [hsum.tsum_eq_zero_add]
    have hsum1 : Summable (fun j : ℕ => ((d (m + (j + 1))).1 : ℝ) / (N (m + (j + 1) + 1) : ℝ)) :=
      hsum.comp_injective (add_left_injective 1)
    have htail_le : ∑' j : ℕ, ((d (m + (j + 1))).1 : ℝ) / (N (m + (j + 1) + 1) : ℝ) ≤
        ((N (m + 1) : ℝ))⁻¹ := by
      refine hsum1.tsum_le_of_sum_range_le (fun L => ?_)
      have hterm : ∀ j : ℕ, ((d (m + (j + 1))).1 : ℝ) / (N (m + (j + 1) + 1) : ℝ) ≤
          ((M (m + 1 + j) - 1 : ℕ) : ℝ) / (N (m + 1 + j + 1) : ℝ) := fun j => by
        have hidx : m + (j + 1) = m + 1 + j := by omega
        rw [hidx]
        have hd : (d (m + 1 + j)).1 ≤ M (m + 1 + j) - 1 := by
          have := (d (m + 1 + j)).2.2; omega
        exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (N_pos_real _).le
      calc ∑ j ∈ Finset.range L, ((d (m + (j + 1))).1 : ℝ) / (N (m + (j + 1) + 1) : ℝ)
          ≤ ∑ j ∈ Finset.range L, ((M (m + 1 + j) - 1 : ℕ) : ℝ) / (N (m + 1 + j + 1) : ℝ) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ((N (m + 1) : ℝ))⁻¹ - ((N (m + 1 + L) : ℝ))⁻¹ := partial_sum_max_digits (m + 1) L
        _ ≤ ((N (m + 1) : ℝ))⁻¹ := sub_le_self _ (inv_pos.mpr (N_pos_real _)).le
    have hd0 : ((d m).1 : ℝ) ≤ (M m : ℝ) - 2 := by
      have hM := M_ge_eight m
      have hd := (d m).2.2
      have hcast : ((M m - 2 : ℕ) : ℝ) = (M m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← hcast]; exact_mod_cast hd
    have hN1 : (N (m + 1) : ℝ) = (M m : ℝ) * (N m : ℝ) := by simp [N]
    have hfirst : ((d m).1 : ℝ) / (N (m + 1) : ℝ) ≤
        ((N m : ℝ))⁻¹ - 2 * ((N (m + 1) : ℝ))⁻¹ := by
      have hNpos : (N m : ℝ) ≠ 0 := (N_pos_real m).ne'
      have hMpos : (M m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos m).ne'
      calc ((d m).1 : ℝ) / (N (m + 1) : ℝ)
          ≤ ((M m : ℝ) - 2) / (N (m + 1) : ℝ) :=
            div_le_div_of_nonneg_right hd0 (N_pos_real _).le
        _ = ((N m : ℝ))⁻¹ - 2 * ((N (m + 1) : ℝ))⁻¹ := by
            rw [hN1]; field_simp
    have h0' : ((d (m + 0)).1 : ℝ) / (N (m + 0 + 1) : ℝ) = ((d m).1 : ℝ) / (N (m + 1) : ℝ) := by
      simp
    rw [h0']
    linarith

private lemma digit_congr {d : ∀ m, Digit m} {a b : ℕ} (h : a = b) : (d a).1 = (d b).1 := by
  subst h; rfl

private lemma K_subset_Ioo : K ⊆ Set.Ioo (0 : ℝ) 1 := by
  rintro _ ⟨d, rfl⟩
  have h := tsum_tail_bounds d 0
  have hphi : (∑' j : ℕ, ((d (0 + j)).1 : ℝ) / (N (0 + j + 1) : ℝ)) = phi d := by
    unfold phi; refine tsum_congr fun j => ?_; rw [digit_congr (Nat.zero_add j), Nat.zero_add]
  have hN0 : ((N 0 : ℝ))⁻¹ = 1 := by simp [N]
  rw [hphi, hN0] at h
  have hpos : (0 : ℝ) < ((N 1 : ℝ))⁻¹ := inv_pos.mpr (N_pos_real 1)
  exact ⟨lt_of_lt_of_le hpos h.1, lt_of_le_of_lt h.2 (by linarith)⟩

private lemma K_subset_Icc : K ⊆ Set.Icc (0 : ℝ) 1 :=
  K_subset_Ioo.trans Set.Ioo_subset_Icc_self

/-- **Key grid avoidance**: no point of `K` lies in `(1 / N m) ℤ` for any `m : ℕ`. -/
private lemma K_disjoint_grid {x : ℝ} (hx : x ∈ K) (m : ℕ) (k : ℤ) :
    x ≠ (k : ℝ) / (N m : ℝ) := by
  rcases hx with ⟨d, rfl⟩
  intro heq
  have hsplit := (phi_summable d).sum_add_tsum_nat_add m
  have hmul : (N m : ℝ) * phi d = (k : ℝ) := by
    rw [heq, mul_div_cancel₀ _ (N_pos_real m).ne']
  unfold phi at hmul
  rw [← hsplit, mul_add] at hmul
  -- First sum multiplied by `N m` is a natural number
  have hint : ∃ q : ℕ, (N m : ℝ) * ∑ j ∈ Finset.range m, ((d j).1 : ℝ) / (N (j + 1) : ℝ) = (q : ℝ) := by
    have hterm : ∀ j ∈ Finset.range m,
        ∃ c : ℕ, (N m : ℝ) * (((d j).1 : ℝ) / (N (j + 1) : ℝ)) = (c : ℝ) := by
      intro j hj
      have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
      have hdvd : N (j + 1) ∣ N m := by
        have := N_dvd_N_add (j + 1) (m - (j + 1))
        rwa [Nat.add_sub_of_le hjm] at this
      rcases hdvd with ⟨r, hr⟩
      refine ⟨(d j).1 * r, ?_⟩
      have hr' : (N m : ℝ) = (N (j + 1) : ℝ) * (r : ℝ) := by exact_mod_cast hr
      have hNpos : (N (j + 1) : ℝ) ≠ 0 := (N_pos_real _).ne'
      rw [hr']; field_simp; push_cast; ring
    choose c hc using hterm
    refine ⟨∑ j ∈ Finset.range m, if hj : j ∈ Finset.range m then c j hj else 0, ?_⟩
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj, hc j hj]
  rcases hint with ⟨q, hq⟩
  -- Tail multiplied by `N m` lies strictly in `(0, 1)`
  have hcomm_tail : (∑' i : ℕ, ((d (i + m)).1 : ℝ) / (N (i + m + 1) : ℝ)) =
      ∑' j : ℕ, ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ) :=
    tsum_congr fun j => by rw [digit_congr (Nat.add_comm j m), Nat.add_comm j m]
  rw [hcomm_tail] at hmul
  have htail := tsum_tail_bounds d m
  have htail_pos : 0 < (N m : ℝ) * ∑' j : ℕ, ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ) :=
    mul_pos (N_pos_real m) (lt_of_lt_of_le (inv_pos.mpr (N_pos_real _)) htail.1)
  have htail_lt1 : (N m : ℝ) * ∑' j : ℕ, ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ) < 1 := by
    have h1 := mul_le_mul_of_nonneg_left htail.2 (N_pos_real m).le
    rw [mul_sub, mul_inv_cancel₀ (N_pos_real m).ne'] at h1
    have hpos : 0 < (N m : ℝ) * ((N (m + 1) : ℝ))⁻¹ :=
      mul_pos (N_pos_real m) (inv_pos.mpr (N_pos_real _))
    linarith
  -- So `(q : ℤ) < k < (q : ℤ) + 1`, impossible!
  have hlt1 : ((q : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
  have hlt2 : (k : ℝ) < ((q + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hk1 : (q : ℤ) < k := by exact_mod_cast hlt1
  have hk2 : k < (q : ℤ) + 1 := by exact_mod_cast hlt2
  omega

private lemma zero_notMem_K : (0 : ℝ) ∉ K := fun h =>
  K_disjoint_grid h 0 0 (by simp [N])

private lemma K_empty_interior : interior K = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨r, hr_pos, hr_sub⟩
  have htend : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_nhdsWithin_iff.mp inv_N_tendsto_nhdsGT |>.1
  rcases Metric.tendsto_atTop.mp htend (r / 2) (half_pos hr_pos) with ⟨m, hm⟩
  have hNm : ((N m : ℝ))⁻¹ < r / 2 := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (N_pos_real m))] at this
    exact this
  let k : ℤ := ⌊(N m : ℝ) * x⌋
  have hdist : dist ((k : ℝ) / (N m : ℝ)) x < r := by
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : (k : ℝ) ≤ (N m : ℝ) * x := Int.floor_le _
    have h2 : (N m : ℝ) * x < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : 0 ≤ x - (k : ℝ) / (N m : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ (N_pos_real m)]; linarith
    have h4 : x - (k : ℝ) / (N m : ℝ) < ((N m : ℝ))⁻¹ := by
      rw [sub_lt_iff_lt_add, inv_eq_one_div, ← add_div, lt_div_iff₀ (N_pos_real m)]
      linarith [mul_comm x (N m : ℝ)]
    rw [abs_of_nonneg h3]
    linarith
  exact K_disjoint_grid (interior_subset (hr_sub (Metric.mem_ball.mpr hdist))) m k rfl

/-- Measure lower bound on every allowed level-`m` cylinder interval `[a, a + 1 / N m]`. -/
private lemma volume_K_inter_cylinder (m : ℕ) (p : ∀ j < m, Digit j) :
    let a : ℝ := ∑ j : Fin m, ((p j.1 j.2).1 : ℝ) / (N (j.1 + 1) : ℝ)
    ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) ≤ volume (K ∩ Set.Icc a (a + ((N m : ℝ))⁻¹)) := by
  intro a
  let I : Set ℝ := Set.Icc a (a + ((N m : ℝ))⁻¹)
  -- Express `a = A / N m` for a natural number `A`
  have ha_nat : ∃ A : ℕ, a = (A : ℝ) / (N m : ℝ) := by
    have hterm : ∀ j : Fin m, ∃ c : ℕ,
        ((p j.1 j.2).1 : ℝ) / (N (j.1 + 1) : ℝ) = (c : ℝ) / (N m : ℝ) := by
      intro j
      have hdvd : N (j.1 + 1) ∣ N m := by
        have := N_dvd_N_add (j.1 + 1) (m - (j.1 + 1))
        rwa [Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)] at this
      rcases hdvd with ⟨r, hr⟩
      refine ⟨(p j.1 j.2).1 * r, ?_⟩
      have hr' : (N m : ℝ) = (N (j.1 + 1) : ℝ) * (r : ℝ) := by exact_mod_cast hr
      rw [hr', Nat.cast_mul]
      have hpos : (N (j.1 + 1) : ℝ) ≠ 0 := (N_pos_real _).ne'
      have hr0 : (r : ℝ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr'; exact (N_pos_real m).ne' hr'
      field_simp
    choose c hc using hterm
    refine ⟨∑ j : Fin m, c j, ?_⟩
    change ∑ j : Fin m, ((p j.1 j.2).1 : ℝ) / (N (j.1 + 1) : ℝ) = _
    simp_rw [hc, ← Finset.sum_div, Nat.cast_sum]
  rcases ha_nat with ⟨A, hA⟩
  -- For each `k : ℕ`, define the `k`-th forbidden union inside `I`
  let Q (k : ℕ) : ℕ := N (m + k) / N m
  have hQ_mul : ∀ k : ℕ, N m * Q k = N (m + k) := fun k =>
    Nat.mul_div_cancel' (N_dvd_N_add m k)
  let Bad (k : ℕ) : Set ℝ :=
    ⋃ r ∈ Finset.range (Q k),
      (Set.Icc (((A * Q k + r : ℕ) : ℝ) / (N (m + k) : ℝ))
               (((A * Q k + r : ℕ) : ℝ) / (N (m + k) : ℝ) + ((N (m + k + 1) : ℝ))⁻¹) ∪
       Set.Icc (((A * Q k + r + 1 : ℕ) : ℝ) / (N (m + k) : ℝ) - ((N (m + k + 1) : ℝ))⁻¹)
               (((A * Q k + r + 1 : ℕ) : ℝ) / (N (m + k) : ℝ)))
  -- Every `x ∈ I \ ({a + (N m)⁻¹} ∪ ⋃ k, Bad k)` belongs to `K`!
  have hsub_bad : I \ K ⊆ {a + ((N m : ℝ))⁻¹} ∪ ⋃ k : ℕ, Bad k := by
    intro x ⟨hxI, hxK⟩
    by_cases hxtop : x = a + ((N m : ℝ))⁻¹
    · exact Or.inl hxtop
    · right
      by_contra hnotbad
      simp only [Set.mem_iUnion, not_exists] at hnotbad
      have hxlt : x < a + ((N m : ℝ))⁻¹ := lt_of_le_of_ne hxI.2 hxtop
      have hx_nonneg : 0 ≤ x := le_trans (by rw [hA]; positivity) hxI.1
      -- Define digit sequence at stage `j ≥ m`: `q j = ⌊N j * x⌋₊`, `d_j = q (j+1) - M j * q j`
      let q : ℕ → ℕ := fun j => ⌊(N j : ℝ) * x⌋₊
      have hqm : q m = A := by
        have hlo : (A : ℝ) ≤ (N m : ℝ) * x := by
          have := mul_le_mul_of_nonneg_left hxI.1 (N_pos_real m).le
          rwa [hA, mul_div_cancel₀ _ (N_pos_real m).ne'] at this
        have hhi : (N m : ℝ) * x < (A : ℝ) + 1 := by
          have := mul_lt_mul_of_pos_left hxlt (N_pos_real m)
          rw [mul_add, hA, mul_div_cancel₀ _ (N_pos_real m).ne',
            mul_inv_cancel₀ (N_pos_real m).ne'] at this
          exact this
        exact (Nat.floor_eq_iff (mul_nonneg (N_pos_real m).le hx_nonneg)).mpr ⟨hlo, hhi⟩
      have hq_range : ∀ k : ℕ, A * Q k ≤ q (m + k) ∧ q (m + k) < A * Q k + Q k := by
        intro k
        have hmul_eq : (N (m + k) : ℝ) = (N m : ℝ) * (Q k : ℝ) := by
          exact_mod_cast (hQ_mul k).symm
        have hlo : ((A * Q k : ℕ) : ℝ) ≤ (N (m + k) : ℝ) * x := by
          rw [hmul_eq, Nat.cast_mul]
          have := mul_le_mul_of_nonneg_left hxI.1 (N_pos_real m).le
          rw [hA, mul_div_cancel₀ _ (N_pos_real m).ne'] at this
          nlinarith [Nat.cast_nonneg (α := ℝ) (Q k)]
        have hhi : (N (m + k) : ℝ) * x < ((A * Q k + Q k : ℕ) : ℝ) := by
          rw [hmul_eq, Nat.cast_add, Nat.cast_mul]
          have := mul_lt_mul_of_pos_left hxlt (N_pos_real m)
          rw [mul_add, hA, mul_div_cancel₀ _ (N_pos_real m).ne',
            mul_inv_cancel₀ (N_pos_real m).ne'] at this
          have hQp : (0 : ℝ) < (Q k : ℝ) := by
            have h0 : 0 < Q k := by
              by_contra h0; push_neg at h0
              have hq0 : Q k = 0 := Nat.eq_zero_of_le_zero h0
              have hmulq := hQ_mul k; rw [hq0, mul_zero] at hmulq
              exact (N_pos (m + k)).ne' hmulq.symm
            exact Nat.cast_pos.mpr h0
          nlinarith
        exact ⟨Nat.le_floor hlo, (Nat.floor_lt (mul_nonneg (N_pos_real _).le hx_nonneg)).mpr hhi⟩
      have hdigit_good : ∀ k : ℕ,
          let d := q (m + k + 1) - M (m + k) * q (m + k)
          M (m + k) * q (m + k) ≤ q (m + k + 1) ∧ 1 ≤ d ∧ d ≤ M (m + k) - 2 := by
        intro k
        have hqle : M (m + k) * q (m + k) ≤ q (m + k + 1) := by
          refine Nat.le_floor ?_
          have h1 : (q (m + k) : ℝ) ≤ (N (m + k) : ℝ) * x :=
            Nat.floor_le (mul_nonneg (N_pos_real _).le hx_nonneg)
          have hN1 : (N (m + k + 1) : ℝ) = (M (m + k) : ℝ) * (N (m + k) : ℝ) := by simp [N]
          rw [hN1, Nat.cast_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        have hqlt : q (m + k + 1) < M (m + k) * (q (m + k) + 1) := by
          refine (Nat.floor_lt (mul_nonneg (N_pos_real _).le hx_nonneg)).mpr ?_
          have h1 : (N (m + k) : ℝ) * x < (q (m + k) : ℝ) + 1 := Nat.lt_floor_add_one _
          have hN1 : (N (m + k + 1) : ℝ) = (M (m + k) : ℝ) * (N (m + k) : ℝ) := by simp [N]
          rw [hN1, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
          exact mul_lt_mul_of_pos_left h1 (Nat.cast_pos.mpr (M_pos _))
        have hnotk := hnotbad k
        let r := q (m + k) - A * Q k
        have hr_lt : r < Q k := by have := hq_range k; omega
        have hr_eq : A * Q k + r = q (m + k) := by have := hq_range k; omega
        have hnotr : x ∉ (Set.Icc (((q (m + k) : ℕ) : ℝ) / (N (m + k) : ℝ))
              (((q (m + k) : ℕ) : ℝ) / (N (m + k) : ℝ) + ((N (m + k + 1) : ℝ))⁻¹) ∪
            Set.Icc (((q (m + k) + 1 : ℕ) : ℝ) / (N (m + k) : ℝ) - ((N (m + k + 1) : ℝ))⁻¹)
              (((q (m + k) + 1 : ℕ) : ℝ) / (N (m + k) : ℝ))) := by
          intro hmem
          apply hnotk
          refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
          rwa [hr_eq]
        have hx_lo : (q (m + k) : ℝ) / (N (m + k) : ℝ) ≤ x := by
          rw [div_le_iff₀ (N_pos_real _), mul_comm]
          exact Nat.floor_le (mul_nonneg (N_pos_real _).le hx_nonneg)
        have hx_hi : x ≤ ((q (m + k) + 1 : ℕ) : ℝ) / (N (m + k) : ℝ) := by
          rw [le_div_iff₀ (N_pos_real _), mul_comm, Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one _).le
        have hx_gt : (q (m + k) : ℝ) / (N (m + k) : ℝ) + ((N (m + k + 1) : ℝ))⁻¹ < x := by
          by_contra hle; push_neg at hle
          exact hnotr (Or.inl ⟨hx_lo, hle⟩)
        have hx_lt : x < ((q (m + k) + 1 : ℕ) : ℝ) / (N (m + k) : ℝ) - ((N (m + k + 1) : ℝ))⁻¹ := by
          by_contra hge; push_neg at hge
          exact hnotr (Or.inr ⟨hge, hx_hi⟩)
        have hN1 : (N (m + k + 1) : ℝ) = (M (m + k) : ℝ) * (N (m + k) : ℝ) := by simp [N]
        have hge1 : M (m + k) * q (m + k) + 1 ≤ q (m + k + 1) := by
          refine Nat.le_floor ?_
          have h1 := mul_lt_mul_of_pos_left hx_gt (N_pos_real (m + k + 1))
          have hNpos : (N (m + k) : ℝ) ≠ 0 := (N_pos_real _).ne'
          rw [mul_add, mul_inv_cancel₀ (N_pos_real _).ne', hN1] at h1
          field_simp at h1
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hN1]
          linarith
        have hle2 : q (m + k + 1) < M (m + k) * q (m + k) + (M (m + k) - 1) := by
          refine (Nat.floor_lt (mul_nonneg (N_pos_real _).le hx_nonneg)).mpr ?_
          have h1 := mul_lt_mul_of_pos_left hx_lt (N_pos_real (m + k + 1))
          have hNpos : (N (m + k) : ℝ) ≠ 0 := (N_pos_real _).ne'
          rw [mul_sub, mul_inv_cancel₀ (N_pos_real _).ne', hN1] at h1
          field_simp at h1
          have hM1 : 1 ≤ M (m + k) := M_pos _
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hM1, Nat.cast_one, hN1]
          rw [Nat.cast_add, Nat.cast_one] at h1
          nlinarith
        refine ⟨hqle, ?_, ?_⟩ <;> omega
      -- Assemble the full `d : ∀ j, Digit j` and show `phi d = x`, contradicting `hxK`
      let dfull : ∀ j, Digit j := fun j =>
        if hj : j < m then p j hj
        else ⟨q (j + 1) - M j * q j, by
          have hk : m + (j - m) = j := by omega
          have hg := hdigit_good (j - m)
          rw [hk] at hg
          exact ⟨hg.2.1, hg.2.2⟩⟩
      have hpartial : ∀ k : ℕ,
          ∑ j ∈ Finset.range (m + k), ((dfull j).1 : ℝ) / (N (j + 1) : ℝ) =
            (q (m + k) : ℝ) / (N (m + k) : ℝ) := by
        intro k
        induction k with
        | zero =>
            rw [Nat.add_zero, hqm, ← hA]
            change ∑ j ∈ Finset.range m, ((dfull j).1 : ℝ) / (N (j + 1) : ℝ) =
              ∑ j : Fin m, ((p j.1 j.2).1 : ℝ) / (N (j.1 + 1) : ℝ)
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [dfull, j.2]
        | succ k ih =>
            rw [← Nat.add_assoc, Finset.sum_range_succ, ih]
            have hnot : ¬ (m + k < m) := by omega
            have hd_eq : (dfull (m + k)).1 = q (m + k + 1) - M (m + k) * q (m + k) := by
              simp [dfull, hnot]
            rw [hd_eq]
            have hle := (hdigit_good k).1
            rw [Nat.cast_sub hle, Nat.cast_mul]
            have hN1 : (N (m + k + 1) : ℝ) = (M (m + k) : ℝ) * (N (m + k) : ℝ) := by simp [N]
            have hNpos : (N (m + k) : ℝ) ≠ 0 := (N_pos_real _).ne'
            have hMpos : (M (m + k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos _).ne'
            rw [hN1]; field_simp; ring
      have hlim1 : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (m + k),
          ((dfull j).1 : ℝ) / (N (j + 1) : ℝ)) atTop (𝓝 (phi dfull)) :=
        ((phi_summable dfull).hasSum.tendsto_sum_nat).comp
          (by simpa [add_comm] using tendsto_add_atTop_nat m)
      have hlim2 : Tendsto (fun k : ℕ => (q (m + k) : ℝ) / (N (m + k) : ℝ)) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have htend : Tendsto (fun j : ℕ => ((N j : ℝ))⁻¹) atTop (𝓝 0) :=
          (tendsto_nhdsWithin_iff.mp inv_N_tendsto_nhdsGT).1
        rcases Metric.tendsto_atTop.mp htend ε hε with ⟨L, hL⟩
        refine ⟨L, fun k hk => ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        have hlo : (q (m + k) : ℝ) / (N (m + k) : ℝ) ≤ x := by
          rw [div_le_iff₀ (N_pos_real _), mul_comm]
          exact Nat.floor_le (mul_nonneg (N_pos_real _).le hx_nonneg)
        have hhi : x - (q (m + k) : ℝ) / (N (m + k) : ℝ) < ((N (m + k) : ℝ))⁻¹ := by
          rw [sub_lt_iff_lt_add, inv_eq_one_div, ← add_div, lt_div_iff₀ (N_pos_real _), mul_comm]
          have := Nat.lt_floor_add_one ((N (m + k) : ℝ) * x)
          linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        have hNlt : ((N (m + k) : ℝ))⁻¹ < ε := by
          have := hL (m + k) (by omega)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (N_pos_real _))] at this
        exact lt_trans hhi hNlt
      have hphi_eq : phi dfull = x :=
        tendsto_nhds_unique hlim1 (by simpa only [hpartial] using hlim2)
      exact hxK ⟨dfull, hphi_eq⟩
  -- Bound `volume (Bad k) ≤ (2 / M (m + k)) / N m`
  have hbad_le : ∀ k : ℕ, volume (Bad k) ≤ ENNReal.ofReal ((2 / (M (m + k) : ℝ)) / (N m : ℝ)) := by
    intro k
    calc volume (Bad k)
        ≤ ∑ r ∈ Finset.range (Q k),
            volume (Set.Icc (((A * Q k + r : ℕ) : ℝ) / (N (m + k) : ℝ))
                (((A * Q k + r : ℕ) : ℝ) / (N (m + k) : ℝ) + ((N (m + k + 1) : ℝ))⁻¹) ∪
              Set.Icc (((A * Q k + r + 1 : ℕ) : ℝ) / (N (m + k) : ℝ) - ((N (m + k + 1) : ℝ))⁻¹)
                (((A * Q k + r + 1 : ℕ) : ℝ) / (N (m + k) : ℝ))) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ Finset.range (Q k),
            (ENNReal.ofReal ((N (m + k + 1) : ℝ))⁻¹ + ENNReal.ofReal ((N (m + k + 1) : ℝ))⁻¹) := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine (measure_union_le _ _).trans ?_
          simp only [Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel]
          exact le_rfl
      _ = ENNReal.ofReal ((2 / (M (m + k) : ℝ)) / (N m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← ENNReal.ofReal_add (inv_pos.mpr (N_pos_real _)).le (inv_pos.mpr (N_pos_real _)).le,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have h1 : (N (m + k + 1) : ℝ) = (M (m + k) : ℝ) * (N (m + k) : ℝ) := by simp [N]
          have h2 : (N (m + k) : ℝ) = (N m : ℝ) * (Q k : ℝ) := by exact_mod_cast (hQ_mul k).symm
          have hNpos : (N m : ℝ) ≠ 0 := (N_pos_real m).ne'
          have hMpos : (M (m + k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos _).ne'
          have hQpos : (Q k : ℝ) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at h2; exact (N_pos_real _).ne' h2
          rw [h1, h2]; field_simp; ring
  have hsum_bad : volume (I \ K) ≤ ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) := by
    calc volume (I \ K)
        ≤ volume ({a + ((N m : ℝ))⁻¹} ∪ ⋃ k : ℕ, Bad k) := measure_mono hsub_bad
      _ ≤ volume ({a + ((N m : ℝ))⁻¹} : Set ℝ) + volume (⋃ k : ℕ, Bad k) := measure_union_le _ _
      _ = volume (⋃ k : ℕ, Bad k) := by simp
      _ ≤ ∑' k : ℕ, volume (Bad k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 / (M (m + k) : ℝ)) / (N m : ℝ)) := ENNReal.tsum_le_tsum hbad_le
      _ ≤ ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) := by
          have hterm_le : ∀ k : ℕ, (2 / (M (m + k) : ℝ)) / (N m : ℝ) ≤
              ((4 * (N m : ℝ))⁻¹) * (2⁻¹ : ℝ) ^ k := fun k => by
            have hMk : (2 : ℝ) ^ (k + 3) ≤ (M (m + k) : ℝ) := by
              unfold M; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
            have hNpos : (0 : ℝ) < (N m : ℝ) := N_pos_real m
            have hMpos : (0 : ℝ) < (M (m + k) : ℝ) := Nat.cast_pos.mpr (M_pos _)
            have hpow : (2 : ℝ) ^ (k + 3) = 8 * (2 : ℝ) ^ k := by ring
            rw [inv_pow]
            calc (2 / (M (m + k) : ℝ)) / (N m : ℝ)
                ≤ (2 / ((2 : ℝ) ^ (k + 3))) / (N m : ℝ) :=
                  div_le_div_of_nonneg_right
                    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hMk) hNpos.le
              _ = ((4 * (N m : ℝ))⁻¹) * ((2 : ℝ) ^ k)⁻¹ := by rw [hpow]; field_simp; ring
          have hgeom : Summable (fun k : ℕ => ((4 * (N m : ℝ))⁻¹) * (2⁻¹ : ℝ) ^ k) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have hsum_geom : ∑' k : ℕ, ((4 * (N m : ℝ))⁻¹) * (2⁻¹ : ℝ) ^ k = (2 * (N m : ℝ))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            have hNpos : (N m : ℝ) ≠ 0 := (N_pos_real m).ne'
            field_simp; ring
          calc ∑' k : ℕ, ENNReal.ofReal ((2 / (M (m + k) : ℝ)) / (N m : ℝ))
              ≤ ∑' k : ℕ, ENNReal.ofReal (((4 * (N m : ℝ))⁻¹) * (2⁻¹ : ℝ) ^ k) :=
                ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hterm_le k)
            _ = ENNReal.ofReal (∑' k : ℕ, ((4 * (N m : ℝ))⁻¹) * (2⁻¹ : ℝ) ^ k) :=
                (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom).symm
            _ = ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) := by rw [hsum_geom]
  -- Conclude `volume (K ∩ I) ≥ volume I - volume (I \ K) ≥ (2 * N m)⁻¹`
  have hI_eq : volume I = ENNReal.ofReal ((N m : ℝ)⁻¹) := by
    simp [I, Real.volume_Icc]
  have hadd : volume I ≤ volume (K ∩ I) + volume (I \ K) := by
    have hcov : I ⊆ (K ∩ I) ∪ (I \ K) := fun y hy => by
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, hy⟩
      · exact Or.inr ⟨hy, hyK⟩
    exact (measure_mono hcov).trans (measure_union_le _ _)
  have hsum_eq : ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) + ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) =
      ENNReal.ofReal ((N m : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; have : (N m : ℝ) ≠ 0 := (N_pos_real m).ne'; field_simp; ring
  have hle : ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) + ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) ≤
      volume (K ∩ I) + ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) :=
    calc ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) + ENNReal.ofReal ((2 * (N m : ℝ))⁻¹)
        = volume I := by rw [hsum_eq, hI_eq]
      _ ≤ volume (K ∩ I) + volume (I \ K) := hadd
      _ ≤ volume (K ∩ I) + ENNReal.ofReal ((2 * (N m : ℝ))⁻¹) := add_le_add le_rfl hsum_bad
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle

private lemma volume_K_ge_half : ENNReal.ofReal (1 / 2) ≤ volume K := by
  have h := volume_K_inter_cylinder 0 (fun _ h => absurd h (Nat.not_lt_zero _))
  simp only [N, Nat.cast_one, mul_one, inv_one] at h
  rw [← one_div] at h
  exact h.trans (measure_mono Set.inter_subset_left)

/-- **Uniform lower Lebesgue density of `K`**: for EVERY `x ∈ K` and `r ∈ (0, 1)`,
`volume (K ∩ [x - r, x + r]) ≥ r / 24`. -/
private lemma volume_K_inter_Icc_ge {x : ℝ} (hx : x ∈ K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (r / 24) ≤ volume (K ∩ Set.Icc (x - r) (x + r)) := by
  rcases hx with ⟨d, rfl⟩
  -- Pick `m` such that `(N (m + 1))⁻¹ ≤ r < (N m)⁻¹`
  have hex : ∃ m : ℕ, ((N (m + 1) : ℝ))⁻¹ ≤ r ∧ r < ((N m : ℝ))⁻¹ := by
    have hlt_ex : ∃ m : ℕ, ((N m : ℝ))⁻¹ ≤ r := by
      have htend : Tendsto (fun j : ℕ => ((N j : ℝ))⁻¹) atTop (𝓝 0) :=
        (tendsto_nhdsWithin_iff.mp inv_N_tendsto_nhdsGT).1
      rcases Metric.tendsto_atTop.mp htend r hr0 with ⟨L, hL⟩
      refine ⟨L, ?_⟩
      have := hL L le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (N_pos_real L))] at this
      exact this.le
    let m₀ := Nat.find hlt_ex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      have hspec : ((N m₀ : ℝ))⁻¹ ≤ r := Nat.find_spec hlt_ex
      rw [hm0] at hspec; simp [N] at hspec; linarith
    refine ⟨m₀ - 1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hm₀_pos]; exact Nat.find_spec hlt_ex
    · have := Nat.find_min hlt_ex (by omega : m₀ - 1 < m₀)
      linarith
  rcases hex with ⟨m, hm_le, hm_lt⟩
  by_cases hr_small : r < 12 * ((N (m + 1) : ℝ))⁻¹
  · -- Case 1: `I_{m+1}(d) ⊆ [phi d - r, phi d + r]`
    let a : ℝ := ∑ j : Fin (m + 1), ((d j.1).1 : ℝ) / (N (j.1 + 1) : ℝ)
    have hsplit := (phi_summable d).sum_add_tsum_nat_add (m + 1)
    have hcomm_tail : (∑' i : ℕ, ((d (i + (m + 1))).1 : ℝ) / (N (i + (m + 1) + 1) : ℝ)) =
        ∑' j : ℕ, ((d (m + 1 + j)).1 : ℝ) / (N (m + 1 + j + 1) : ℝ) :=
      tsum_congr fun j => by rw [digit_congr (Nat.add_comm j (m + 1)), Nat.add_comm j (m + 1)]
    rw [hcomm_tail] at hsplit
    have htail := tsum_tail_bounds d (m + 1)
    have ha_eq : a = ∑ j ∈ Finset.range (m + 1), ((d j).1 : ℝ) / (N (j + 1) : ℝ) :=
      Fin.sum_univ_eq_sum_range (fun j => ((d j).1 : ℝ) / (N (j + 1) : ℝ)) (m + 1)
    have hphi_ge : a ≤ phi d := by
      unfold phi; rw [ha_eq, ← hsplit]
      linarith [inv_pos.mpr (N_pos_real (m + 2)), htail.1]
    have hphi_le : phi d ≤ a + ((N (m + 1) : ℝ))⁻¹ := by
      unfold phi; rw [ha_eq, ← hsplit]
      linarith [inv_pos.mpr (N_pos_real (m + 2)), htail.2]
    have hsub : Set.Icc a (a + ((N (m + 1) : ℝ))⁻¹) ⊆ Set.Icc (phi d - r) (phi d + r) := by
      intro y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hvol := volume_K_inter_cylinder (m + 1) (fun j _ => d j)
    have hle : r / 24 ≤ (2 * (N (m + 1) : ℝ))⁻¹ := by
      have : (2 * (N (m + 1) : ℝ))⁻¹ = ((N (m + 1) : ℝ))⁻¹ / 2 := by ring
      linarith
    exact (ENNReal.ofReal_le_ofReal hle).trans
      (hvol.trans (measure_mono (Set.inter_subset_inter_right K hsub)))
  · -- Case 2: `12 / N (m + 1) ≤ r < 1 / N m`
    push_neg at hr_small
    let b : ℝ := ∑ j : Fin m, ((d j.1).1 : ℝ) / (N (j.1 + 1) : ℝ)
    have hsplit := (phi_summable d).sum_add_tsum_nat_add m
    have hcomm_tail : (∑' i : ℕ, ((d (i + m)).1 : ℝ) / (N (i + m + 1) : ℝ)) =
        ∑' j : ℕ, ((d (m + j)).1 : ℝ) / (N (m + j + 1) : ℝ) :=
      tsum_congr fun j => by rw [digit_congr (Nat.add_comm j m), Nat.add_comm j m]
    rw [hcomm_tail] at hsplit
    have htail := tsum_tail_bounds d m
    have hb_eq : b = ∑ j ∈ Finset.range m, ((d j).1 : ℝ) / (N (j + 1) : ℝ) :=
      Fin.sum_univ_eq_sum_range (fun j => ((d j).1 : ℝ) / (N (j + 1) : ℝ)) m
    have hphi_ge : b ≤ phi d := by
      unfold phi; rw [hb_eq, ← hsplit]; linarith [inv_pos.mpr (N_pos_real (m + 1)), htail.1]
    have hphi_le : phi d ≤ b + ((N m : ℝ))⁻¹ := by
      unfold phi; rw [hb_eq, ← hsplit]; linarith [inv_pos.mpr (N_pos_real (m + 1)), htail.2]
    -- Either `[phi d, phi d + r / 2]` or `[phi d - r / 2, phi d]` lies inside `[b, b + (N m)⁻¹]`
    have hhalf_in : ∃ u : ℝ, b ≤ u ∧ u + r / 2 ≤ b + ((N m : ℝ))⁻¹ ∧
        Set.Icc u (u + r / 2) ⊆ Set.Icc (phi d - r) (phi d + r) := by
      by_cases hright : phi d + r / 2 ≤ b + ((N m : ℝ))⁻¹
      · exact ⟨phi d, hphi_ge, hright, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      · push_neg at hright
        refine ⟨phi d - r / 2, by linarith, by linarith,
          fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    rcases hhalf_in with ⟨u, hu_ge, hu_le, hu_sub⟩
    -- Count allowed level-(m+1) cylinders `c ∈ {1, ..., M m - 2}` contained in `[u, u + r / 2]`
    let c₀ : ℕ := ⌈(N (m + 1) : ℝ) * (u - b)⌉₊
    let c₁ : ℕ := ⌊(N (m + 1) : ℝ) * (u + r / 2 - b)⌋₊
    have hN1 : (N (m + 1) : ℝ) = (M m : ℝ) * (N m : ℝ) := by simp [N]
    have hc₁_le : c₁ ≤ M m := by
      refine Nat.floor_le_of_le ?_
      have h1 : u + r / 2 - b ≤ ((N m : ℝ))⁻¹ := by linarith
      calc (N (m + 1) : ℝ) * (u + r / 2 - b)
          ≤ (N (m + 1) : ℝ) * ((N m : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (N_pos_real _).le
        _ = (M m : ℝ) := by rw [hN1, mul_assoc, mul_inv_cancel₀ (N_pos_real m).ne', mul_one]
    have hgap_real : (6 : ℝ) ≤ (N (m + 1) : ℝ) * (r / 2) := by
      have := mul_le_mul_of_nonneg_left hr_small (N_pos_real (m + 1)).le
      rw [mul_comm (N (m + 1) : ℝ), mul_assoc, inv_mul_cancel₀ (N_pos_real _).ne', mul_one] at this
      linarith
    have hc₀_lt : (c₀ : ℝ) < (N (m + 1) : ℝ) * (u - b) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (N_pos_real _).le (sub_nonneg.mpr hu_ge))
    have hc₁_gt : (N (m + 1) : ℝ) * (u + r / 2 - b) - 1 < (c₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((N (m + 1) : ℝ) * (u + r / 2 - b))
      linarith
    have hdiff_real : (N (m + 1) : ℝ) * (r / 2) - 2 < (c₁ : ℝ) - (c₀ : ℝ) := by
      have : (N (m + 1) : ℝ) * (u + r / 2 - b) - (N (m + 1) : ℝ) * (u - b) =
          (N (m + 1) : ℝ) * (r / 2) := by ring
      linarith
    -- Take `S := Finset.Ico (max c₀ 1) (min c₁ (M m - 1))`
    let lo : ℕ := max c₀ 1
    let hi : ℕ := min c₁ (M m - 1)
    let S : Finset ℕ := Finset.Ico lo hi
    have hcard_ge : ((N (m + 1) : ℝ) * r) / 12 ≤ (S.card : ℝ) := by
      rw [Nat.card_Ico]
      have hlo_le : (lo : ℝ) ≤ (c₀ : ℝ) + 1 := by
        dsimp [lo]; rw [Nat.cast_max]; exact max_le (by linarith) (by simp)
      have hhi_ge : (c₁ : ℝ) - 1 ≤ (hi : ℝ) := by
        dsimp [hi]
        have hM1 : 1 ≤ M m := M_pos m
        rw [Nat.cast_min, Nat.cast_sub hM1, Nat.cast_one]
        have hc₁_le' : (c₁ : ℝ) ≤ (M m : ℝ) := by exact_mod_cast hc₁_le
        exact le_min (by linarith) (by linarith)
      have hsub_ge : (N (m + 1) : ℝ) * (r / 2) - 4 < (hi : ℝ) - (lo : ℝ) := by linarith
      have hle_lo_hi : lo ≤ hi := by
        have : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := by linarith
        have : (lo : ℝ) < (hi : ℝ) := by linarith
        exact_mod_cast this.le
      rw [Nat.cast_sub hle_lo_hi]
      linarith
    -- Each `c ∈ S` gives an allowed cylinder `I_c = [b + c / N(m+1), b + (c+1) / N(m+1)] ⊆ [u, u + r/2]`
    let cyl (c : ℕ) : Set ℝ :=
      Set.Ico (b + (c : ℝ) / (N (m + 1) : ℝ)) (b + ((c + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ))
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun c => K ∩ cyl c) := by
      intro c₁' _ c₂' _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy1 hy2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((c₁' + 1 : ℕ) : ℝ) ≤ (c₂' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have h1 : y < b + ((c₁' + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ) := hy1.2.2
        have h2 : b + (c₂' : ℝ) / (N (m + 1) : ℝ) ≤ y := hy2.2.1
        have h3 : ((c₁' + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ) ≤ (c₂' : ℝ) / (N (m + 1) : ℝ) :=
          div_le_div_of_nonneg_right hle (N_pos_real _).le
        linarith
      · have hle : ((c₂' + 1 : ℕ) : ℝ) ≤ (c₁' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have h1 : y < b + ((c₂' + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ) := hy2.2.2
        have h2 : b + (c₁' : ℝ) / (N (m + 1) : ℝ) ≤ y := hy1.2.1
        have h3 : ((c₂' + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ) ≤ (c₁' : ℝ) / (N (m + 1) : ℝ) :=
          div_le_div_of_nonneg_right hle (N_pos_real _).le
        linarith
    have hsub_union : (⋃ c ∈ S, K ∩ cyl c) ⊆ K ∩ Set.Icc (phi d - r) (phi d + r) := by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨c, hcS, hyK, hycyl⟩
      refine ⟨hyK, hu_sub ⟨?_, ?_⟩⟩
      · have hc_ge : c₀ ≤ c := le_trans (le_max_left _ _) (Finset.mem_Ico.mp hcS).1
        have h1 : (N (m + 1) : ℝ) * (u - b) ≤ (c : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hc_ge)
        have h2 : u - b ≤ (c : ℝ) / (N (m + 1) : ℝ) :=
          (le_div_iff₀ (N_pos_real _)).mpr (by linarith)
        linarith [hycyl.1]
      · have hc_lt : c < c₁ := lt_of_lt_of_le (Finset.mem_Ico.mp hcS).2 (min_le_left _ _)
        have hc1_le : c + 1 ≤ c₁ := Nat.succ_le_of_lt hc_lt
        have h1 : ((c + 1 : ℕ) : ℝ) ≤ (N (m + 1) : ℝ) * (u + r / 2 - b) :=
          (by exact_mod_cast hc1_le : ((c + 1 : ℕ) : ℝ) ≤ (c₁ : ℝ)).trans
            (Nat.floor_le (mul_nonneg (N_pos_real _).le (by linarith)))
        have h2 : ((c + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ) ≤ u + r / 2 - b :=
          (div_le_iff₀ (N_pos_real _)).mpr (by linarith)
        linarith [hycyl.2]
    have hvol_c : ∀ c ∈ S, ENNReal.ofReal ((2 * (N (m + 1) : ℝ))⁻¹) ≤ volume (K ∩ cyl c) := by
      intro c hcS
      have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (Finset.mem_Ico.mp hcS).1
      have hc2 : c ≤ M m - 2 := by
        have := lt_of_lt_of_le (Finset.mem_Ico.mp hcS).2 (min_le_right _ _)
        have hM := M_ge_eight m
        omega
      let p : ∀ j < m + 1, Digit j := fun j hj =>
        if hjm : j < m then d j else ⟨c, by
          have hjeq : j = m := by omega
          subst hjeq; exact ⟨hc1, hc2⟩⟩
      have hvol := volume_K_inter_cylinder (m + 1) p
      dsimp only at hvol
      have ha_eq : (∑ j : Fin (m + 1), ((p j.1 j.2).1 : ℝ) / (N (j.1 + 1) : ℝ)) =
          b + (c : ℝ) / (N (m + 1) : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · dsimp [b]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [p, j.2]
        · simp [p]
      rw [ha_eq] at hvol
      have hright : b + (c : ℝ) / (N (m + 1) : ℝ) + ((N (m + 1) : ℝ))⁻¹ =
          b + ((c + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div, one_div]; ring
      rw [hright] at hvol
      -- `Icc` and `Ico` differ by a single point (measure `0`)
      have hdiff_zero : volume (K ∩ Set.Icc (b + (c : ℝ) / (N (m + 1) : ℝ))
          (b + ((c + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ))) ≤ volume (K ∩ cyl c) := by
        have hcov : K ∩ Set.Icc (b + (c : ℝ) / (N (m + 1) : ℝ))
            (b + ((c + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ)) ⊆
            (K ∩ cyl c) ∪ {b + ((c + 1 : ℕ) : ℝ) / (N (m + 1) : ℝ)} := by
          intro y ⟨hyK, hy1, hy2⟩
          rcases lt_or_eq_of_le hy2 with hlt | heq
          · exact Or.inl ⟨hyK, hy1, hlt⟩
          · exact Or.inr heq
        exact (measure_mono hcov).trans ((measure_union_le (K ∩ cyl c) _).trans (by simp))
      exact hvol.trans hdiff_zero
    calc ENNReal.ofReal (r / 24)
        ≤ ENNReal.ofReal ((S.card : ℝ) * (2 * (N (m + 1) : ℝ))⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : (0 : ℝ) < (N (m + 1) : ℝ) := N_pos_real _
          have hmul := mul_le_mul_of_nonneg_right hcard_ge (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (N (m + 1) : ℝ))).le
          have heq : ((N (m + 1) : ℝ) * r) / 12 * (2 * (N (m + 1) : ℝ))⁻¹ = r / 24 := by
            field_simp; ring
          linarith
      _ = ∑ _c ∈ S, ENNReal.ofReal ((2 * (N (m + 1) : ℝ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ c ∈ S, volume (K ∩ cyl c) := Finset.sum_le_sum hvol_c
      _ = volume (⋃ c ∈ S, K ∩ cyl c) :=
          (measure_biUnion_finset hdisj (fun c _ => isClosed_K.measurableSet.inter measurableSet_Ico)).symm
      _ ≤ volume (K ∩ Set.Icc (phi d - r) (phi d + r)) := measure_mono hsub_union

/-! ### Part 2: Counterexample domain `R`, payoff `f`, random walk `μ`, and `W (1 / N m) = 0` -/

private def E : Set (Point 2) := {y | y 0 ∈ K ∧ y 1 ∈ K}
private def Box : Set (Point 2) := {y | |y 0| < 100 ∧ |y 1| < 100}
private def Rset : Set (Point 2) := Box \ E
private noncomputable def fPayoff (y : Point 2) : ℝ := if y ∈ E then 1 else 0

private lemma isClosed_E : IsClosed E :=
  (isClosed_K.preimage (continuous_apply (ι := Fin 2) (A := fun _ => ℝ) 0)).inter
    (isClosed_K.preimage (continuous_apply (ι := Fin 2) (A := fun _ => ℝ) 1))

private lemma isOpen_Box : IsOpen Box :=
  (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)

private lemma isOpen_Rset : IsOpen Rset := isOpen_Box.sdiff isClosed_E

private lemma isBounded_Rset : Bornology.IsBounded Rset := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨100, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · exact hy.1.1.le
  · exact hy.1.2.le

private lemma E_subset_Box : E ⊆ Box := fun y hy =>
  ⟨by have := K_subset_Icc hy.1; rw [abs_of_nonneg this.1]; linarith [this.2],
   by have := K_subset_Icc hy.2; rw [abs_of_nonneg this.1]; linarith [this.2]⟩

private lemma E_subset_closure_Rset : E ⊆ closure Rset := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Since `interior K = ∅`, pick `a ∈ (y 0 - ε/2, y 0 + ε/2) \ K` with `|a| < 100`
  have hnot_sub : ¬ Metric.ball (y 0) (min (ε / 2) 1) ⊆ K := fun hsub =>
    (Set.eq_empty_iff_forall_notMem.mp K_empty_interior) (y 0)
      (mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self (lt_min (half_pos hε) one_pos)⟩)
  rcases Set.not_subset.mp hnot_sub with ⟨a, ha_ball, ha_notK⟩
  let z : Point 2 := fun i => if i = 0 then a else y 1
  have hz_dist : dist y z < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · have h1 : dist a (y 0) < min (ε / 2) 1 := Metric.mem_ball.mp ha_ball
      rw [dist_comm]; exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (by linarith))
    · simp [z, hε]
  have hz_box : z ∈ Box := by
    have h1 : dist a (y 0) < 1 := lt_of_lt_of_le (Metric.mem_ball.mp ha_ball) (min_le_right _ _)
    have hy0 := K_subset_Icc hy.1
    have hy1 := K_subset_Icc hy.2
    rw [Real.dist_eq] at h1
    refine ⟨?_, ?_⟩
    · simp only [z, ↓reduceIte]
      rw [abs_lt]; constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, hy0.1, hy0.2]
    · simp only [z, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [abs_of_nonneg hy1.1]; linarith [hy1.2]
  have hz_notE : z ∉ E := fun h => ha_notK (by simpa [z] using h.1)
  exact ⟨z, ⟨hz_box, hz_notE⟩, hz_dist⟩

private lemma closure_Rset_eq : closure Rset = {y : Point 2 | |y 0| ≤ 100 ∧ |y 1| ≤ 100} := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun y hy => ⟨hy.1.1.le, hy.1.2.le⟩) ?_
    exact (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const)
  · intro y hy
    have hbox : closure Box ⊆ closure Rset := by
      refine closure_minimal (fun z hz => ?_) isClosed_closure
      by_cases hzE : z ∈ E
      · exact E_subset_closure_Rset hzE
      · exact subset_closure ⟨hz, hzE⟩
    apply hbox
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max 0 (1 - ε / 200)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt one_pos (by linarith)
    refine ⟨t • y, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
        nlinarith [hy.1]
      · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
        nlinarith [hy.2]
    · rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, Pi.smul_apply, smul_eq_mul, show y i - t * y i = (1 - t) * y i by ring,
        abs_mul, abs_of_nonneg (by linarith)]
      have h1t : 1 - t ≤ ε / 200 := by have : 1 - ε / 200 ≤ t := le_max_right _ _; linarith
      have hyi : |y i| ≤ 100 := by fin_cases i <;> [exact hy.1; exact hy.2]
      nlinarith

private lemma frontier_Rset_eq : frontier Rset = frontier Box ∪ E := by
  rw [frontier, frontier, isOpen_Rset.interior_eq, isOpen_Box.interior_eq, closure_Rset_eq]
  have hclB : closure Box = {y : Point 2 | |y 0| ≤ 100 ∧ |y 1| ≤ 100} := by
    rw [← closure_Rset_eq]
    apply Set.Subset.antisymm _ (closure_mono Set.diff_subset)
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    by_cases hzE : z ∈ E
    · exact E_subset_closure_Rset hzE
    · exact subset_closure ⟨hz, hzE⟩
  rw [hclB]
  ext y
  simp only [Set.mem_diff, Set.mem_union, Rset, not_and, not_not]
  constructor
  · rintro ⟨hy_cl, hy_notR⟩
    by_cases hyB : y ∈ Box
    · exact Or.inr (hy_notR hyB)
    · exact Or.inl ⟨hy_cl, hyB⟩
  · rintro (⟨hy_cl, hyB⟩ | hyE)
    · exact ⟨hy_cl, fun h => absurd h hyB⟩
    · have hB := E_subset_Box hyE
      exact ⟨⟨hB.1.le, hB.2.le⟩, fun _ => hyE⟩

private lemma continuousOn_fPayoff : ContinuousOn fPayoff (frontier Rset) := by
  intro y hy
  rw [frontier_Rset_eq] at hy
  rcases hy with hyF | hyE
  · have hnotE : y ∉ E := fun h => hyF.2 (isOpen_Box.interior_eq.symm ▸ E_subset_Box h)
    have hopen : IsOpen Eᶜ := isClosed_E.isOpen_compl
    have hev : fPayoff =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (hopen.mem_nhds hnotE) fun z hz => by
        have hz' : z ∉ E := hz
        simp [fPayoff, hz']
    exact (continuousAt_const.congr_of_eventuallyEq hev).continuousWithinAt
  · have hopen : IsOpen Box := isOpen_Box
    have hmem : y ∈ Box := E_subset_Box hyE
    have hev : fPayoff =ᶠ[𝓝[frontier Rset] y] fun _ => (1 : ℝ) := by
      refine Filter.mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds hmem) |>
        Filter.inter_mem self_mem_nhdsWithin) fun z ⟨hzF, hzB⟩ => ?_
      rw [frontier_Rset_eq] at hzF
      have hzE : z ∈ E := hzF.resolve_left (fun h => h.2 (isOpen_Box.interior_eq.symm ▸ hzB))
      simp [fPayoff, hzE]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [fPayoff, hyE])

private lemma zero_mem_Rset : (0 : Point 2) ∈ Rset :=
  ⟨⟨by simp, by simp⟩, fun h => zero_notMem_K h.1⟩

/-- Uniform i.i.d. random walk measure on `Steps 2 = ℕ → Fin 2 × Bool`. -/
private noncomputable def stepDist : Measure (Fin 2 × Bool) :=
  (PMF.uniformOfFintype (Fin 2 × Bool)).toMeasure

private instance stepDist_isProb : IsProbabilityMeasure stepDist :=
  PMF.toMeasure.isProbabilityMeasure _

private noncomputable def walkMeasure : Measure (Steps 2) :=
  Measure.infinitePi (fun _ : ℕ => stepDist)

private instance walkMeasure_isProb : IsProbabilityMeasure walkMeasure := by
  unfold walkMeasure; infer_instance

private lemma walkMeasure_walkLaw : walkLaw walkMeasure := by
  intro n w
  let s : Finset ℕ := Finset.range n
  let t : ℕ → Set (Fin 2 × Bool) := fun k => if hk : k < n then {w ⟨k, hk⟩} else Set.univ
  have heq : {ω : Steps 2 | ∀ i : Fin n, ω i.val = w i} = Set.pi (s : Set ℕ) t := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, s, Finset.mem_range, t]
    constructor
    · intro h k hk; simp [hk, h ⟨k, hk⟩]
    · intro h i; have := h i.1 i.2; simpa [i.2] using this
  rw [heq]
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => stepDist) (s := s) (t := t)
    (fun k _ => by dsimp [t]; split_ifs <;> measurability)
  change Measure.infinitePi (fun _ : ℕ => stepDist) (Set.pi (s : Set ℕ) t) = _
  rw [hpi]
  have hterm : ∀ k ∈ s, stepDist (t k) = (4 : ENNReal)⁻¹ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    simp only [t, hkn, ↓reduceDIte, stepDist, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
    norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  simp only [Nat.cast_ofNat]
  rw [ENNReal.inv_pow]
  norm_num

/-- For every stage `m` and every walk `ω`, `segmentPath 0 (1 / N m) ω` never touches `E`. -/
private lemma segmentPath_notMem_E (m : ℕ) (ω : Steps 2) (t : ℝ) :
    segmentPath (0 : Point 2) ((N m : ℝ))⁻¹ ω t ∉ E := by
  let ε : ℝ := ((N m : ℝ))⁻¹
  let step : ℕ → Point 2 := fun k => (if (ω k).2 then ε else -ε) • axis (ω k).1
  have hsum_grid : ∀ n : ℕ, ∀ c : Fin 2, ∃ z : ℤ,
      (∑ k ∈ Finset.range n, step k) c = (z : ℝ) / (N m : ℝ) := by
    intro n
    induction n with
    | zero => intro c; exact ⟨0, by simp⟩
    | succ n ih =>
        intro c
        rcases ih c with ⟨z, hz⟩
        rw [Finset.sum_range_succ, Pi.add_apply, hz]
        by_cases hc : c = (ω n).1
        · by_cases hb : (ω n).2
          · refine ⟨z + 1, ?_⟩
            simp only [step, hb, ↓reduceIte, Pi.smul_apply, smul_eq_mul, axis, hc, mul_one, ε,
              Int.cast_add, Int.cast_one, add_div, one_div]
          · refine ⟨z - 1, ?_⟩
            simp only [step, hb, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul, axis,
              hc, mul_one, ε, Int.cast_sub, Int.cast_one, sub_div, one_div]
            ring
        · refine ⟨z, ?_⟩
          simp only [step, Pi.smul_apply, smul_eq_mul, axis, hc, ↓reduceIte, mul_zero, add_zero]
  let n := ⌊t⌋₊
  -- Choose the coordinate `c ≠ (ω n).1`; along step `n`, coordinate `c` does not change!
  let c : Fin 2 := if (ω n).1 = 0 then 1 else 0
  have hc_ne : c ≠ (ω n).1 := by
    dsimp [c]; split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  rcases hsum_grid n c with ⟨z, hz⟩
  have hcoord : segmentPath (0 : Point 2) ε ω t c = (z : ℝ) / (N m : ℝ) := by
    dsimp only [n] at hc_ne
    dsimp only [segmentPath]
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
      axis, hc_ne, ↓reduceIte, mul_zero, add_zero]
    rw [Finset.sum_apply] at hz
    simpa [n, step] using hz
  intro hE
  have hK : segmentPath (0 : Point 2) ε ω t c ∈ K := by
    dsimp only [c]; split_ifs
    · exact hE.2
    · exact hE.1
  exact K_disjoint_grid hK m z hcoord

private lemma payoff_segmentPath_eq_zero (m : ℕ) (ω : Steps 2) :
    payoff Rset fPayoff (segmentPath (0 : Point 2) ((N m : ℝ))⁻¹ ω) = 0 := by
  unfold payoff
  dsimp only
  split_ifs with hne
  · simp [fPayoff, segmentPath_notMem_E m ω _]
  · rfl

private lemma integral_W_eq_zero (m : ℕ) :
    ∫ ω, payoff Rset fPayoff (segmentPath (0 : Point 2) ((N m : ℝ))⁻¹ ω) ∂walkMeasure = 0 := by
  simp_rw [payoff_segmentPath_eq_zero]
  exact integral_zero _ _

/-! ### Part 3: 2D Brownian motion via Lévy–Ciesielski Schauder series -/

/-- Dyadic average of `1_{[0, s]}` on `[j / 2^n, (j + 1) / 2^n]`. -/
private noncomputable def dyadicAvg (n : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (min s (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - min s ((j : ℝ) / (2 : ℝ) ^ n))

/-- Schauder hat function `Λ k` on `[0, 1]` indexed by `k : ℕ`:
`Λ 0 t = t`, and for `k = 2^n + j` (`0 ≤ j < 2^n`),
`Λ (2^n + j) t = 2^{-n/2 - 1} * (dyadicAvg (n+1) t (2j) - dyadicAvg (n+1) t (2j+1))`. -/
private noncomputable def schauder : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t =>
      let n := Nat.log 2 (k + 1)
      let j := (k + 1) - 2 ^ n
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2 *
        (dyadicAvg (n + 1) t (2 * j) - dyadicAvg (n + 1) t (2 * j + 1))

private lemma dyadicAvg_continuous (n j : ℕ) : Continuous (fun t => dyadicAvg n t j) := by
  unfold dyadicAvg
  fun_prop

private lemma schauder_continuous (k : ℕ) : Continuous (schauder k) := by
  cases k with
  | zero => exact continuous_id
  | succ k =>
      unfold schauder
      exact continuous_const.mul ((dyadicAvg_continuous _ _).sub (dyadicAvg_continuous _ _))

private lemma dyadicAvg_zero (n j : ℕ) : dyadicAvg n 0 j = 0 := by
  unfold dyadicAvg
  have h1 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
  have h2 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
  rw [min_eq_left h1, min_eq_left h2, sub_self, mul_zero]

private lemma dyadicAvg_one (n j : ℕ) (hj : j < 2 ^ n) : dyadicAvg n 1 j = 1 := by
  unfold dyadicAvg
  have h1 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt hj
  have h2 : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hj.le
  rw [min_eq_right h1, min_eq_right h2, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  field_simp

private lemma schauder_zero (k : ℕ) : schauder k 0 = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [schauder, dyadicAvg_zero]

private lemma schauder_one_of_pos (k : ℕ) : schauder (k + 1) 1 = 0 := by
  simp only [schauder]
  have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  set n := Nat.log 2 (k + 1)
  have hlt : k + 1 < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 1)
  have hge : 2 ^ n ≤ k + 1 := Nat.pow_log_le_self 2 hk1
  set j := (k + 1) - 2 ^ n
  have hj1 : 2 * j < 2 ^ (n + 1) := by rw [pow_succ']; omega
  have hj2 : 2 * j + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
  rw [dyadicAvg_one (n + 1) (2 * j) hj1, dyadicAvg_one (n + 1) (2 * j + 1) hj2, sub_self, mul_zero]

private lemma schauder_pow_add (n j : ℕ) (hj : j < 2 ^ n) (t : ℝ) :
    schauder (2 ^ n + j) t =
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2 *
        (dyadicAvg (n + 1) t (2 * j) - dyadicAvg (n + 1) t (2 * j + 1)) := by
  have hpos : 0 < 2 ^ n + j := by positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlog : Nat.log 2 (2 ^ n + j) = n := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) hpos.ne').mpr (by rw [pow_succ']; omega))
    · exact (Nat.le_log_iff_pow_le (by norm_num) hpos.ne').mpr (by omega)
  rw [hk]; simp only [schauder]
  rw [show k + 1 = 2 ^ n + j from hk.symm, hlog, Nat.add_sub_cancel_left]

private lemma dyadicAvg_bounds (n j : ℕ) (t : ℝ) :
    0 ≤ dyadicAvg n t j ∧ dyadicAvg n t j ≤ 1 := by
  unfold dyadicAvg
  have hle : (j : ℝ) / (2 : ℝ) ^ n ≤ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
  have h1 : 0 ≤ min t (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - min t ((j : ℝ) / (2 : ℝ) ^ n) :=
    sub_nonneg.mpr (min_le_min_left t hle)
  have h2 : min t (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - min t ((j : ℝ) / (2 : ℝ) ^ n) ≤
      ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (j : ℝ) / (2 : ℝ) ^ n := by
    by_cases ht1 : t ≤ (j : ℝ) / (2 : ℝ) ^ n
    · rw [min_eq_left (ht1.trans hle), min_eq_left ht1, sub_self]; linarith
    · push_neg at ht1
      rw [min_eq_right ht1.le]
      exact sub_le_sub_right (min_le_right _ _) _
  have h3 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (j : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]
  refine ⟨mul_nonneg (by positivity) h1, ?_⟩
  calc (2 : ℝ) ^ n * (min t (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - min t ((j : ℝ) / (2 : ℝ) ^ n))
      ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := mul_le_mul_of_nonneg_left (h3 ▸ h2) (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

private lemma dyadicAvg_eq_zero_of_le {n j : ℕ} {t : ℝ} (ht : t ≤ (j : ℝ) / (2 : ℝ) ^ n) :
    dyadicAvg n t j = 0 := by
  unfold dyadicAvg
  have hle : (j : ℝ) / (2 : ℝ) ^ n ≤ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
  rw [min_eq_left (ht.trans hle), min_eq_left ht, sub_self, mul_zero]

private lemma dyadicAvg_eq_one_of_ge {n j : ℕ} {t : ℝ} (ht : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ t) :
    dyadicAvg n t j = 1 := by
  unfold dyadicAvg
  have hle : (j : ℝ) / (2 : ℝ) ^ n ≤ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
  rw [min_eq_right ht, min_eq_right (hle.trans ht), ← sub_div, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left]
  field_simp

private lemma dyadicAvg_split (n j : ℕ) (t : ℝ) :
    dyadicAvg n t j = (dyadicAvg (n + 1) t (2 * j) + dyadicAvg (n + 1) t (2 * j + 1)) / 2 := by
  unfold dyadicAvg
  have h1 : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j : ℝ) / (2 : ℝ) ^ n := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]; field_simp
  have h2 : ((2 * j + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [h1, h2, pow_succ']
  ring

private lemma schauder_level_abs_le (n j : ℕ) (hj : j < 2 ^ n) (t : ℝ) :
    |schauder (2 ^ n + j) t| ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2 := by
  rw [schauder_pow_add n j hj t, abs_mul, abs_of_nonneg (by positivity)]
  have h1 := dyadicAvg_bounds (n + 1) (2 * j) t
  have h2 := dyadicAvg_bounds (n + 1) (2 * j + 1) t
  have habs : |dyadicAvg (n + 1) t (2 * j) - dyadicAvg (n + 1) t (2 * j + 1)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2 * |dyadicAvg (n + 1) t (2 * j) - dyadicAvg (n + 1) t (2 * j + 1)|
      ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2 * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := mul_one _

/-- At level `n`, `schauder (2^n + j) t = 0` outside `(j / 2^n, (j + 1) / 2^n)`. -/
private lemma schauder_eq_zero_of_outside (n j : ℕ) (hj : j < 2 ^ n) {t : ℝ}
    (hout : t ≤ (j : ℝ) / (2 : ℝ) ^ n ∨ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ t) :
    schauder (2 ^ n + j) t = 0 := by
  rw [schauder_pow_add n j hj t]
  rcases hout with hle | hge
  · have h1 : t ≤ ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
      have : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j : ℝ) / (2 : ℝ) ^ n := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]; field_simp
      linarith
    have h2 : t ≤ ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) :=
      h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity))
    rw [dyadicAvg_eq_zero_of_le h1, dyadicAvg_eq_zero_of_le h2, sub_self, mul_zero]
  · have h2 : ((2 * j + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ t := by
      have : ((2 * j + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        rw [pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
      linarith
    have h1 : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ t :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)).trans h2
    rw [dyadicAvg_eq_one_of_ge h1, dyadicAvg_eq_one_of_ge h2, sub_self, mul_zero]

/-- At any `t`, at most ONE `j < 2^n` has `schauder (2^n + j) t ≠ 0`, so the level-`n` sum is
bounded by `(max_{j < 2^n} |c j|) * (Real.sqrt (2^n))⁻¹ / 2`. -/
private lemma abs_sum_schauder_level_le (n : ℕ) (c : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ j < 2 ^ n, |c j| ≤ B) (t : ℝ) :
    |∑ j ∈ Finset.range (2 ^ n), c j * schauder (2 ^ n + j) t| ≤
      B * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2) := by
  by_cases hex : ∃ j ∈ Finset.range (2 ^ n), schauder (2 ^ n + j) t ≠ 0
  · rcases hex with ⟨j₀, hj₀, hne⟩
    have huniq : ∀ j ∈ Finset.range (2 ^ n), j ≠ j₀ → c j * schauder (2 ^ n + j) t = 0 := by
      intro j hj hne_j
      have h0 : (j₀ : ℝ) / (2 : ℝ) ^ n < t ∧ t < ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        by_contra hnot
        rw [not_and_or, not_lt, not_lt] at hnot
        exact hne (schauder_eq_zero_of_outside n j₀ (Finset.mem_range.mp hj₀) hnot)
      have hout : t ≤ (j : ℝ) / (2 : ℝ) ^ n ∨ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ t := by
        rcases lt_or_gt_of_ne hne_j with hlt | hgt
        · right
          have : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (j₀ : ℝ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
          linarith [h0.1]
        · left
          have : ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (j : ℝ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (by positivity)
          linarith [h0.2]
      rw [schauder_eq_zero_of_outside n j (Finset.mem_range.mp hj) hout, mul_zero]
    rw [Finset.sum_eq_single j₀ huniq (fun h => absurd hj₀ h), abs_mul]
    exact mul_le_mul (hc j₀ (Finset.mem_range.mp hj₀))
      (schauder_level_abs_le n j₀ (Finset.mem_range.mp hj₀) t) (abs_nonneg _) hB
  · push_neg at hex
    have hzero : ∑ j ∈ Finset.range (2 ^ n), c j * schauder (2 ^ n + j) t = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hex j hj, mul_zero]
    rw [hzero, abs_zero]
    positivity

/-- Exact finite Parseval identity for Schauder functions on `[0, 1]`. -/
private lemma schauder_parseval_eq (L : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (2 ^ L), schauder k s * schauder k t =
      ((2 : ℝ) ^ L)⁻¹ * ∑ j ∈ Finset.range (2 ^ L), dyadicAvg L s j * dyadicAvg L t j := by
  induction L with
  | zero =>
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton, inv_one, one_mul, schauder,
        dyadicAvg, Nat.cast_zero, zero_div, zero_add, Nat.cast_one, div_one]
      rw [min_eq_left hs.2, min_eq_right hs.1, min_eq_left ht.2, min_eq_right ht.1, sub_zero, sub_zero]
  | succ L ih =>
      have hsplit_sum : ∑ k ∈ Finset.range (2 ^ (L + 1)), schauder k s * schauder k t =
          (∑ k ∈ Finset.range (2 ^ L), schauder k s * schauder k t) +
          (∑ j ∈ Finset.range (2 ^ L), schauder (2 ^ L + j) s * schauder (2 ^ L + j) t) := by
        rw [show 2 ^ (L + 1) = 2 ^ L + 2 ^ L by ring, Finset.sum_range_add]
      rw [hsplit_sum, ih]
      have hrhs_split : ∑ j ∈ Finset.range (2 ^ (L + 1)), dyadicAvg (L + 1) s j * dyadicAvg (L + 1) t j =
          ∑ j ∈ Finset.range (2 ^ L),
            (dyadicAvg (L + 1) s (2 * j) * dyadicAvg (L + 1) t (2 * j) +
             dyadicAvg (L + 1) s (2 * j + 1) * dyadicAvg (L + 1) t (2 * j + 1)) := by
        rw [pow_succ']
        induction (2 ^ L) with
        | zero => simp
        | succ m ihm =>
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              ihm, Finset.sum_range_succ]
            ring
      rw [hrhs_split, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjL : j < 2 ^ L := Finset.mem_range.mp hj
      rw [schauder_pow_add L j hjL s, schauder_pow_add L j hjL t,
        dyadicAvg_split L j s, dyadicAvg_split L j t]
      have hsq : ((Real.sqrt ((2 : ℝ) ^ L))⁻¹) ^ 2 = ((2 : ℝ) ^ L)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      have hpow1 : ((2 : ℝ) ^ (L + 1))⁻¹ = ((2 : ℝ) ^ L)⁻¹ / 2 := by rw [pow_succ']; field_simp
      rw [hpow1]
      set a1 := dyadicAvg (L + 1) s (2 * j)
      set b1 := dyadicAvg (L + 1) s (2 * j + 1)
      set a2 := dyadicAvg (L + 1) t (2 * j)
      set b2 := dyadicAvg (L + 1) t (2 * j + 1)
      calc ((2 : ℝ) ^ L)⁻¹ * ((a1 + b1) / 2 * ((a2 + b2) / 2)) +
            (Real.sqrt ((2 : ℝ) ^ L))⁻¹ / 2 * (a1 - b1) *
              ((Real.sqrt ((2 : ℝ) ^ L))⁻¹ / 2 * (a2 - b2))
          = ((2 : ℝ) ^ L)⁻¹ * ((a1 + b1) / 2 * ((a2 + b2) / 2)) +
            ((Real.sqrt ((2 : ℝ) ^ L))⁻¹) ^ 2 * ((a1 - b1) * (a2 - b2) / 4) := by ring
        _ = ((2 : ℝ) ^ L)⁻¹ / 2 * (a1 * a2 + b1 * b2) := by rw [hsq]; ring

/-- Quantitative Parseval convergence: `|∑_{k < 2^L} Λ_k(s) Λ_k(t) - min s t| ≤ 2^{-L}`. -/
private lemma schauder_parseval_dist_le (L : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |∑ k ∈ Finset.range (2 ^ L), schauder k s * schauder k t - min s t| ≤ ((2 : ℝ) ^ L)⁻¹ := by
  rw [schauder_parseval_eq L hs ht]
  -- WLOG `s ≤ t`
  suffices h : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
      |((2 : ℝ) ^ L)⁻¹ * ∑ j ∈ Finset.range (2 ^ L), dyadicAvg L u j * dyadicAvg L v j - u| ≤
        ((2 : ℝ) ^ L)⁻¹ by
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst]; exact h s t hs ht hst
    · rw [min_eq_right hts]
      have hcomm : ∑ j ∈ Finset.range (2 ^ L), dyadicAvg L s j * dyadicAvg L t j =
          ∑ j ∈ Finset.range (2 ^ L), dyadicAvg L t j * dyadicAvg L s j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; exact h t s ht hs hts
  intro u v hu hv huv
  by_cases hu1 : u = 1
  · have hv1 : v = 1 := le_antisymm hv.2 (hu1 ▸ huv)
    rw [hu1, hv1]
    have hsum : ∑ j ∈ Finset.range (2 ^ L), dyadicAvg L 1 j * dyadicAvg L 1 j = (2 : ℝ) ^ L := by
      have : ∀ j ∈ Finset.range (2 ^ L), dyadicAvg L 1 j * dyadicAvg L 1 j = 1 := fun j hj => by
        rw [dyadicAvg_one L j (Finset.mem_range.mp hj), mul_one]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      norm_cast
    rw [hsum, inv_mul_cancel₀ (by positivity), sub_self, abs_zero]; positivity
  · have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
    let j₀ : ℕ := ⌊(2 : ℝ) ^ L * u⌋₊
    have hj₀_lt : j₀ < 2 ^ L := by
      refine (Nat.floor_lt (mul_nonneg (by positivity) hu.1)).mpr ?_
      have : (2 : ℝ) ^ L * u < (2 : ℝ) ^ L * 1 := mul_lt_mul_of_pos_left hu_lt1 (by positivity)
      simpa using this
    have hu_lo : (j₀ : ℝ) / (2 : ℝ) ^ L ≤ u := by
      rw [div_le_iff₀ (by positivity), mul_comm]; exact Nat.floor_le (mul_nonneg (by positivity) hu.1)
    have hu_hi : u < ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L := by
      rw [lt_div_iff₀ (by positivity), mul_comm, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    -- Compare the sum with `j₀`: terms `< j₀` are `1`, term `j₀` is in `[0, 1]`, terms `> j₀` are `0`
    have hterm_lt : ∀ j < j₀, dyadicAvg L u j * dyadicAvg L v j = 1 := fun j hj => by
      have h1 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ u :=
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) (by positivity)).trans hu_lo
      rw [dyadicAvg_eq_one_of_ge h1, dyadicAvg_eq_one_of_ge (h1.trans huv), mul_one]
    have hterm_gt : ∀ j > j₀, dyadicAvg L u j * dyadicAvg L v j = 0 := fun j hj => by
      have h1 : u ≤ (j : ℝ) / (2 : ℝ) ^ L :=
        hu_hi.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) (by positivity))
      rw [dyadicAvg_eq_zero_of_le h1, zero_mul]
    have hsum_eq : ∑ j ∈ Finset.range (2 ^ L), dyadicAvg L u j * dyadicAvg L v j =
        (j₀ : ℝ) + dyadicAvg L u j₀ * dyadicAvg L v j₀ := by
      have h1 : Finset.range (2 ^ L) = Finset.range (j₀ + 1) ∪ (Finset.range (2 ^ L) \ Finset.range (j₀ + 1)) := by
        rw [Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_of_lt hj₀_lt))]
      rw [h1, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_range_succ]
      have htail0 : ∑ j ∈ Finset.range (2 ^ L) \ Finset.range (j₀ + 1),
          dyadicAvg L u j * dyadicAvg L v j = 0 :=
        Finset.sum_eq_zero fun j hj => hterm_gt j (by
          have := (Finset.mem_sdiff.mp hj).2; rw [Finset.mem_range] at this; omega)
      have hhead : ∑ j ∈ Finset.range j₀, dyadicAvg L u j * dyadicAvg L v j = (j₀ : ℝ) := by
        rw [Finset.sum_congr rfl (fun j hj => hterm_lt j (Finset.mem_range.mp hj)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [htail0, add_zero, hhead]
    rw [hsum_eq, mul_add]
    have hprod_b : 0 ≤ dyadicAvg L u j₀ * dyadicAvg L v j₀ ∧
        dyadicAvg L u j₀ * dyadicAvg L v j₀ ≤ 1 := by
      have hbu := dyadicAvg_bounds L j₀ u
      have hbv := dyadicAvg_bounds L j₀ v
      exact ⟨mul_nonneg hbu.1 hbv.1, by nlinarith⟩
    have hlo_sum : (j₀ : ℝ) / (2 : ℝ) ^ L ≤
        ((2 : ℝ) ^ L)⁻¹ * (j₀ : ℝ) + ((2 : ℝ) ^ L)⁻¹ * (dyadicAvg L u j₀ * dyadicAvg L v j₀) := by
      rw [div_eq_inv_mul]; linarith [mul_nonneg (inv_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)).le hprod_b.1]
    have hhi_sum : ((2 : ℝ) ^ L)⁻¹ * (j₀ : ℝ) + ((2 : ℝ) ^ L)⁻¹ * (dyadicAvg L u j₀ * dyadicAvg L v j₀) ≤
        ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L := by
      rw [Nat.cast_add, Nat.cast_one, add_div, div_eq_inv_mul, one_div]
      linarith [mul_le_mul_of_nonneg_left hprod_b.2 (inv_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)).le]
    have hwidth : ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L - (j₀ : ℝ) / (2 : ℝ) ^ L = ((2 : ℝ) ^ L)⁻¹ := by
      rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]
    rw [abs_le]
    constructor <;> linarith

/-- Probability space `Ω = (Fin 2 × ℕ × ℕ) → ℝ` with i.i.d. `N(0, 1)` coordinates. -/
private abbrev BSpace := (Fin 2 × ℕ × ℕ) → ℝ

private noncomputable def PGauss : Measure BSpace :=
  Measure.infinitePi (fun _ : Fin 2 × ℕ × ℕ => gaussianReal 0 1)

private instance PGauss_isProb : IsProbabilityMeasure PGauss := by
  unfold PGauss; infer_instance

/-- Chernoff tail bound for `gaussianReal 0 1`: `P(|X| ≥ r) ≤ 4 e^{1/2} e^{-r}` for `r ≥ 0`. -/
private lemma gaussianReal_abs_tail (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-r)) := by
  have hpos : gaussianReal 0 1 {x : ℝ | r ≤ x} ≤ ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) := by
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := gaussianReal 0 1) (f := fun x => ENNReal.ofReal (Real.exp x))
      (Measurable.ennreal_ofReal Real.continuous_exp.measurable).aemeasurable (ENNReal.ofReal (Real.exp r))
    have hsub : {x : ℝ | r ≤ x} ⊆ {x : ℝ | ENNReal.ofReal (Real.exp r) ≤ ENNReal.ofReal (Real.exp x)} :=
      fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
    have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂gaussianReal 0 1 = ENNReal.ofReal (Real.exp (1 / 2)) := by
      have hmgf := congr_fun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 1
      dsimp [mgf] at hmgf
      simp only [one_mul, zero_mul, zero_add, NNReal.coe_one, one_pow] at hmgf
      have hint : Integrable (fun x : ℝ => Real.exp x) (gaussianReal 0 1) := by
        simpa [one_mul] using integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (Real.exp_pos x).le), hmgf]
    rw [hlint] at hmarkov
    have h1 : ENNReal.ofReal (Real.exp r) * gaussianReal 0 1 {x : ℝ | r ≤ x} ≤ ENNReal.ofReal (Real.exp (1 / 2)) :=
      (mul_le_mul' le_rfl (measure_mono hsub)).trans hmarkov
    have h2 := mul_le_mul' (le_rfl : ENNReal.ofReal (Real.exp (-r)) ≤ _) h1
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_comm (Real.exp (-r))] at h2
    exact h2
  have hneg : gaussianReal 0 1 {x : ℝ | r ≤ -x} ≤ ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) := by
    have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    have hEq : gaussianReal 0 1 {x : ℝ | r ≤ -x} = gaussianReal 0 1 {x : ℝ | r ≤ x} := by
      conv_rhs => rw [← hsym]
      have hm : MeasurableSet {x : ℝ | r ≤ x} := isClosed_Ici.measurableSet
      rw [Measure.map_apply measurable_neg hm]
      rfl
    rw [hEq]; exact hpos
  have hcov : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x} := fun x hx => by
    rcases le_abs.mp (show r ≤ |x| from hx) with h | h <;> [exact Or.inl h; exact Or.inr h]
  calc gaussianReal 0 1 {x : ℝ | r ≤ |x|}
      ≤ gaussianReal 0 1 {x : ℝ | r ≤ x} + gaussianReal 0 1 {x : ℝ | r ≤ -x} :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) +
        ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) := add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-r)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma PGauss_coord_abs_tail (idx : Fin 2 × ℕ × ℕ) (r : ℝ) :
    PGauss {ω : BSpace | r ≤ |ω idx|} ≤ ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-r)) := by
  have hmap : PGauss.map (fun ω : BSpace => ω idx) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval _ idx
  have hmeas : MeasurableSet {x : ℝ | r ≤ |x|} := isClosed_le continuous_const continuous_abs |>.measurableSet
  have heq : PGauss {ω : BSpace | r ≤ |ω idx|} = gaussianReal 0 1 {x : ℝ | r ≤ |x|} := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply idx) hmeas]; rfl
  rw [heq]; exact gaussianReal_abs_tail r

/-- Event of almost-surely uniformly convergent Schauder series for all coordinates and time blocks. -/
private def GoodBM : Set BSpace :=
  {ω | ∀ (c : Fin 2) (m : ℕ), ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ j < 2 ^ n, |ω (c, m, 2 ^ n + j)| ≤ (n : ℝ)}

private lemma measurableSet_GoodBM : MeasurableSet GoodBM := by
  have hEq : GoodBM = ⋂ c : Fin 2, ⋂ m : ℕ, ⋃ N₀ : ℕ, ⋂ n ≥ N₀, ⋂ j ∈ Finset.range (2 ^ n),
      {ω : BSpace | |ω (c, m, 2 ^ n + j)| ≤ (n : ℝ)} := by
    ext ω; simp [GoodBM]
  rw [hEq]
  refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N₀ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact (isClosed_le (continuous_abs.comp (continuous_apply _)) continuous_const).measurableSet

private lemma PGauss_GoodBM_eq_one : PGauss GoodBM = 1 := by
  rw [← prob_compl_eq_zero_iff measurableSet_GoodBM]
  have hcompl : GoodBMᶜ = ⋃ c : Fin 2, ⋃ m : ℕ,
      limsup (fun n : ℕ => ⋃ j ∈ Finset.range (2 ^ n), {ω : BSpace | (n : ℝ) < |ω (c, m, 2 ^ n + j)|}) atTop := by
    ext ω
    simp only [GoodBM, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_exists, not_le,
      Set.mem_iUnion, Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, Finset.mem_range,
      ge_iff_le, exists_prop]
  rw [hcompl]
  refine measure_iUnion_null fun c => measure_iUnion_null fun m => ?_
  refine measure_limsup_atTop_eq_zero ?_
  have hterm : ∀ n : ℕ,
      PGauss (⋃ j ∈ Finset.range (2 ^ n), {ω : BSpace | (n : ℝ) < |ω (c, m, 2 ^ n + j)|}) ≤
        ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n) := by
    intro n
    calc PGauss (⋃ j ∈ Finset.range (2 ^ n), {ω : BSpace | (n : ℝ) < |ω (c, m, 2 ^ n + j)|})
        ≤ ∑ j ∈ Finset.range (2 ^ n), PGauss {ω : BSpace | (n : ℝ) < |ω (c, m, 2 ^ n + j)|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range (2 ^ n), PGauss {ω : BSpace | (n : ℝ) ≤ |ω (c, m, 2 ^ n + j)|} :=
          Finset.sum_le_sum fun j _ => measure_mono (fun ω h => le_of_lt (show (n : ℝ) < |ω (c, m, 2 ^ n + j)| from h))
      _ ≤ ∑ _j ∈ Finset.range (2 ^ n), ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-(n : ℝ))) :=
          Finset.sum_le_sum fun j _ => PGauss_coord_abs_tail _ _
      _ = ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, ← Real.exp_nat_mul, mul_one,
            div_eq_mul_inv, Real.exp_neg]
          ring
  have hratio : 2 / Real.exp 1 < 1 := by
    have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact (div_lt_one (Real.exp_pos 1)).mpr he
  have hsum : Summable (fun n : ℕ => 2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hratio).mul_left _
  exact ne_top_of_le_ne_top
    ((ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum) ▸ ENNReal.ofReal_ne_top)
    (ENNReal.tsum_le_tsum hterm)

/-- Level-`n` Schauder contribution for coordinate `c`, block `m`. -/
private noncomputable def levelTerm (ω : BSpace) (c : Fin 2) (m n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), ω (c, m, 2 ^ n + j) * schauder (2 ^ n + j) u

/-- Block Brownian motion on `[0, 1]` for coordinate `c`, block `m`. -/
private noncomputable def blockB (ω : BSpace) (c : Fin 2) (m : ℕ) (u : ℝ) : ℝ :=
  if ω ∈ GoodBM then ω (c, m, 0) * u + ∑' n : ℕ, levelTerm ω c m n u else 0

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma summable_n_mul_sqrt_inv :
    Summable (fun n : ℕ => (n : ℝ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2)) := by
  have hle : ∀ n : ℕ, (n : ℝ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2) ≤
      2 * ((5 / (4 * Real.sqrt 2)) ^ n) := by
    intro n
    have hbern : (1 : ℝ) + (n : ℝ) * (1 / 4) ≤ (1 + (1 / 4 : ℝ)) ^ n :=
      one_add_mul_le_pow (by norm_num) n
    have hn_le : (n : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ n := by
      have : (1 + (1 / 4 : ℝ)) = 5 / 4 := by norm_num
      rw [this] at hbern; linarith
    rw [sqrt_two_pow n, div_pow, mul_pow]
    calc (n : ℝ) * (((Real.sqrt 2) ^ n)⁻¹ / 2)
        ≤ (4 * (5 / 4 : ℝ) ^ n) * (((Real.sqrt 2) ^ n)⁻¹ / 2) :=
          mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = 2 * ((5 : ℝ) ^ n / ((4 : ℝ) ^ n * (Real.sqrt 2) ^ n)) := by
          rw [div_pow]; field_simp; ring
  have hlt1 : 5 / (4 * Real.sqrt 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact Summable.of_nonneg_of_le (fun n => by positivity) hle
    ((summable_geometric_of_lt_one (by positivity) hlt1).mul_left 2)

private lemma blockB_continuous (ω : BSpace) (c : Fin 2) (m : ℕ) :
    Continuous (blockB ω c m) := by
  unfold blockB
  split_ifs with hgood
  · refine (continuous_const.mul continuous_id).add ?_
    rcases hgood c m with ⟨N₀, hN₀⟩
    let Mbound : ℕ → ℝ := fun n =>
      if n < N₀ then (∑ j ∈ Finset.range (2 ^ n), |ω (c, m, 2 ^ n + j)|) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2)
      else (n : ℝ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2)
    have hMsum : Summable Mbound := by
      refine (summable_nat_add_iff N₀).mp ?_
      have heq : (fun n : ℕ => Mbound (n + N₀)) =
          fun n : ℕ => ((n + N₀ : ℕ) : ℝ) * ((Real.sqrt ((2 : ℝ) ^ (n + N₀)))⁻¹ / 2) := by
        funext n; simp [Mbound, show ¬ (n + N₀ < N₀) by omega]
      rw [heq]
      exact (summable_nat_add_iff N₀).mpr summable_n_mul_sqrt_inv
    refine continuous_tsum (fun n => ?_) hMsum (fun n u => ?_)
    · exact continuous_finset_sum _ fun j _ => continuous_const.mul (schauder_continuous _)
    · rw [Real.norm_eq_abs]
      by_cases hn : n < N₀
      · simp only [Mbound, hn, ↓reduceIte]
        exact abs_sum_schauder_level_le n (fun j => ω (c, m, 2 ^ n + j))
          (∑ j ∈ Finset.range (2 ^ n), |ω (c, m, 2 ^ n + j)|)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (fun j hj => Finset.single_le_sum (f := fun j => |ω (c, m, 2 ^ n + j)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj)) u
      · simp only [Mbound, hn, ↓reduceIte]
        exact abs_sum_schauder_level_le n (fun j => ω (c, m, 2 ^ n + j))
          (n : ℝ) (Nat.cast_nonneg n) (hN₀ n (by omega)) u
  · exact continuous_const

private lemma blockB_zero (ω : BSpace) (c : Fin 2) (m : ℕ) : blockB ω c m 0 = 0 := by
  unfold blockB
  split_ifs with hgood
  · have h0 : ∀ n : ℕ, levelTerm ω c m n 0 = 0 := fun n =>
      Finset.sum_eq_zero fun j _ => by rw [schauder_zero, mul_zero]
    simp [h0]
  · rfl

private lemma blockB_one (ω : BSpace) (c : Fin 2) (m : ℕ) :
    blockB ω c m 1 = if ω ∈ GoodBM then ω (c, m, 0) else 0 := by
  unfold blockB
  split_ifs with hgood
  · have h0 : ∀ n : ℕ, levelTerm ω c m n 1 = 0 := fun n =>
      Finset.sum_eq_zero fun j _ => by
        have hpos : 0 < 2 ^ n + j := by positivity
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, schauder_one_of_pos, mul_zero]
    simp [h0]
  · rfl

/-- Full 2D Brownian motion `B : BSpace → ℝ → Point 2` obtained by gluing blocks on `[m, m + 1]`. -/
private noncomputable def BM (ω : BSpace) (t : ℝ) : Point 2 := fun c =>
  if 0 ≤ t then
    (∑ m ∈ Finset.range ⌊t⌋₊, blockB ω c m 1) + blockB ω c ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))
  else 0

private lemma BM_zero (ω : BSpace) : BM ω 0 = 0 := by
  ext c; simp [BM, blockB_zero]

private lemma BM_continuousOn (ω : BSpace) : ContinuousOn (BM ω) (Set.Ici 0) := by
  rw [continuousOn_pi]
  intro c
  intro t₀ ht₀
  -- On `[m, m + 1]`, `BM ω t c = (∑ k < m, blockB ω c k 1) + blockB ω c m (t - m)`!
  have hseg : ∀ (m : ℕ) (t : ℝ), (m : ℝ) ≤ t → t ≤ (m + 1 : ℝ) →
      BM ω t c = (∑ k ∈ Finset.range m, blockB ω c k 1) + blockB ω c m (t - (m : ℝ)) := by
    intro m t hlo hhi
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) hlo
    simp only [BM, ht0, ↓reduceIte]
    rcases lt_or_eq_of_le hhi with hlt | heq
    · have hfl : ⌊t⌋₊ = m := (Nat.floor_eq_iff ht0).mpr ⟨hlo, hlt⟩
      rw [hfl]
    · rw [heq, show (m + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
        sub_self, blockB_zero, add_zero, Finset.sum_range_succ]
      congr 1; push_cast; simp
  -- Show continuity at `t₀ ≥ 0` from left and right on closed intervals `[m, m + 1]`
  let m := ⌊t₀⌋₊
  have hm_le : (m : ℝ) ≤ t₀ := Nat.floor_le ht₀
  have hm_lt : t₀ < (m + 1 : ℝ) := Nat.lt_floor_add_one t₀
  rcases lt_or_eq_of_le hm_le with hgt | heq
  · -- Interior point `m < t₀ < m + 1`
    have hcont : ContinuousAt (fun t => (∑ k ∈ Finset.range m, blockB ω c k 1) + blockB ω c m (t - (m : ℝ))) t₀ :=
      continuousAt_const.add ((blockB_continuous ω c m).continuousAt.comp (continuousAt_id.sub continuousAt_const))
    have hev : (fun t => BM ω t c) =ᶠ[𝓝 t₀]
        (fun t => (∑ k ∈ Finset.range m, blockB ω c k 1) + blockB ω c m (t - (m : ℝ))) :=
      Filter.mem_of_superset (Ioo_mem_nhds hgt hm_lt) fun t ht => hseg m t ht.1.le ht.2.le
    exact (hcont.congr_of_eventuallyEq hev).continuousWithinAt
  · -- Integer point `t₀ = m`
    by_cases hm0 : m = 0
    · have ht0_eq : t₀ = 0 := by linarith [show (m : ℝ) = 0 by simp [hm0]]
      rw [ht0_eq]
      have hcont : ContinuousWithinAt (fun t => blockB ω c 0 t) (Set.Ici 0) 0 :=
        (blockB_continuous ω c 0).continuousWithinAt
      refine hcont.congr_of_eventuallyEq ?_ (by simp [BM, blockB_zero])
      refine Filter.mem_of_superset (Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)) fun t ht => ?_
      have := hseg 0 t (by simpa using ht.1) (by simpa using ht.2.le); simpa using this
    · -- `m ≥ 1`: glue `[m - 1, m]` and `[m, m + 1]`
      have ht0_eq : t₀ = (m : ℝ) := heq.symm
      rw [ht0_eq]
      have hR : ContinuousWithinAt (fun t => BM ω t c) (Set.Ici (m : ℝ)) (m : ℝ) := by
        have hcont : ContinuousWithinAt
            (fun t => (∑ k ∈ Finset.range m, blockB ω c k 1) + blockB ω c m (t - (m : ℝ)))
            (Set.Ici (m : ℝ)) (m : ℝ) :=
          continuousWithinAt_const.add
            ((blockB_continuous ω c m).continuousAt.comp (continuousAt_id.sub continuousAt_const)).continuousWithinAt
        refine hcont.congr_of_eventuallyEq ?_ (hseg m m le_rfl (by linarith))
        refine Filter.mem_of_superset (Ico_mem_nhdsGE (by linarith : (m : ℝ) < (m : ℝ) + 1))
          fun t ht => hseg m t ht.1 ht.2.le
      have hL : ContinuousWithinAt (fun t => BM ω t c) (Set.Iic (m : ℝ)) (m : ℝ) := by
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hm0), Nat.cast_one]; ring
        have hcont : ContinuousWithinAt
            (fun t => (∑ k ∈ Finset.range (m - 1), blockB ω c k 1) + blockB ω c (m - 1) (t - ((m - 1 : ℕ) : ℝ)))
            (Set.Iic (m : ℝ)) (m : ℝ) :=
          continuousWithinAt_const.add
            ((blockB_continuous ω c (m - 1)).continuousAt.comp (continuousAt_id.sub continuousAt_const)).continuousWithinAt
        refine hcont.congr_of_eventuallyEq ?_ (hseg (m - 1) m (by linarith) (by linarith))
        refine Filter.mem_of_superset (Ioc_mem_nhdsLE (by linarith : ((m - 1 : ℕ) : ℝ) < (m : ℝ)))
          fun t ht => hseg (m - 1) t ht.1.le (by linarith [ht.2])
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩).continuousWithinAt

/-- Finite-level truncation `BM_trunc L ω t c` (only uses coordinates `k < 2 ^ L`). -/
private noncomputable def blockBTrunc (L : ℕ) (ω : BSpace) (c : Fin 2) (m : ℕ) (u : ℝ) : ℝ :=
  ω (c, m, 0) * u + ∑ n ∈ Finset.range L, levelTerm ω c m n u

private noncomputable def BMTrunc (L : ℕ) (ω : BSpace) (t : ℝ) : Point 2 := fun c =>
  if 0 ≤ t then
    (∑ m ∈ Finset.range ⌊t⌋₊, ω (c, m, 0)) + blockBTrunc L ω c ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))
  else 0

private lemma BMTrunc_measurable (L : ℕ) (t : ℝ) : Measurable (fun ω : BSpace => BMTrunc L ω t) := by
  refine measurable_pi_lambda _ fun c => ?_
  unfold BMTrunc blockBTrunc levelTerm
  split_ifs
  · fun_prop
  · exact measurable_const

private lemma BMTrunc_tendsto_BM {ω : BSpace} (hgood : ω ∈ GoodBM) (t : ℝ) :
    Tendsto (fun L => BMTrunc L ω t) atTop (𝓝 (BM ω t)) := by
  rw [tendsto_pi_nhds]
  intro c
  unfold BMTrunc BM
  split_ifs with ht
  · have hsum_eq : ∑ m ∈ Finset.range ⌊t⌋₊, blockB ω c m 1 = ∑ m ∈ Finset.range ⌊t⌋₊, ω (c, m, 0) :=
      Finset.sum_congr rfl fun m _ => by simp [blockB_one, hgood]
    rw [hsum_eq]
    refine tendsto_const_nhds.add ?_
    unfold blockBTrunc blockB
    simp only [hgood, ↓reduceIte]
    refine tendsto_const_nhds.add ?_
    -- Summability of `levelTerm ω c ⌊t⌋₊ n (t - ⌊t⌋₊)` for `ω ∈ GoodBM`
    rcases hgood c ⌊t⌋₊ with ⟨N₀, hN₀⟩
    have hsum : Summable (fun n => levelTerm ω c ⌊t⌋₊ n (t - (⌊t⌋₊ : ℝ))) := by
      refine (summable_nat_add_iff N₀).mp ?_
      refine Summable.of_norm_bounded (g := fun n => ((n + N₀ : ℕ) : ℝ) * ((Real.sqrt ((2 : ℝ) ^ (n + N₀)))⁻¹ / 2))
        ((summable_nat_add_iff N₀).mpr summable_n_mul_sqrt_inv) fun n => ?_
      rw [Real.norm_eq_abs]
      exact abs_sum_schauder_level_le (n + N₀) (fun j => ω (c, ⌊t⌋₊, 2 ^ (n + N₀) + j))
        ((n + N₀ : ℕ) : ℝ) (Nat.cast_nonneg _) (hN₀ (n + N₀) (by omega)) _
    exact hsum.hasSum.tendsto_sum_nat
  · exact tendsto_const_nhds

private lemma BM_measurable (t : ℝ) : Measurable (fun ω : BSpace => BM ω t) := by
  refine measurable_pi_lambda _ fun c => ?_
  have hEq : (fun ω : BSpace => BM ω t c) = fun ω => if ω ∈ GoodBM then BM ω t c else 0 := by
    funext ω; split_ifs with h
    · rfl
    · simp [BM, blockB, h]
  rw [hEq]
  refine measurable_of_tendsto_metrizable
    (f := fun (L : ℕ) (ω : BSpace) => if ω ∈ GoodBM then BMTrunc L ω t c else 0)
    (fun L => (((measurable_pi_apply c).comp (BMTrunc_measurable L t)).ite measurableSet_GoodBM measurable_const)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  split_ifs with h
  · exact (tendsto_pi_nhds.mp (BMTrunc_tendsto_BM h t)) c
  · exact tendsto_const_nhds

private lemma BM_coord_measurable (t : ℝ) (c : Fin 2) : Measurable (fun ω : BSpace => BM ω t c) :=
  (measurable_pi_apply c).comp (BM_measurable t)

private lemma aestronglyMeasurable_exp_I_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun x => Complex.exp (Complex.I * (f x : ℂ))) μ :=
  (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))).aestronglyMeasurable

private lemma aestronglyMeasurable_exp_ofReal_I {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun x => Complex.exp ((f x : ℂ) * Complex.I)) μ :=
  (Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hf).mul measurable_const)).aestronglyMeasurable

/-- Characteristic function of any finite linear combination of coordinates on `PGauss`. -/
private lemma PGauss_charFun_finset_sum (S : Finset (Fin 2 × ℕ × ℕ)) (w : (Fin 2 × ℕ × ℕ) → ℝ) :
    (∫ ω, Complex.exp (Complex.I * ((∑ idx ∈ S, w idx * ω idx : ℝ) : ℂ)) ∂PGauss) =
      (Real.exp (-(∑ idx ∈ S, (w idx) ^ 2) / 2) : ℂ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hfactor : (fun ω : BSpace => Complex.exp (Complex.I * ((∑ idx ∈ insert a S, w idx * ω idx : ℝ) : ℂ))) =
          fun ω => Complex.exp (Complex.I * ((w a * ω a : ℝ) : ℂ)) *
                   Complex.exp (Complex.I * ((∑ idx ∈ S, w idx * ω idx : ℝ) : ℂ)) := by
        funext ω
        rw [Finset.sum_insert ha, Complex.ofReal_add, mul_add, Complex.exp_add]
      rw [hfactor]
      -- Independence of `ω a` and `(ω idx)_{idx ∈ S}` on `PGauss = Measure.infinitePi ...`
      have hindep : IndepFun (fun ω : BSpace => Complex.exp (Complex.I * ((w a * ω a : ℝ) : ℂ)))
          (fun ω : BSpace => Complex.exp (Complex.I * ((∑ idx ∈ S, w idx * ω idx : ℝ) : ℂ))) PGauss := by
        have hi := iIndepFun_infinitePi (P := fun _ : Fin 2 × ℕ × ℕ => gaussianReal 0 1)
          (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
        have hdisj : Disjoint ({a} : Finset _) S := Finset.disjoint_singleton_left.mpr ha
        have hind_fin := hi.indepFun_finset ({a} : Finset _) S hdisj (fun idx => measurable_pi_apply idx)
        let f1 : (({a} : Finset (Fin 2 × ℕ × ℕ)) → ℝ) → ℂ := fun v => Complex.exp (Complex.I * ((w a * v ⟨a, Finset.mem_singleton_self a⟩ : ℝ) : ℂ))
        let f2 : (S → ℝ) → ℂ := fun v => Complex.exp (Complex.I * ((∑ idx : S, w idx.1 * v idx : ℝ) : ℂ))
        have hf1 : Measurable f1 :=
          Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_pi_apply _))))
        have hf2 : Measurable f2 :=
          Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (Finset.measurable_sum _ fun idx _ => measurable_const.mul (measurable_pi_apply idx))))
        have hcomp := hind_fin.comp hf1 hf2
        have h1eq : (fun ω : BSpace => Complex.exp (Complex.I * ((w a * ω a : ℝ) : ℂ))) =
            f1 ∘ (fun ω (i : ({a} : Finset (Fin 2 × ℕ × ℕ))) => ω i.1) := rfl
        have h2eq : (fun ω : BSpace => Complex.exp (Complex.I * ((∑ idx ∈ S, w idx * ω idx : ℝ) : ℂ))) =
            f2 ∘ (fun ω (i : S) => ω i.1) := by
          funext ω
          dsimp only [Function.comp_apply, f2]
          congr 2
          exact congr_arg Complex.ofReal (Finset.sum_coe_sort S (fun idx => w idx * ω idx)).symm
        rw [h1eq, h2eq]
        exact hcomp
      have h1_int : Integrable (fun ω : BSpace => Complex.exp (Complex.I * ((w a * ω a : ℝ) : ℂ))) PGauss :=
        Integrable.of_bound
          (aestronglyMeasurable_exp_I_ofReal (measurable_const.mul (measurable_pi_apply a))) 1
          (Eventually.of_forall fun ω => by rw [Complex.norm_exp_I_mul_ofReal])
      have h2_int : Integrable (fun ω : BSpace => Complex.exp (Complex.I * ((∑ idx ∈ S, w idx * ω idx : ℝ) : ℂ))) PGauss :=
        Integrable.of_bound
          (aestronglyMeasurable_exp_I_ofReal
            (Finset.measurable_sum S fun idx _ => measurable_const.mul (measurable_pi_apply idx))) 1
          (Eventually.of_forall fun ω => by rw [Complex.norm_exp_I_mul_ofReal])
      rw [hindep.integral_fun_mul_eq_mul_integral h1_int.aestronglyMeasurable h2_int.aestronglyMeasurable, ih]
      -- Compute the 1D Gaussian characteristic function `∫ exp(I * w a * ω a) ∂PGauss`
      have h1d : (∫ ω : BSpace, Complex.exp (Complex.I * ((w a * ω a : ℝ) : ℂ)) ∂PGauss) =
          (Real.exp (-((w a) ^ 2) / 2) : ℂ) := by
        have hmap : PGauss.map (fun ω : BSpace => ω a) = gaussianReal 0 1 :=
          Measure.infinitePi_map_eval _ a
        have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (w a)
        rw [charFun_apply_real] at hcf
        simp only [mul_zero, zero_mul, zero_sub, NNReal.coe_one, one_mul] at hcf
        have heq_int : (∫ ω : BSpace, Complex.exp (Complex.I * ((w a * ω a : ℝ) : ℂ)) ∂PGauss) =
            ∫ x : ℝ, Complex.exp (((w a : ℂ) * (x : ℂ)) * Complex.I) ∂gaussianReal 0 1 := by
          rw [← hmap, integral_map (measurable_pi_apply a).aemeasurable
            (Complex.continuous_exp.measurable.comp
              (((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const))).aestronglyMeasurable]
          congr 1; funext ω; rw [Complex.ofReal_mul]; congr 1; ring
        rw [heq_int]
        have hcf' : (∫ x : ℝ, Complex.exp (((w a : ℂ) * (x : ℂ)) * Complex.I) ∂gaussianReal 0 1) =
            Complex.exp (-((w a : ℂ) ^ 2) / 2) := by
          convert hcf using 1
          congr 1; simp; ring
        rw [hcf', Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [h1d, Finset.sum_insert ha, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 1; ring

/-- Exact Brownian law `brownianLaw PGauss BM`. -/
private lemma BM_brownianLaw : brownianLaw PGauss BM := by
  refine ⟨fun ω => ⟨BM_zero ω, BM_continuousOn ω⟩, fun t _ => BM_measurable t, ?_⟩
  intro n t ht a
  -- Express `∑ i, ∑ c, a i c * BMTrunc L ω (t i) c` as a finite linear combination of coordinates
  let Mmax : ℕ := (Finset.univ.sup fun i : Fin n => ⌊t i⌋₊) + 1
  let coeff : ℕ → (Fin 2 × ℕ × ℕ) → ℝ := fun L idx =>
    let c := idx.1; let m := idx.2.1; let k := idx.2.2
    ∑ i : Fin n, a i c *
      (if m < ⌊t i⌋₊ then (if k = 0 then 1 else 0)
       else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ))
       else 0)
  let S (L : ℕ) : Finset (Fin 2 × ℕ × ℕ) :=
    (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.range Mmax ×ˢ Finset.range (2 ^ L))
  have hlin : ∀ (L : ℕ) (ω : BSpace),
      (∑ i : Fin n, ∑ c : Fin 2, a i c * BMTrunc L ω (t i) c) =
        ∑ idx ∈ S L, coeff L idx * ω idx := by
    intro L ω
    have hblock : ∀ (i : Fin n) (c : Fin 2),
        BMTrunc L ω (t i) c =
          ∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
            (if m < ⌊t i⌋₊ then (if k = 0 then 1 else 0)
             else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ))
             else 0) * ω (c, m, k) := by
      intro i c
      have hfl_lt : ⌊t i⌋₊ < Mmax :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin n => ⌊t j⌋₊) (Finset.mem_univ i))
      have h0_lt : 0 < 2 ^ L := by positivity
      -- Split `∑ k < 2^L` into `k = 0` plus `∑ l < L, ∑ j < 2^l`
      have hsum_k : ∀ (L' : ℕ) (f : ℕ → ℝ), ∑ k ∈ Finset.range (2 ^ L'), f k =
          f 0 + ∑ l ∈ Finset.range L', ∑ j ∈ Finset.range (2 ^ l), f (2 ^ l + j) := by
        intro L' f
        induction L' with
        | zero => simp
        | succ L' ihL =>
            rw [show 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' by ring, Finset.sum_range_add, ihL,
              Finset.sum_range_succ, add_assoc]
      have hsplit_m : ∀ g : ℕ → ℝ, ∑ m ∈ Finset.range Mmax, g m =
          (∑ m ∈ Finset.range ⌊t i⌋₊, g m) + g ⌊t i⌋₊ +
            ∑ m ∈ Finset.range Mmax \ Finset.range (⌊t i⌋₊ + 1), g m := by
        intro g
        have hsub : Finset.range (⌊t i⌋₊ + 1) ⊆ Finset.range Mmax :=
          Finset.range_mono (Nat.succ_le_of_lt hfl_lt)
        rw [← Finset.sum_range_succ, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hsub]
      rw [hsplit_m]
      have htail0 : ∑ m ∈ Finset.range Mmax \ Finset.range (⌊t i⌋₊ + 1),
          ∑ k ∈ Finset.range (2 ^ L),
            (if m < ⌊t i⌋₊ then (if k = 0 then 1 else 0)
             else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) * ω (c, m, k) = 0 :=
        Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => by
          have hnot : ¬ (m < ⌊t i⌋₊ + 1) := by
            have := (Finset.mem_sdiff.mp hm).2; rwa [Finset.mem_range] at this
          have h1 : ¬ (m < ⌊t i⌋₊) := by omega
          have h2 : m ≠ ⌊t i⌋₊ := by omega
          simp [h1, h2]
      have hhead : ∑ m ∈ Finset.range ⌊t i⌋₊, ∑ k ∈ Finset.range (2 ^ L),
          (if m < ⌊t i⌋₊ then (if k = 0 then 1 else 0)
           else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) * ω (c, m, k) =
          ∑ m ∈ Finset.range ⌊t i⌋₊, ω (c, m, 0) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt : m < ⌊t i⌋₊ := Finset.mem_range.mp hm
        rw [Finset.sum_eq_single 0 (fun k _ hk0 => by simp [hmlt, hk0])
          (fun h => absurd (Finset.mem_range.mpr h0_lt) h)]
        simp [hmlt]
      have hmid : ∑ k ∈ Finset.range (2 ^ L),
          (if ⌊t i⌋₊ < ⌊t i⌋₊ then (if k = 0 then 1 else 0)
           else if ⌊t i⌋₊ = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) * ω (c, ⌊t i⌋₊, k) =
          blockBTrunc L ω c ⌊t i⌋₊ (t i - (⌊t i⌋₊ : ℝ)) := by
        simp only [lt_self_iff_false, ↓reduceIte]
        rw [hsum_k]
        unfold blockBTrunc levelTerm
        simp only [schauder]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [htail0, add_zero, hhead, hmid]
      simp [BMTrunc, ht i]
    simp_rw [hblock, Finset.mul_sum]
    dsimp only [S]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [coeff]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Compute the limit of `∑ idx ∈ S L, (coeff L idx)^2` as `L → ∞`
  have hvar_tend : Tendsto (fun L : ℕ => ∑ idx ∈ S L, (coeff L idx) ^ 2) atTop
      (𝓝 (∑ i : Fin n, ∑ j : Fin n, min (t i) (t j) * (∑ c : Fin 2, a i c * a j c))) := by
    -- Expand `(coeff L idx)^2` and swap sums: for each `(i, j, c)`, the inner sum over `(m, k)` is within `2^{-L}` of `min (t i) (t j)`!
    have hexpand : ∀ L : ℕ, ∑ idx ∈ S L, (coeff L idx) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
            (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
            (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0)) *
          (∑ c : Fin 2, a i c * a j c) := by
      intro L
      dsimp only [S, coeff]
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_product]
      -- Reorder sums cleanly using `Finset.sum_comm`
      calc ∑ c : Fin 2, ∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
            ∑ i : Fin n, ∑ j : Fin n,
              a i c *
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
              (a j c *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0))
          = ∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
              ∑ c : Fin 2,
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) *
                (a i c * a j c) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m; arg 2; ext k; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m; arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; arg 2; ext m; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun c _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hexpand]
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      Tendsto.mul_const _ ?_
    -- Show `∑ m < Mmax, ∑ k < 2^L, φ_i(m,k) * φ_j(m,k) → min (t i) (t j)`!
    have hinner : ∀ L : ℕ,
        |(∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
          (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
           else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
          (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
           else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0)) -
          min (t i) (t j)| ≤ ((2 : ℝ) ^ L)⁻¹ := by
      intro L
      have h0_lt : 0 < 2 ^ L := by positivity
      have hmi : ⌊t i⌋₊ < Mmax :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun r : Fin n => ⌊t r⌋₊) (Finset.mem_univ i))
      have hmj : ⌊t j⌋₊ < Mmax :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun r : Fin n => ⌊t r⌋₊) (Finset.mem_univ j))
      have hfi : t i - (⌊t i⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le (ht i)), by linarith [Nat.lt_floor_add_one (t i)]⟩
      have hfj : t j - (⌊t j⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le (ht j)), by linarith [Nat.lt_floor_add_one (t j)]⟩
      -- Case split on `⌊t i⌋₊` vs `⌊t j⌋₊`
      rcases lt_trichotomy ⌊t i⌋₊ ⌊t j⌋₊ with hlt | heq | hgt
      · have hmin : min (t i) (t j) = t i := min_eq_left (by
          have h1 : t i < (⌊t i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (⌊t j⌋₊ : ℝ) ≤ t j := Nat.floor_le (ht j)
          have h3 : (⌊t i⌋₊ : ℝ) + 1 ≤ (⌊t j⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith)
        have hsum_eq : (∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
            (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
            (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0)) = t i := by
          have hsplit : Finset.range Mmax = Finset.range (⌊t i⌋₊ + 1) ∪ (Finset.range Mmax \ Finset.range (⌊t i⌋₊ + 1)) :=
            (Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_of_lt hmi))).symm
          rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_range_succ]
          have htail0 : ∑ m ∈ Finset.range Mmax \ Finset.range (⌊t i⌋₊ + 1),
              ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = 0 :=
            Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => by
              have : ¬ (m < ⌊t i⌋₊ + 1) := by have := (Finset.mem_sdiff.mp hm).2; rwa [Finset.mem_range] at this
              simp [show ¬ (m < ⌊t i⌋₊) by omega, show m ≠ ⌊t i⌋₊ by omega]
          have hhead : ∑ m ∈ Finset.range ⌊t i⌋₊,
              ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = (⌊t i⌋₊ : ℝ) := by
            have : ∀ m ∈ Finset.range ⌊t i⌋₊, ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = 1 := fun m hm => by
              have hm1 : m < ⌊t i⌋₊ := Finset.mem_range.mp hm
              have hm2 : m < ⌊t j⌋₊ := lt_trans hm1 hlt
              rw [Finset.sum_eq_single 0 (fun k _ hk0 => by simp [hm1, hm2, hk0])
                (fun h => absurd (Finset.mem_range.mpr h0_lt) h)]
              simp [hm1, hm2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          have hmid : ∑ k ∈ Finset.range (2 ^ L),
              (if ⌊t i⌋₊ < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
               else if ⌊t i⌋₊ = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
              (if ⌊t i⌋₊ < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
               else if ⌊t i⌋₊ = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = t i - (⌊t i⌋₊ : ℝ) := by
            rw [Finset.sum_eq_single 0 (fun k _ hk0 => by simp [hlt, hk0])
              (fun h => absurd (Finset.mem_range.mpr h0_lt) h)]
            have hsch0 : schauder 0 (t i - (⌊t i⌋₊ : ℝ)) = t i - (⌊t i⌋₊ : ℝ) := rfl
            simp [hlt, hsch0]
          rw [htail0, add_zero, hhead, hmid]; ring
        rw [hsum_eq, hmin, sub_self, abs_zero]; positivity
      · -- Equal floors `⌊t i⌋₊ = ⌊t j⌋₊`: use `schauder_parseval_dist_le`!
        have hmin : min (t i) (t j) = (⌊t i⌋₊ : ℝ) + min (t i - (⌊t i⌋₊ : ℝ)) (t j - (⌊t j⌋₊ : ℝ)) := by
          rw [← heq]; rw [← min_add_add_left]; simp
        have hsum_eq : (∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
            (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
            (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0)) =
            (⌊t i⌋₊ : ℝ) + ∑ k ∈ Finset.range (2 ^ L),
              schauder k (t i - (⌊t i⌋₊ : ℝ)) * schauder k (t j - (⌊t j⌋₊ : ℝ)) := by
          have hsplit : Finset.range Mmax = Finset.range (⌊t i⌋₊ + 1) ∪ (Finset.range Mmax \ Finset.range (⌊t i⌋₊ + 1)) :=
            (Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_of_lt hmi))).symm
          rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_range_succ]
          have htail0 : ∑ m ∈ Finset.range Mmax \ Finset.range (⌊t i⌋₊ + 1),
              ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = 0 :=
            Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => by
              have : ¬ (m < ⌊t i⌋₊ + 1) := by have := (Finset.mem_sdiff.mp hm).2; rwa [Finset.mem_range] at this
              simp [show ¬ (m < ⌊t i⌋₊) by omega, show m ≠ ⌊t i⌋₊ by omega]
          have hhead : ∑ m ∈ Finset.range ⌊t i⌋₊,
              ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = (⌊t i⌋₊ : ℝ) := by
            have : ∀ m ∈ Finset.range ⌊t i⌋₊, ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = 1 := fun m hm => by
              have hm1 : m < ⌊t i⌋₊ := Finset.mem_range.mp hm
              have hm2 : m < ⌊t j⌋₊ := heq ▸ hm1
              rw [Finset.sum_eq_single 0 (fun k _ hk0 => by simp [hm1, hm2, hk0])
                (fun h => absurd (Finset.mem_range.mpr h0_lt) h)]
              simp [hm1, hm2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          have hmid : ∑ k ∈ Finset.range (2 ^ L),
              (if ⌊t i⌋₊ < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
               else if ⌊t i⌋₊ = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
              (if ⌊t i⌋₊ < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
               else if ⌊t i⌋₊ = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) =
              ∑ k ∈ Finset.range (2 ^ L),
                schauder k (t i - (⌊t i⌋₊ : ℝ)) * schauder k (t j - (⌊t j⌋₊ : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => by simp only [heq, lt_self_iff_false, ↓reduceIte]
          rw [htail0, add_zero, hhead, hmid]
        rw [hsum_eq, hmin, add_sub_add_left_eq_sub]
        exact schauder_parseval_dist_le L hfi hfj
      · have hmin : min (t i) (t j) = t j := min_eq_right (by
          have h1 : t j < (⌊t j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (⌊t i⌋₊ : ℝ) ≤ t i := Nat.floor_le (ht i)
          have h3 : (⌊t j⌋₊ : ℝ) + 1 ≤ (⌊t i⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith)
        have hsum_eq : (∑ m ∈ Finset.range Mmax, ∑ k ∈ Finset.range (2 ^ L),
            (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
            (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
             else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0)) = t j := by
          have hsplit : Finset.range Mmax = Finset.range (⌊t j⌋₊ + 1) ∪ (Finset.range Mmax \ Finset.range (⌊t j⌋₊ + 1)) :=
            (Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_of_lt hmj))).symm
          rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_range_succ]
          have htail0 : ∑ m ∈ Finset.range Mmax \ Finset.range (⌊t j⌋₊ + 1),
              ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = 0 :=
            Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => by
              have : ¬ (m < ⌊t j⌋₊ + 1) := by have := (Finset.mem_sdiff.mp hm).2; rwa [Finset.mem_range] at this
              simp [show ¬ (m < ⌊t j⌋₊) by omega, show m ≠ ⌊t j⌋₊ by omega]
          have hhead : ∑ m ∈ Finset.range ⌊t j⌋₊,
              ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = (⌊t j⌋₊ : ℝ) := by
            have : ∀ m ∈ Finset.range ⌊t j⌋₊, ∑ k ∈ Finset.range (2 ^ L),
                (if m < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
                (if m < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
                 else if m = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = 1 := fun m hm => by
              have hm1 : m < ⌊t j⌋₊ := Finset.mem_range.mp hm
              have hm2 : m < ⌊t i⌋₊ := lt_trans hm1 hgt
              rw [Finset.sum_eq_single 0 (fun k _ hk0 => by simp [hm1, hm2, hk0])
                (fun h => absurd (Finset.mem_range.mpr h0_lt) h)]
              simp [hm1, hm2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          have hmid : ∑ k ∈ Finset.range (2 ^ L),
              (if ⌊t j⌋₊ < ⌊t i⌋₊ then (if k = 0 then (1 : ℝ) else 0)
               else if ⌊t j⌋₊ = ⌊t i⌋₊ then schauder k (t i - (⌊t i⌋₊ : ℝ)) else 0) *
              (if ⌊t j⌋₊ < ⌊t j⌋₊ then (if k = 0 then (1 : ℝ) else 0)
               else if ⌊t j⌋₊ = ⌊t j⌋₊ then schauder k (t j - (⌊t j⌋₊ : ℝ)) else 0) = t j - (⌊t j⌋₊ : ℝ) := by
            rw [Finset.sum_eq_single 0 (fun k _ hk0 => by simp [hgt, hk0])
              (fun h => absurd (Finset.mem_range.mpr h0_lt) h)]
            have hsch0 : schauder 0 (t j - (⌊t j⌋₊ : ℝ)) = t j - (⌊t j⌋₊ : ℝ) := rfl
            simp [hgt, hsch0]
          rw [htail0, add_zero, hhead, hmid]; ring
        rw [hsum_eq, hmin, sub_self, abs_zero]; positivity
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => by simpa [Real.norm_eq_abs] using hinner L) ?_
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  -- Dominated convergence on `L → ∞`
  have hdom : Tendsto (fun L : ℕ => ∫ ω, Complex.exp (Complex.I *
      ((∑ i : Fin n, ∑ c : Fin 2, a i c * BMTrunc L ω (t i) c : ℝ) : ℂ)) ∂PGauss) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I *
        ((∑ i : Fin n, ∑ c : Fin 2, a i c * BM ω (t i) c : ℝ) : ℂ)) ∂PGauss)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun L => ?_)
      (integrable_const 1) (fun L => Eventually.of_forall fun ω => by
        rw [Complex.norm_exp_I_mul_ofReal]) ?_
    · have hmeas : Measurable (fun ω : BSpace => ∑ i : Fin n, ∑ c : Fin 2, a i c * BMTrunc L ω (t i) c) :=
        Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
          measurable_const.mul ((measurable_pi_apply c).comp (BMTrunc_measurable L (t i)))
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
        hmeas |>.aestronglyMeasurable
    · have hGood_ae : ∀ᵐ ω ∂PGauss, ω ∈ GoodBM := by
        rw [ae_iff]; exact (prob_compl_eq_zero_iff measurableSet_GoodBM).mpr PGauss_GoodBM_eq_one
      filter_upwards [hGood_ae] with ω hgood
      have hpt : Tendsto (fun L => ∑ i : Fin n, ∑ c : Fin 2, a i c * BMTrunc L ω (t i) c) atTop
          (𝓝 (∑ i : Fin n, ∑ c : Fin 2, a i c * BM ω (t i) c)) :=
        tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun c _ =>
          Tendsto.const_mul _ ((tendsto_pi_nhds.mp (BMTrunc_tendsto_BM hgood (t i))) c)
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt.tendsto.comp hpt
  have hrhs_tend : Tendsto (fun L : ℕ => ∫ ω, Complex.exp (Complex.I *
      ((∑ i : Fin n, ∑ c : Fin 2, a i c * BMTrunc L ω (t i) c : ℝ) : ℂ)) ∂PGauss) atTop
      (𝓝 ((Real.exp (-(∑ i : Fin n, ∑ j : Fin n,
        min (t i) (t j) * (∑ c : Fin 2, a i c * a j c)) / 2) : ℝ) : ℂ)) := by
    simp_rw [hlin, PGauss_charFun_finset_sum]
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
      (hvar_tend.neg.div_const 2)
  exact tendsto_nhds_unique hdom hrhs_tend

/-! ### Part 4: Coordinate laws, Blumenthal 0-1, `regularBoundary`, and `∫ H > 0` -/

/-- For every `t > 0` and coordinate `c : Fin 2`, `BM · t c` has law `gaussianReal 0 ⟨t, _⟩`. -/
private lemma BM_coord_map (c : Fin 2) {t : ℝ} (ht : 0 < t) :
    PGauss.map (fun ω => BM ω t c) = gaussianReal 0 ⟨t, ht.le⟩ := by
  have hm : Measurable (fun ω => BM ω t c) := BM_coord_measurable t c
  haveI : IsProbabilityMeasure (PGauss.map (fun ω => BM ω t c)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI : IsProbabilityMeasure (gaussianReal 0 ⟨t, ht.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨t, ht.le⟩
  apply Measure.ext_of_charFun
  funext u
  have hfun_ae : AEStronglyMeasurable (fun x : ℝ => Complex.exp (((u : ℂ) * (x : ℂ)) * Complex.I))
      (PGauss.map (fun ω => BM ω t c)) :=
    (Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)).aestronglyMeasurable
  rw [charFun_gaussianReal (μ := 0) (v := ⟨t, ht.le⟩) u, charFun_apply_real,
    integral_map hm.aemeasurable hfun_ae]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk]
  have hlaw := BM_brownianLaw.2.2 1 (fun _ => t) (fun _ => ht.le)
    (fun _ i => if i = c then u else 0)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, min_self] at hlaw
  have hsum1 : ∀ ω : BSpace, (∑ k : Fin 2, (if k = c then u else 0) * BM ω t k) = u * BM ω t c := by
    intro ω; fin_cases c <;> simp
  have hsum2 : (∑ k : Fin 2, (if k = c then u else 0) * (if k = c then u else 0)) = u ^ 2 := by
    fin_cases c <;> simp [sq]
  simp_rw [hsum1, hsum2] at hlaw
  have hlhs : (∫ x : BSpace, Complex.exp (((u : ℂ) * (BM x t c : ℂ)) * Complex.I) ∂PGauss) =
      ∫ ω : BSpace, Complex.exp (Complex.I * ((u * BM ω t c : ℝ) : ℂ)) ∂PGauss := by
    congr 1; funext ω; rw [Complex.ofReal_mul]; congr 1; ring
  rw [hlhs, hlaw, Complex.ofReal_exp]
  congr 1
  change ((-(t * u ^ 2) / 2 : ℝ) : ℂ) = -((t : ℂ) * (u : ℂ) ^ 2 / 2)
  push_cast; ring

/-- The two coordinates `BM · t 0` and `BM · t 1` are independent (factor through disjoint blocks). -/
private lemma BM_coords_indep (t : ℝ) :
    IndepFun (fun ω => BM ω t 0) (fun ω => BM ω t 1) PGauss := by
  have hm0 : Measurable (fun ω => BM ω t 0) := BM_coord_measurable t 0
  have hm1 : Measurable (fun ω => BM ω t 1) := BM_coord_measurable t 1
  rw [indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable]
  let m0 := PGauss.map (fun ω => BM ω t 0)
  let m1 := PGauss.map (fun ω => BM ω t 1)
  haveI : IsProbabilityMeasure m0 := Measure.isProbabilityMeasure_map hm0.aemeasurable
  haveI : IsProbabilityMeasure m1 := Measure.isProbabilityMeasure_map hm1.aemeasurable
  haveI : IsProbabilityMeasure (PGauss.map fun ω => (BM ω t 0, BM ω t 1)) :=
    Measure.isProbabilityMeasure_map (hm0.prodMk hm1).aemeasurable
  -- Map `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)` so we can apply `Measure.ext_of_charFun`
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p.1 else p.2)
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      measurable_toFun := by
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
        fin_cases i <;> [exact measurable_fst; exact measurable_snd]
      measurable_invFun := (PiLp.continuous_apply 2 _ 0).measurable.prodMk
        (PiLp.continuous_apply 2 _ 1).measurable }
  apply e.map_measurableEquiv_injective
  haveI : IsProbabilityMeasure ((PGauss.map fun ω => (BM ω t 0, BM ω t 1)).map e) :=
    Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  haveI : IsProbabilityMeasure ((m0.prod m1).map e) :=
    Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  apply Measure.ext_of_charFun
  funext v
  rw [charFun_apply, charFun_apply]
  have hinner : ∀ p : ℝ × ℝ, ⟪e p, v⟫ = v 0 * p.1 + v 1 * p.2 := fun p => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e, mul_comm]
  have hchar_ae : ∀ μ' : Measure (EuclideanSpace ℝ (Fin 2)),
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) => Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I)) μ' := fun _ =>
    aestronglyMeasurable_exp_ofReal_I (continuous_id.inner continuous_const).measurable
  rw [integral_map e.measurable.aemeasurable (hchar_ae _),
    integral_map e.measurable.aemeasurable (hchar_ae _)]
  simp_rw [hinner]
  have hprod_ae : AEStronglyMeasurable
      (fun p : ℝ × ℝ => Complex.exp (((v 0 * p.1 + v 1 * p.2 : ℝ) : ℂ) * Complex.I))
      (PGauss.map fun ω => (BM ω t 0, BM ω t 1)) :=
    aestronglyMeasurable_exp_ofReal_I
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  rw [integral_map (hm0.prodMk hm1).aemeasurable hprod_ae]
  -- RHS: Fubini on `m0.prod m1`
  have hrhs : (∫ p : ℝ × ℝ, Complex.exp (((v 0 * p.1 + v 1 * p.2 : ℝ) : ℂ) * Complex.I) ∂m0.prod m1) =
      (∫ x : ℝ, Complex.exp (((v 0 * x : ℝ) : ℂ) * Complex.I) ∂m0) *
      (∫ y : ℝ, Complex.exp (((v 1 * y : ℝ) : ℂ) * Complex.I) ∂m1) := by
    have hprod_fn : (fun p : ℝ × ℝ => Complex.exp (((v 0 * p.1 + v 1 * p.2 : ℝ) : ℂ) * Complex.I)) =
        fun p => Complex.exp (((v 0 * p.1 : ℝ) : ℂ) * Complex.I) *
                 Complex.exp (((v 1 * p.2 : ℝ) : ℂ) * Complex.I) := by
      funext p; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hprod_fn]
    exact MeasureTheory.integral_prod_mul (μ := m0) (ν := m1)
      (f := fun x : ℝ => Complex.exp (((v 0 * x : ℝ) : ℂ) * Complex.I))
      (g := fun y : ℝ => Complex.exp (((v 1 * y : ℝ) : ℂ) * Complex.I))
  rw [hrhs]
  have hae0 : AEStronglyMeasurable (fun x : ℝ => Complex.exp (((v 0 * x : ℝ) : ℂ) * Complex.I)) m0 :=
    aestronglyMeasurable_exp_ofReal_I (measurable_const.mul measurable_id)
  have hae1 : AEStronglyMeasurable (fun y : ℝ => Complex.exp (((v 1 * y : ℝ) : ℂ) * Complex.I)) m1 :=
    aestronglyMeasurable_exp_ofReal_I (measurable_const.mul measurable_id)
  by_cases ht0 : 0 ≤ t
  · have hcf_all : ∀ a0 a1 : ℝ,
        (∫ ω : BSpace, Complex.exp (((a0 * BM ω t 0 + a1 * BM ω t 1 : ℝ) : ℂ) * Complex.I) ∂PGauss) =
        (Real.exp (-(t * (a0 * a0 + a1 * a1)) / 2) : ℂ) := by
      intro a0 a1
      have hlaw := BM_brownianLaw.2.2 1 (fun _ => t) (fun _ => ht0)
        (fun _ i => if i = 0 then a0 else a1)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, min_self,
        Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hlaw
      convert hlaw using 1
      congr 1; funext ω; congr 1; ring
    have hm0_int : (∫ x : ℝ, Complex.exp (((v 0 * x : ℝ) : ℂ) * Complex.I) ∂m0) =
        (Real.exp (-(t * (v 0 * v 0)) / 2) : ℂ) := by
      rw [integral_map hm0.aemeasurable hae0]
      simpa using hcf_all (v 0) 0
    have hm1_int : (∫ y : ℝ, Complex.exp (((v 1 * y : ℝ) : ℂ) * Complex.I) ∂m1) =
        (Real.exp (-(t * (v 1 * v 1)) / 2) : ℂ) := by
      rw [integral_map hm1.aemeasurable hae1]
      simpa using hcf_all 0 (v 1)
    rw [hcf_all (v 0) (v 1), hm0_int, hm1_int, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1; ring
  · have h0 : ∀ ω c, BM ω t c = 0 := fun ω c => by simp [BM, ht0]
    rw [integral_map hm0.aemeasurable hae0, integral_map hm1.aemeasurable hae1]
    simp [h0]

/-- Lower bound on `PGauss {ω | z + BM ω t ∈ E}` for `z ∈ E` and `t ∈ (0, 1)`. -/
private lemma prob_hit_E_uniform {z : Point 2} (hz : z ∈ E) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ENNReal.ofReal (1 / (1152 * Real.pi * Real.exp 1)) ≤ PGauss {ω | z + BM ω t ∈ E} := by
  have h1d : ∀ (c : Fin 2), ENNReal.ofReal (1 / (24 * Real.sqrt (2 * Real.pi * Real.exp 1))) ≤
      gaussianReal 0 ⟨t, ht0.le⟩ {w : ℝ | z c + w ∈ K} := by
    intro c
    have hzc : z c ∈ K := by fin_cases c <;> [exact hz.1; exact hz.2]
    have hv_ne : (⟨t, ht0.le⟩ : ℝ≥0) ≠ 0 := by
      intro h; exact ht0.ne' (congr_arg Subtype.val h)
    rw [gaussianReal_apply_eq_integral 0 hv_ne]
    refine ENNReal.ofReal_le_ofReal ?_
    let S : Set ℝ := {w : ℝ | z c + w ∈ K} ∩ Set.Icc (-Real.sqrt t) (Real.sqrt t)
    have hS_meas : MeasurableSet S :=
      (isClosed_K.preimage (continuous_const.add continuous_id)).measurableSet.inter measurableSet_Icc
    have hS_sub : S ⊆ {w : ℝ | z c + w ∈ K} := Set.inter_subset_left
    have hpdf_lb : ∀ w ∈ S, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / 2)) ≤
        gaussianPDFReal 0 ⟨t, ht0.le⟩ w := by
      intro w hw
      unfold gaussianPDFReal
      simp only [sub_zero, NNReal.coe_mk]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hw2 : w ^ 2 ≤ t := by
        have habs : |w| ≤ Real.sqrt t := abs_le.mpr hw.2
        calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
          _ ≤ (Real.sqrt t) ^ 2 := pow_le_pow_left₀ (abs_nonneg w) habs 2
          _ = t := Real.sq_sqrt ht0.le
      rw [neg_div, neg_le_neg_iff]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mpr (by linarith)
    have hvol_S : ENNReal.ofReal (Real.sqrt t / 24) ≤ volume S := by
      have htrans : S = (fun w => w + z c) ⁻¹' (K ∩ Set.Icc (z c - Real.sqrt t) (z c + Real.sqrt t)) := by
        ext w; simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;>
          exact ⟨by rwa [add_comm] at h1, by linarith, by linarith⟩
      rw [htrans, MeasureTheory.measure_preimage_add_right]
      exact volume_K_inter_Icc_ge hzc (Real.sqrt_pos.mpr ht0)
        (by rw [Real.sqrt_lt' one_pos]; simpa using ht1)
    have hvol_fin : volume S ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_right)
    have hvol_real : Real.sqrt t / 24 ≤ (volume S).toReal := by
      have := ENNReal.toReal_mono hvol_fin hvol_S
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    calc 1 / (24 * Real.sqrt (2 * Real.pi * Real.exp 1))
        = (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / 2)) * (Real.sqrt t / 24) := by
          have hsq1 : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
            Real.sqrt_mul (by positivity) t
          have hsq2 : Real.sqrt (2 * Real.pi * Real.exp 1) =
              Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1) :=
            Real.sqrt_mul (by positivity) _
          have hexp : Real.exp (-(1 / 2)) = (Real.sqrt (Real.exp 1))⁻¹ := by
            rw [Real.exp_neg]
            congr 1
            rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, ← Real.exp_nat_mul]
            norm_num
          rw [hsq1, hsq2, hexp]
          have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
          have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hse : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
          field_simp
      _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / 2)) * (volume S).toReal :=
          mul_le_mul_of_nonneg_left hvol_real (by positivity)
      _ = ∫ _ in S, (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(1 / 2)) ∂volume := by
          simp [Measure.real, mul_comm]
      _ ≤ ∫ w in S, gaussianPDFReal 0 ⟨t, ht0.le⟩ w ∂volume :=
          setIntegral_mono_on (integrableOn_const hvol_fin)
            (integrable_gaussianPDFReal 0 ⟨t, ht0.le⟩).integrableOn hS_meas hpdf_lb
      _ ≤ ∫ w in {w : ℝ | z c + w ∈ K}, gaussianPDFReal 0 ⟨t, ht0.le⟩ w ∂volume :=
          setIntegral_mono_set (integrable_gaussianPDFReal 0 ⟨t, ht0.le⟩).integrableOn
            (Eventually.of_forall (gaussianPDFReal_nonneg _ _)) hS_sub.eventuallyLE
  -- Combine the two independent coordinates
  have hprod : PGauss {ω | z + BM ω t ∈ E} =
      PGauss {ω | z 0 + BM ω t 0 ∈ K} * PGauss {ω | z 1 + BM ω t 1 ∈ K} := by
    have hEq : {ω : BSpace | z + BM ω t ∈ E} =
        ((fun ω => BM ω t 0) ⁻¹' {w | z 0 + w ∈ K}) ∩ ((fun ω => BM ω t 1) ⁻¹' {w | z 1 + w ∈ K}) := by
      ext ω; simp [E]
    rw [hEq]
    exact (BM_coords_indep t).measure_inter_preimage_eq_mul _ _
      (isClosed_K.preimage (continuous_const.add continuous_id)).measurableSet
      (isClosed_K.preimage (continuous_const.add continuous_id)).measurableSet
  have hS0 : MeasurableSet {w : ℝ | z 0 + w ∈ K} :=
    (isClosed_K.preimage (continuous_const.add continuous_id)).measurableSet
  have hS1 : MeasurableSet {w : ℝ | z 1 + w ∈ K} :=
    (isClosed_K.preimage (continuous_const.add continuous_id)).measurableSet
  have hmap0 : PGauss {ω | z 0 + BM ω t 0 ∈ K} = gaussianReal 0 ⟨t, ht0.le⟩ {w | z 0 + w ∈ K} := by
    change PGauss ((fun ω => BM ω t 0) ⁻¹' {w | z 0 + w ∈ K}) = _
    rw [← BM_coord_map 0 ht0, Measure.map_apply (BM_coord_measurable t 0) hS0]
  have hmap1 : PGauss {ω | z 1 + BM ω t 1 ∈ K} = gaussianReal 0 ⟨t, ht0.le⟩ {w | z 1 + w ∈ K} := by
    change PGauss ((fun ω => BM ω t 1) ⁻¹' {w | z 1 + w ∈ K}) = _
    rw [← BM_coord_map 1 ht0, Measure.map_apply (BM_coord_measurable t 1) hS1]
  rw [hprod, hmap0, hmap1]
  calc ENNReal.ofReal (1 / (1152 * Real.pi * Real.exp 1))
      = ENNReal.ofReal (1 / (24 * Real.sqrt (2 * Real.pi * Real.exp 1))) *
        ENNReal.ofReal (1 / (24 * Real.sqrt (2 * Real.pi * Real.exp 1))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsq : Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt (2 * Real.pi * Real.exp 1) =
            2 * Real.pi * Real.exp 1 := Real.mul_self_sqrt (by positivity)
        have h1 : (24 * Real.sqrt (2 * Real.pi * Real.exp 1)) * (24 * Real.sqrt (2 * Real.pi * Real.exp 1)) =
            1152 * Real.pi * Real.exp 1 := by
          calc (24 * Real.sqrt (2 * Real.pi * Real.exp 1)) * (24 * Real.sqrt (2 * Real.pi * Real.exp 1))
              = 576 * (Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt (2 * Real.pi * Real.exp 1)) := by ring
            _ = 576 * (2 * Real.pi * Real.exp 1) := by rw [hsq]
            _ = 1152 * Real.pi * Real.exp 1 := by ring
        rw [one_div_mul_one_div, h1]
    _ ≤ _ := mul_le_mul' (h1d 0) (h1d 1)

/-- Lower bound on `PGauss {ω | z + BM ω t ∉ Box}` for `z ∈ frontier Box` and `t > 0`. -/
private lemma prob_exit_Box_half {z : Point 2} (hz : z ∈ frontier Box) {t : ℝ} (ht0 : 0 < t) :
    ENNReal.ofReal (1 / 2) ≤ PGauss {ω | z + BM ω t ∉ Box} := by
  have hcl : z ∈ {y : Point 2 | |y 0| ≤ 100 ∧ |y 1| ≤ 100} := by
    have : frontier Box ⊆ frontier Rset := by rw [frontier_Rset_eq]; exact Set.subset_union_left
    exact closure_Rset_eq ▸ (this hz).1
  have hnotB : ¬ (|z 0| < 100 ∧ |z 1| < 100) := by
    have h2 := hz.2; rw [isOpen_Box.interior_eq] at h2; exact h2
  have hcase : z 0 = 100 ∨ z 0 = -100 ∨ z 1 = 100 ∨ z 1 = -100 := by
    by_cases h0 : |z 0| < 100
    · have h1 : |z 1| = 100 := le_antisymm hcl.2 (by by_contra h; push_neg at h; exact hnotB ⟨h0, h⟩)
      rcases eq_or_eq_neg_of_abs_eq h1 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · have h1 : |z 0| = 100 := le_antisymm hcl.1 (le_of_not_gt h0)
      rcases eq_or_eq_neg_of_abs_eq h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hhalf_pos : ∀ (c : Fin 2), ENNReal.ofReal (1 / 2) ≤ PGauss {ω | 0 < BM ω t c} := by
    intro c
    haveI : IsProbabilityMeasure (gaussianReal 0 ⟨t, ht0.le⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨t, ht0.le⟩
    have hmap := BM_coord_map c ht0
    have hmc : Measurable (fun ω => BM ω t c) := (measurable_pi_apply c).comp (BM_measurable t)
    have heq : PGauss {ω | 0 < BM ω t c} = gaussianReal 0 ⟨t, ht0.le⟩ (Set.Ioi 0) := by
      change PGauss ((fun ω => BM ω t c) ⁻¹' Set.Ioi 0) = _
      rw [← hmap, Measure.map_apply hmc measurableSet_Ioi]
    rw [heq]
    have hsym : gaussianReal 0 ⟨t, ht0.le⟩ (Set.Iio 0) = gaussianReal 0 ⟨t, ht0.le⟩ (Set.Ioi 0) := by
      have hneg : (gaussianReal 0 ⟨t, ht0.le⟩).map Neg.neg = gaussianReal 0 ⟨t, ht0.le⟩ := by
        simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := ⟨t, ht0.le⟩)
      conv_rhs => rw [← hneg]
      rw [Measure.map_apply measurable_neg measurableSet_Ioi]
      congr 1; ext x; simp
    have hzero : gaussianReal 0 ⟨t, ht0.le⟩ {0} = 0 := by
      have hv_ne : (⟨t, ht0.le⟩ : ℝ≥0) ≠ 0 := fun h => ht0.ne' (congr_arg Subtype.val h)
      rw [gaussianReal_apply_eq_integral 0 hv_ne]; simp
    have htot : gaussianReal 0 ⟨t, ht0.le⟩ (Set.Iio 0) + gaussianReal 0 ⟨t, ht0.le⟩ (Set.Ioi 0) = 1 := by
      have huniv : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 ∪ {0} := by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff, true_iff]
        rcases lt_trichotomy x 0 with h | rfl | h <;> [exact Or.inl (Or.inl h); exact Or.inr rfl; exact Or.inl (Or.inr h)]
      have h1 : (1 : ENNReal) = gaussianReal 0 ⟨t, ht0.le⟩ Set.univ := (measure_univ).symm
      rw [huniv, measure_union (by rw [Set.disjoint_singleton_right]; simp) (measurableSet_singleton 0),
        hzero, add_zero, measure_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2])
          measurableSet_Ioi] at h1
      exact h1.symm
    rw [hsym] at htot
    have hfin : gaussianReal 0 ⟨t, ht0.le⟩ (Set.Ioi 0) ≠ ⊤ := measure_ne_top _ _
    have hreal := congr_arg ENNReal.toReal htot
    rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at hreal
    have hhalf_eq : gaussianReal 0 ⟨t, ht0.le⟩ (Set.Ioi 0) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_toReal hfin]; congr 1; linarith
    rw [hhalf_eq]
  have hhalf_neg : ∀ (c : Fin 2), ENNReal.ofReal (1 / 2) ≤ PGauss {ω | BM ω t c < 0} := by
    intro c
    have hmap := BM_coord_map c ht0
    have hmc : Measurable (fun ω => BM ω t c) := (measurable_pi_apply c).comp (BM_measurable t)
    have hneg : (gaussianReal 0 ⟨t, ht0.le⟩).map Neg.neg = gaussianReal 0 ⟨t, ht0.le⟩ := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := ⟨t, ht0.le⟩)
    have heq : PGauss {ω | BM ω t c < 0} = PGauss {ω | 0 < BM ω t c} := by
      have h1 : PGauss {ω | BM ω t c < 0} = gaussianReal 0 ⟨t, ht0.le⟩ (Set.Iio 0) := by
        change PGauss ((fun ω => BM ω t c) ⁻¹' Set.Iio 0) = _
        rw [← hmap, Measure.map_apply hmc measurableSet_Iio]
      have h2 : PGauss {ω | 0 < BM ω t c} = gaussianReal 0 ⟨t, ht0.le⟩ (Set.Ioi 0) := by
        change PGauss ((fun ω => BM ω t c) ⁻¹' Set.Ioi 0) = _
        rw [← hmap, Measure.map_apply hmc measurableSet_Ioi]
      rw [h1, h2]
      conv_rhs => rw [← hneg]
      rw [Measure.map_apply measurable_neg measurableSet_Ioi]
      congr 1; ext x; simp
    rw [heq]; exact hhalf_pos c
  rcases hcase with h | h | h | h
  · exact (hhalf_pos 0).trans (measure_mono fun ω hω hB => by
      have h0 : 0 < BM ω t 0 := hω
      have := hB.1; rw [Pi.add_apply, h] at this; linarith [(abs_lt.mp this).2])
  · exact (hhalf_neg 0).trans (measure_mono fun ω hω hB => by
      have h0 : BM ω t 0 < 0 := hω
      have := hB.1; rw [Pi.add_apply, h] at this; linarith [(abs_lt.mp this).1])
  · exact (hhalf_pos 1).trans (measure_mono fun ω hω hB => by
      have h0 : 0 < BM ω t 1 := hω
      have := hB.2; rw [Pi.add_apply, h] at this; linarith [(abs_lt.mp this).2])
  · exact (hhalf_neg 1).trans (measure_mono fun ω hω hB => by
      have h0 : BM ω t 1 < 0 := hω
      have := hB.2; rw [Pi.add_apply, h] at this; linarith [(abs_lt.mp this).1])

private noncomputable def mF_BM (s : ℝ) : MeasurableSpace BSpace :=
  ⨆ (u : Set.Icc (0 : ℝ) s), MeasurableSpace.comap (fun ω => BM ω u.1) inferInstance

private noncomputable def mAll_BM : MeasurableSpace BSpace :=
  ⨆ (u : Set.Ici (0 : ℝ)), MeasurableSpace.comap (fun ω => BM ω u.1) inferInstance

private lemma mF_BM_le (s : ℝ) : mF_BM s ≤ MeasurableSpace.pi :=
  iSup_le fun u => (BM_measurable u.1).comap_le

private lemma mAll_BM_le : mAll_BM ≤ MeasurableSpace.pi :=
  iSup_le fun u => (BM_measurable u.1).comap_le

/-- **Blumenthal 0-1 law** for our 2D Brownian motion `BM`: any germ event measurable in
`mF_BM s` for every `s > 0` has probability `0` or `1`. -/
private lemma BM_blumenthal_zero_one {G : Set BSpace}
    (hG : ∀ s : ℝ, 0 < s → MeasurableSet[mF_BM s] G) :
    PGauss G = 0 ∨ PGauss G = 1 := by
  have hG_mAll : MeasurableSet[mAll_BM] G := by
    have hle : mF_BM 1 ≤ mAll_BM :=
      iSup_le fun u => le_iSup_of_le ⟨u.1, u.2.1⟩ le_rfl
    exact hle G (hG 1 one_pos)
  have hG_meas : MeasurableSet G := mAll_BM_le G hG_mAll
  -- Step 1: For any `0 < s < t_1, ..., t_n` and `0 ≤ u_1, ..., u_m ≤ s`, the vectors
  -- `(BM · (u_j))` and `(BM · (t_i) - BM · s)` are independent!
  have hind_finite : ∀ (s : ℝ) (_hs : 0 < s) (m n : ℕ)
      (u : Fin m → ℝ) (_hu : ∀ j, 0 ≤ u j ∧ u j ≤ s)
      (t : Fin n → ℝ) (_ht : ∀ i, s ≤ t i),
      IndepFun (fun ω (j : Fin m) => BM ω (u j)) (fun ω (i : Fin n) => BM ω (t i) - BM ω s) PGauss := by
    intro s hs m n u hu t ht
    have hmU : Measurable (fun ω (j : Fin m) => BM ω (u j)) :=
      measurable_pi_lambda _ fun j => BM_measurable (u j)
    have hmT : Measurable (fun ω (i : Fin n) => BM ω (t i) - BM ω s) :=
      measurable_pi_lambda _ fun i => (BM_measurable (t i)).sub (BM_measurable s)
    rw [indepFun_iff_map_prod_eq_prod_map_map hmU.aemeasurable hmT.aemeasurable]
    let e : ((Fin m → Point 2) × (Fin n → Point 2)) ≃ᵐ EuclideanSpace ℝ ((Fin m × Fin 2) ⊕ (Fin n × Fin 2)) :=
      { toFun := fun p => WithLp.toLp 2 (Sum.elim (fun q => p.1 q.1 q.2) (fun q => p.2 q.1 q.2))
        invFun := fun v => (fun j c => v (Sum.inl (j, c)), fun i c => v (Sum.inr (i, c)))
        left_inv := fun ⟨p1, p2⟩ => by ext <;> rfl
        right_inv := fun v => by ext x; rcases x with ⟨j, c⟩ | ⟨i, c⟩ <;> rfl
        measurable_toFun := by
          refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun x => ?_)
          rcases x with ⟨j, c⟩ | ⟨i, c⟩
          · exact (measurable_pi_apply c).comp ((measurable_pi_apply j).comp measurable_fst)
          · exact (measurable_pi_apply c).comp ((measurable_pi_apply i).comp measurable_snd)
        measurable_invFun :=
          (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun c =>
            (PiLp.continuous_apply 2 _ (Sum.inl (j, c))).measurable).prodMk
          (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun c =>
            (PiLp.continuous_apply 2 _ (Sum.inr (i, c))).measurable) }
    apply e.map_measurableEquiv_injective
    haveI : IsProbabilityMeasure (PGauss.map fun ω => (fun j => BM ω (u j), fun i => BM ω (t i) - BM ω s)) :=
      Measure.isProbabilityMeasure_map (hmU.prodMk hmT).aemeasurable
    haveI : IsProbabilityMeasure (PGauss.map fun ω j => BM ω (u j)) :=
      Measure.isProbabilityMeasure_map hmU.aemeasurable
    haveI : IsProbabilityMeasure (PGauss.map fun ω i => BM ω (t i) - BM ω s) :=
      Measure.isProbabilityMeasure_map hmT.aemeasurable
    haveI : IsProbabilityMeasure ((PGauss.map fun ω => (fun j => BM ω (u j), fun i => BM ω (t i) - BM ω s)).map e) :=
      Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    haveI : IsProbabilityMeasure (((PGauss.map fun ω j => BM ω (u j)).prod
        (PGauss.map fun ω i => BM ω (t i) - BM ω s)).map e) :=
      Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    apply Measure.ext_of_charFun
    funext v
    have hchar_ae : ∀ μ' : Measure (EuclideanSpace ℝ ((Fin m × Fin 2) ⊕ (Fin n × Fin 2))),
        AEStronglyMeasurable (fun x => Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I)) μ' := fun _ =>
      aestronglyMeasurable_exp_ofReal_I (continuous_id.inner continuous_const).measurable
    have hinner : ∀ p : (Fin m → Point 2) × (Fin n → Point 2),
        ⟪e p, v⟫ = (∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * p.1 j c) +
                   (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * p.2 i c) := fun p => by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fintype.sum_sum_type, Fintype.sum_prod_type, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr]
    have hm_sumU : Measurable (fun p : Fin m → Point 2 => ∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * p j c) :=
      Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun c _ =>
        measurable_const.mul ((measurable_pi_apply c).comp (measurable_pi_apply j))
    have hm_sumT : Measurable (fun p : Fin n → Point 2 => ∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * p i c) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
        measurable_const.mul ((measurable_pi_apply c).comp (measurable_pi_apply i))
    have hprod_ae : AEStronglyMeasurable
        (fun p : (Fin m → Point 2) × (Fin n → Point 2) =>
          Complex.exp (((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * p.1 j c) +
            (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * p.2 i c) : ℝ) * Complex.I))
        (PGauss.map fun ω => (fun j => BM ω (u j), fun i => BM ω (t i) - BM ω s)) :=
      aestronglyMeasurable_exp_ofReal_I ((hm_sumU.comp measurable_fst).add (hm_sumT.comp measurable_snd))
    rw [charFun_apply, charFun_apply,
      integral_map e.measurable.aemeasurable (hchar_ae _),
      integral_map e.measurable.aemeasurable (hchar_ae _)]
    simp_rw [hinner]
    rw [integral_map (hmU.prodMk hmT).aemeasurable hprod_ae]
    -- Factor RHS by `integral_prod_mul`
    have hrhs_split : (∫ p, Complex.exp ((((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * p.1 j c) +
        (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * p.2 i c) : ℝ) : ℂ) * Complex.I)
          ∂(PGauss.map fun ω j => BM ω (u j)).prod (PGauss.map fun ω i => BM ω (t i) - BM ω s)) =
        (∫ ω, Complex.exp (((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * BM ω (u j) c : ℝ) : ℂ) * Complex.I) ∂PGauss) *
        (∫ ω, Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * (BM ω (t i) c - BM ω s c) : ℝ) : ℂ) * Complex.I) ∂PGauss) := by
      have hf : (fun p : (Fin m → Point 2) × (Fin n → Point 2) =>
          Complex.exp ((((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * p.1 j c) +
            (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * p.2 i c) : ℝ) : ℂ) * Complex.I)) =
          fun p => Complex.exp (((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * p.1 j c : ℝ) : ℂ) * Complex.I) *
                   Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * p.2 i c : ℝ) : ℂ) * Complex.I) := by
        funext p; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [hf, MeasureTheory.integral_prod_mul
        (f := fun p : Fin m → Point 2 => Complex.exp (((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * p j c : ℝ) : ℂ) * Complex.I))
        (g := fun p : Fin n → Point 2 => Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * p i c : ℝ) : ℂ) * Complex.I)),
        integral_map hmU.aemeasurable (aestronglyMeasurable_exp_ofReal_I hm_sumU),
        integral_map hmT.aemeasurable (aestronglyMeasurable_exp_ofReal_I hm_sumT)]
      rfl
    rw [hrhs_split]
    -- Compute all 3 integrals directly from `BM_brownianLaw` using times `u 0..u (m-1), t 0..t (n-1), s`!
    let K := m + n + 1
    let times : Fin K → ℝ := fun r =>
      if h1 : r.1 < m then u ⟨r.1, h1⟩
      else if h2 : r.1 < m + n then t ⟨r.1 - m, by omega⟩
      else s
    have htimes_nn : ∀ r : Fin K, 0 ≤ times r := fun r => by
      dsimp [times]; split_ifs with h1 h2
      · exact (hu _).1
      · exact le_trans hs.le (ht _)
      · exact hs.le
    let aU : Fin K → Point 2 := fun r c => if h1 : r.1 < m then v (Sum.inl (⟨r.1, h1⟩, c)) else 0
    let aT : Fin K → Point 2 := fun r c =>
      if _ : r.1 < m then 0
      else if h2 : r.1 < m + n then v (Sum.inr (⟨r.1 - m, by omega⟩, c))
      else -(∑ i : Fin n, v (Sum.inr (i, c)))
    have hlaw_eval : ∀ (a : Fin K → Point 2),
        (∫ ω, Complex.exp (((∑ r : Fin K, ∑ c : Fin 2, a r c * BM ω (times r) c : ℝ) : ℂ) * Complex.I) ∂PGauss) =
        (Real.exp (-(∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, a r₁ c * a r₂ c)) / 2) : ℂ) := by
      intro a
      convert BM_brownianLaw.2.2 K times htimes_nn a using 1
      congr 1; funext ω; congr 1; ring
    have hsumU : ∀ ω : BSpace, (∑ r : Fin K, ∑ c : Fin 2, aU r c * BM ω (times r) c) =
        ∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * BM ω (u j) c := by
      intro ω
      let fU : ℕ → ℝ := fun r' => if hr : r' < K then ∑ c : Fin 2, aU ⟨r', hr⟩ c * BM ω (times ⟨r', hr⟩) c else 0
      have hterm : ∀ r : Fin K, (∑ c : Fin 2, aU r c * BM ω (times r) c) = fU r.1 := fun r => by
        dsimp only [fU]; rw [dif_pos r.isLt]
      rw [Finset.sum_congr rfl fun r _ => hterm r, Fin.sum_univ_eq_sum_range fU K]
      dsimp only [fU]
      have hsub : Finset.range m ⊆ Finset.range K := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjK : j.1 < K := by omega
        simp [hjK, j.2, aU, times]
      · intro r hr hnot
        have hrK : r < K := Finset.mem_range.mp hr
        have hrm : ¬ (r < m) := by rwa [Finset.mem_range] at hnot
        simp [hrK, hrm, aU]
    have hsumT : ∀ ω : BSpace, (∑ r : Fin K, ∑ c : Fin 2, aT r c * BM ω (times r) c) =
        ∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * (BM ω (t i) c - BM ω s c) := by
      intro ω
      have hsplit : ∑ r : Fin K, ∑ c : Fin 2, aT r c * BM ω (times r) c =
          (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * BM ω (t i) c) -
          (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * BM ω s c) := by
        let fT : ℕ → ℝ := fun r' => if hr : r' < K then ∑ c : Fin 2, aT ⟨r', hr⟩ c * BM ω (times ⟨r', hr⟩) c else 0
        have hterm : ∀ r : Fin K, (∑ c : Fin 2, aT r c * BM ω (times r) c) = fT r.1 := fun r => by
          dsimp only [fT]; rw [dif_pos r.isLt]
        rw [Finset.sum_congr rfl fun r _ => hterm r, Fin.sum_univ_eq_sum_range fT K]
        dsimp only [fT]
        dsimp only [K]
        rw [Finset.sum_range_succ, Finset.sum_range_add]
        have h0 : ∑ r ∈ Finset.range m, (if hr : r < m + n + 1 then ∑ c : Fin 2, aT ⟨r, hr⟩ c * BM ω (times ⟨r, hr⟩) c else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hrm : r < m := Finset.mem_range.mp hr
            simp [show r < m + n + 1 by omega, hrm, aT]
        have h1 : ∑ r ∈ Finset.range n, (if hr : m + r < m + n + 1 then ∑ c : Fin 2, aT ⟨m + r, hr⟩ c * BM ω (times ⟨m + r, hr⟩) c else 0) =
            ∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * BM ω (t i) c := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1' : m + i.1 < m + n + 1 := by omega
          have h2' : ¬ (m + i.1 < m) := by omega
          have h3' : m + i.1 < m + n := by omega
          simp [h1', h2', h3', aT, times]
        have h2 : (if hr : m + n < m + n + 1 then ∑ c : Fin 2, aT ⟨m + n, hr⟩ c * BM ω (times ⟨m + n, hr⟩) c else 0) =
            -(∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * BM ω s c) := by
          simp only [show m + n < m + n + 1 by omega, ↓reduceDIte, aT, times,
            show ¬ (m + n < m) by omega, show ¬ (m + n < m + n) by omega, neg_mul,
            Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [h0, zero_add, h1, h2, sub_eq_add_neg]
      rw [hsplit, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => by ring
    have hsumUT : ∀ ω : BSpace, (∑ r : Fin K, ∑ c : Fin 2, (aU r c + aT r c) * BM ω (times r) c) =
        (∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * BM ω (u j) c) +
        (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * (BM ω (t i) c - BM ω s c)) := by
      intro ω
      rw [← hsumU ω, ← hsumT ω, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => by ring
    have hL : (∫ ω : BSpace, Complex.exp ((((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * BM ω (u j) c) +
          (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * (BM ω (t i) c - BM ω s c)) : ℝ) : ℂ) * Complex.I) ∂PGauss) =
        (Real.exp (-(∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) *
          (∑ c : Fin 2, (aU r₁ c + aT r₁ c) * (aU r₂ c + aT r₂ c))) / 2) : ℂ) := by
      simpa only [hsumUT] using hlaw_eval (fun r c => aU r c + aT r c)
    have hR1 : (∫ ω : BSpace, Complex.exp (((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * BM ω (u j) c : ℝ) : ℂ) * Complex.I) ∂PGauss) =
        (Real.exp (-(∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) *
          (∑ c : Fin 2, aU r₁ c * aU r₂ c)) / 2) : ℂ) := by
      simpa only [hsumU] using hlaw_eval aU
    have hR2 : (∫ ω : BSpace, Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * (BM ω (t i) c - BM ω s c) : ℝ) : ℂ) * Complex.I) ∂PGauss) =
        (Real.exp (-(∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) *
          (∑ c : Fin 2, aT r₁ c * aT r₂ c)) / 2) : ℂ) := by
      simpa only [hsumT] using hlaw_eval aT
    -- Cross covariance vanishes: `∀ r₁ < m, ∑ r₂, min (times r₁) (times r₂) * aT r₂ c = 0`!
    have hcross : ∀ (r₁ : Fin K) (c : Fin 2),
        aU r₁ c * (∑ r₂ : Fin K, min (times r₁) (times r₂) * aT r₂ c) = 0 := by
      intro r₁ c
      by_cases hr1 : r₁.1 < m
      · have hzero : ∑ r₂ : Fin K, min (times r₁) (times r₂) * aT r₂ c = 0 := by
          have ht1 : times r₁ ≤ s := by simp [times, hr1, (hu _).2]
          let fC : ℕ → ℝ := fun r => if hr : r < K then min (times r₁) (times ⟨r, hr⟩) * aT ⟨r, hr⟩ c else 0
          have hterm : ∀ r₂ : Fin K, min (times r₁) (times r₂) * aT r₂ c = fC r₂.1 := fun r₂ => by
            dsimp only [fC]; rw [dif_pos r₂.isLt]
          rw [Finset.sum_congr rfl fun r₂ _ => hterm r₂, Fin.sum_univ_eq_sum_range fC K]
          dsimp only [fC]
          dsimp only [K]
          rw [Finset.sum_range_succ, Finset.sum_range_add]
          have h0 : ∑ r ∈ Finset.range m, (if hr : r < m + n + 1 then min (times r₁) (times ⟨r, hr⟩) * aT ⟨r, hr⟩ c else 0) = 0 :=
            Finset.sum_eq_zero fun r hr => by
              have hrm : r < m := Finset.mem_range.mp hr
              simp [show r < m + n + 1 by omega, hrm, aT]
          have h1 : ∑ r ∈ Finset.range n, (if hr : m + r < m + n + 1 then min (times r₁) (times ⟨m + r, hr⟩) * aT ⟨m + r, hr⟩ c else 0) =
              times r₁ * ∑ i : Fin n, v (Sum.inr (i, c)) := by
            rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1' : m + i.1 < m + n + 1 := by omega
            have h2' : ¬ (m + i.1 < m) := by omega
            have h3' : m + i.1 < m + n := by omega
            simp only [h1', ↓reduceDIte, aT, h2', h3', times, Nat.add_sub_cancel_left]
            rw [min_eq_left (le_trans ht1 (ht i))]
          have h2 : (if hr : m + n < m + n + 1 then min (times r₁) (times ⟨m + n, hr⟩) * aT ⟨m + n, hr⟩ c else 0) =
              -(times r₁ * ∑ i : Fin n, v (Sum.inr (i, c))) := by
            simp only [show m + n < m + n + 1 by omega, ↓reduceDIte, aT, times,
              show ¬ (m + n < m) by omega, show ¬ (m + n < m + n) by omega, min_eq_left ht1, mul_neg]
          rw [h0, zero_add, h1, h2, add_neg_cancel]
        rw [hzero, mul_zero]
      · simp [aU, hr1]
    have hcov_add :
        (∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, (aU r₁ c + aT r₁ c) * (aU r₂ c + aT r₂ c))) =
        (∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, aU r₁ c * aU r₂ c)) +
        (∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, aT r₁ c * aT r₂ c)) := by
      have hcr1 : ∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, aU r₁ c * aT r₂ c) = 0 := by
        have : ∀ c : Fin 2, ∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (aU r₁ c * aT r₂ c) = 0 := fun c => by
          refine Finset.sum_eq_zero fun r₁ _ => ?_
          have heq : ∑ r₂ : Fin K, min (times r₁) (times r₂) * (aU r₁ c * aT r₂ c) =
              aU r₁ c * ∑ r₂ : Fin K, min (times r₁) (times r₂) * aT r₂ c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => by ring
          rw [heq, hcross r₁ c]
        calc ∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, aU r₁ c * aT r₂ c)
            = ∑ c : Fin 2, ∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (aU r₁ c * aT r₂ c) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext r₂; rw [Finset.sum_comm]
              rw [Finset.sum_comm]; conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
          _ = 0 := Finset.sum_eq_zero fun c _ => this c
      have hcr2 : ∑ r₁ : Fin K, ∑ r₂ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, aT r₁ c * aU r₂ c) = 0 := by
        rw [Finset.sum_comm]
        have heq : (∑ r₂ : Fin K, ∑ r₁ : Fin K, min (times r₁) (times r₂) * (∑ c : Fin 2, aT r₁ c * aU r₂ c)) =
            ∑ r₂ : Fin K, ∑ r₁ : Fin K, min (times r₂) (times r₁) * (∑ c : Fin 2, aU r₂ c * aT r₁ c) :=
          Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ => by
            rw [min_comm]; congr 1; refine Finset.sum_congr rfl fun c _ => mul_comm _ _
        rw [heq]; exact hcr1
      have hexp : ∀ r₁ r₂ : Fin K,
          min (times r₁) (times r₂) * (∑ c : Fin 2, (aU r₁ c + aT r₁ c) * (aU r₂ c + aT r₂ c)) =
          min (times r₁) (times r₂) * (∑ c : Fin 2, aU r₁ c * aU r₂ c) +
          min (times r₁) (times r₂) * (∑ c : Fin 2, aU r₁ c * aT r₂ c) +
          min (times r₁) (times r₂) * (∑ c : Fin 2, aT r₁ c * aU r₂ c) +
          min (times r₁) (times r₂) * (∑ c : Fin 2, aT r₁ c * aT r₂ c) := fun r₁ r₂ => by
        have : ∀ c : Fin 2, (aU r₁ c + aT r₁ c) * (aU r₂ c + aT r₂ c) =
            aU r₁ c * aU r₂ c + aU r₁ c * aT r₂ c + aT r₁ c * aU r₂ c + aT r₁ c * aT r₂ c := fun c => by ring
        simp_rw [this, Finset.sum_add_distrib]; ring
      simp_rw [hexp, Finset.sum_add_distrib, hcr1, hcr2]; ring
    dsimp only
    change (∫ ω : BSpace, Complex.exp ((((∑ j : Fin m, ∑ c : Fin 2, v (Sum.inl (j, c)) * BM ω (u j) c) +
          (∑ i : Fin n, ∑ c : Fin 2, v (Sum.inr (i, c)) * (BM ω (t i) c - BM ω s c)) : ℝ) : ℂ) * Complex.I) ∂PGauss) = _
    rw [hL, hR1, hR2, hcov_add, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1; ring
  -- Step 2: By π-λ, `mF s` is independent of `(BM · (t_i) - BM · s)_{i < n}` for `0 < s ≤ t_i`!
  have hind_G_shift : ∀ (s : ℝ) (hs : 0 < s) (n : ℕ) (t : Fin n → ℝ) (ht : ∀ i, s ≤ t i)
      (a : Fin n → Point 2),
      (∫ ω in G, Complex.exp (Complex.I * ((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t i) c - BM ω s c) : ℝ) : ℂ)) ∂PGauss) =
      (PGauss.real G : ℂ) *
      (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t i) c - BM ω s c) : ℝ) : ℂ)) ∂PGauss) := by
    intro s hs n t ht a
    let Z : BSpace → ℂ := fun ω =>
      Complex.exp (Complex.I * ((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t i) c - BM ω s c) : ℝ) : ℂ))
    -- Show `Indep (mF_BM s) (MeasurableSpace.comap (fun ω i => BM ω (t i) - BM ω s) inferInstance) PGauss`
    have hind_mF : Indep (mF_BM s)
        (MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance) PGauss := by
      let C : Set (Set BSpace) :=
        {S | ∃ (m : ℕ) (u : Fin m → ℝ) (_ : ∀ j, 0 ≤ u j ∧ u j ≤ s) (B : Set (Fin m → Point 2)),
          MeasurableSet B ∧ S = (fun ω (j : Fin m) => BM ω (u j)) ⁻¹' B}
      have hC_pi : IsPiSystem C := by
        rintro _ ⟨m₁, u₁, hu₁, B₁, hB₁, rfl⟩ _ ⟨m₂, u₂, hu₂, B₂, hB₂, rfl⟩ _
        refine ⟨m₁ + m₂, Fin.append u₁ u₂, fun k => ?_,
          {f | (fun j => f (Fin.castAdd m₂ j)) ∈ B₁ ∧ (fun j => f (Fin.natAdd m₁ j)) ∈ B₂}, ?_, ?_⟩
        · refine Fin.addCases (fun j => by simpa [Fin.append_left] using hu₁ j)
            (fun j => by simpa [Fin.append_right] using hu₂ j) k
        · exact (hB₁.preimage (measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.castAdd m₂ j))).inter
            (hB₂.preimage (measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.natAdd m₁ j)))
        · ext ω; simp [Fin.append_left, Fin.append_right]
      have hgen : mF_BM s = MeasurableSpace.generateFrom C := by
        apply le_antisymm
        · refine iSup_le fun u => ?_
          rintro _ ⟨B, hB, rfl⟩
          refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ => u.1, fun _ => u.2,
            (fun f : Fin 1 → Point 2 => f 0) ⁻¹' B, hB.preimage (measurable_pi_apply 0), rfl⟩
        · refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨m, u, hu, B, hB, rfl⟩
          have hm : @Measurable BSpace (Fin m → Point 2) (mF_BM s) inferInstance
              (fun ω j => BM ω (u j)) :=
            @measurable_pi_lambda BSpace (Fin m) (fun _ => Point 2) (mF_BM s) _ _ fun j =>
              (@measurable_iff_comap_le BSpace (Point 2) (mF_BM s) _ _).mpr (le_iSup_of_le ⟨u j, hu j⟩ le_rfl)
          exact hm hB
      have hm2_le : MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance ≤ MeasurableSpace.pi :=
        (measurable_pi_lambda _ fun i => (BM_measurable (t i)).sub (BM_measurable s)).comap_le
      have hp2 : IsPiSystem {S : Set BSpace | MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance] S} :=
        fun _ hs _ ht _ =>
          @MeasurableSet.inter BSpace (MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance) _ _ hs ht
      have hgen2 : MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance =
          MeasurableSpace.generateFrom {S : Set BSpace | MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance] S} :=
        (@MeasurableSpace.generateFrom_measurableSet BSpace
          (MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance)).symm
      refine IndepSets.indep (mF_BM_le s) hm2_le hC_pi hp2 hgen hgen2 ?_
      intro S₁ S₂ hS₁ hS₂
      rcases hS₁ with ⟨m, u, hu, B₁, hB₁, rfl⟩
      change MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance] S₂ at hS₂
      rcases hS₂ with ⟨B₂, hB₂, rfl⟩
      exact Filter.Eventually.of_forall fun _ =>
        (hind_finite s hs m n u hu t ht).measure_inter_preimage_eq_mul B₁ B₂ hB₁ hB₂
    -- `IndepFun (G.indicator 1) Z` gives `∫_G Z = P(G) * ∫ Z`
    have hind_GZ : IndepFun (G.indicator (fun _ => (1 : ℂ))) Z PGauss := by
      have h1 : MeasurableSpace.comap (G.indicator (fun _ => (1 : ℂ))) inferInstance ≤ mF_BM s := by
        rw [← measurable_iff_comap_le]
        exact measurable_const.indicator (hG s hs)
      have h2 : MeasurableSpace.comap Z inferInstance ≤
          MeasurableSpace.comap (fun ω (i : Fin n) => BM ω (t i) - BM ω s) inferInstance := by
        rw [← measurable_iff_comap_le]
        let g : (Fin n → Point 2) → ℂ := fun p =>
          Complex.exp (Complex.I * ((∑ i : Fin n, ∑ c : Fin 2, a i c * p i c : ℝ) : ℂ))
        have hg : Measurable g :=
          Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
                measurable_const.mul ((measurable_pi_apply c).comp (measurable_pi_apply i)))))
        exact hg.comp (measurable_iff_comap_le.mpr le_rfl)
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_mF h2) h1
    have h1_int : Integrable (G.indicator (fun _ => (1 : ℂ))) PGauss :=
      (integrable_const (1 : ℂ)).indicator hG_meas
    have hZ_int : Integrable Z PGauss :=
      Integrable.of_bound
        (aestronglyMeasurable_exp_I_ofReal
          (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
            measurable_const.mul (((measurable_pi_apply c).comp (BM_measurable (t i))).sub
              ((measurable_pi_apply c).comp (BM_measurable s))))) 1
        (Eventually.of_forall fun ω => by dsimp [Z]; rw [Complex.norm_exp_I_mul_ofReal])
    have hmul := hind_GZ.integral_fun_mul_eq_mul_integral h1_int.aestronglyMeasurable hZ_int.aestronglyMeasurable
    have hL_eq : (∫ ω, G.indicator (fun _ => (1 : ℂ)) ω * Z ω ∂PGauss) = ∫ ω in G, Z ω ∂PGauss := by
      rw [← integral_indicator hG_meas]
      congr 1; funext ω; by_cases h : ω ∈ G <;> simp [h]
    have hR_eq : (∫ ω, G.indicator (fun _ => (1 : ℂ)) ω ∂PGauss) = (PGauss.real G : ℂ) := by
      rw [integral_indicator hG_meas, setIntegral_const, Complex.real_smul, mul_one]
    rw [hL_eq, hR_eq] at hmul
    exact hmul
  -- Step 3: Send `s → 0+` along `s_k = tmin / (k + 2)` to get `G` independent of `(BM · (t_i))`!
  have hind_G_all : ∀ (n : ℕ) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (B : Set (Fin n → Point 2)),
      MeasurableSet B → PGauss (G ∩ (fun ω i => BM ω (t i)) ⁻¹' B) = PGauss G * PGauss ((fun ω i => BM ω (t i)) ⁻¹' B) := by
    intro n t ht B hB
    -- Separate `t i = 0` (constant `0`!) from `t i > 0` by checking `PGauss.restrict G` vs `(PGauss G) • PGauss`
    let e : (Fin n → Point 2) ≃ᵐ EuclideanSpace ℝ (Fin n × Fin 2) :=
      { toFun := fun p => WithLp.toLp 2 (fun q => p q.1 q.2)
        invFun := fun v i c => v (i, c)
        left_inv := fun p => rfl
        right_inv := fun v => by ext ⟨i, c⟩; rfl
        measurable_toFun := (WithLp.measurable_toLp 2 _).comp
          (measurable_pi_lambda _ fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
        measurable_invFun := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun c =>
          (PiLp.continuous_apply 2 _ (i, c)).measurable }
    let X : BSpace → (Fin n → Point 2) := fun ω i => BM ω (t i)
    have hX : Measurable X := measurable_pi_lambda _ fun i => BM_measurable (t i)
    have hmap_eq : (PGauss.restrict G).map X = (PGauss G) • (PGauss.map X) := by
      apply e.map_measurableEquiv_injective
      haveI : IsFiniteMeasure ((PGauss.restrict G).map X |>.map e) := inferInstance
      haveI : IsFiniteMeasure (((PGauss G) • (PGauss.map X)).map e) := by
        rw [Measure.map_smul]
        exact ⟨by simp [Measure.smul_apply, ENNReal.mul_lt_top (measure_lt_top PGauss G) (measure_lt_top _ _)]⟩
      apply Measure.ext_of_charFun
      funext v
      have hchar_ae : ∀ μ' : Measure (EuclideanSpace ℝ (Fin n × Fin 2)),
          AEStronglyMeasurable (fun x => Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I)) μ' := fun _ =>
        aestronglyMeasurable_exp_ofReal_I (continuous_id.inner continuous_const).measurable
      have hinner : ∀ p : Fin n → Point 2, ⟪e p, v⟫ = ∑ i : Fin n, ∑ c : Fin 2, v (i, c) * p i c := fun p => by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fintype.sum_prod_type, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, PiLp.toLp_apply]
      have hm_sum : Measurable (fun p : Fin n → Point 2 => ∑ i : Fin n, ∑ c : Fin 2, v (i, c) * p i c) :=
        Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
          measurable_const.mul ((measurable_pi_apply c).comp (measurable_pi_apply i))
      rw [charFun_apply, charFun_apply, Measure.map_smul, integral_smul_measure,
        integral_map e.measurable.aemeasurable (hchar_ae _),
        integral_map e.measurable.aemeasurable (hchar_ae _)]
      simp_rw [hinner]
      rw [integral_map hX.aemeasurable (aestronglyMeasurable_exp_ofReal_I hm_sum),
        integral_map hX.aemeasurable (aestronglyMeasurable_exp_ofReal_I hm_sum)]
      -- Split into `t i > 0` (nonzero) and `t i = 0` (`BM ω 0 = 0`, drops out!)
      let posIdx : Finset (Fin n) := Finset.univ.filter fun i => 0 < t i
      let a : Fin n → Point 2 := fun i c => if 0 < t i then v (i, c) else 0
      have ha_eq : ∀ ω : BSpace, (∑ i : Fin n, ∑ c : Fin 2, v (i, c) * BM ω (t i) c) =
          ∑ i : Fin n, ∑ c : Fin 2, a i c * BM ω (t i) c := fun ω => by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
        by_cases hti : 0 < t i
        · dsimp only [a]; rw [if_pos hti]
        · have ht0 : t i = 0 := le_antisymm (le_of_not_gt hti) (ht i)
          dsimp only [a]; rw [if_neg hti, ht0, BM_zero, Pi.zero_apply, mul_zero, zero_mul]
      dsimp only [X]
      simp_rw [ha_eq]
      -- Pick a positive sequence `s_k → 0+` below all positive `t i`
      by_cases hpos_ne : posIdx.Nonempty
      · let tmin : ℝ := posIdx.inf' hpos_ne t
        have htmin_pos : 0 < tmin := (Finset.lt_inf'_iff hpos_ne).mpr fun i hi => (Finset.mem_filter.mp hi).2
        let s : ℕ → ℝ := fun k => tmin / ((k : ℝ) + 2)
        have hs_pos : ∀ k, 0 < s k := fun k => div_pos htmin_pos (by positivity)
        have hs_tend : Tendsto s atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine this.congr fun k => ?_
            dsimp only [Function.comp_apply]; rw [one_div]; push_cast; ring_nf
          simpa [s, div_eq_mul_inv] using h1.const_mul tmin
        -- Define adjusted times `t'_k i := max (t i) (s k)` so `s k ≤ t'_k i`, and on `posIdx`, `t'_k i = t i`!
        let t' : ℕ → Fin n → ℝ := fun k i => if 0 < t i then t i else s k
        have ht'_ge : ∀ k i, s k ≤ t' k i := fun k i => by
          dsimp [t']; split_ifs with hti
          · have hmin_le : tmin ≤ t i := Finset.inf'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩)
            have h1 : s k ≤ tmin := div_le_self htmin_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
            exact h1.trans hmin_le
          · exact le_rfl
        have hstep : ∀ k : ℕ,
            (∫ ω in G, Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t' k i) c - BM ω (s k) c) : ℝ) : ℂ) * Complex.I) ∂PGauss) =
            (PGauss.real G : ℂ) *
            (∫ ω, Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t' k i) c - BM ω (s k) c) : ℝ) : ℂ) * Complex.I) ∂PGauss) := by
          intro k
          have h := hind_G_shift (s k) (hs_pos k) n (t' k) (ht'_ge k) a
          convert h using 1 <;> [skip; congr 1] <;> congr 1 <;> funext ω <;> congr 1 <;> ring
        have hpt_tend : ∀ ω : BSpace,
            Tendsto (fun k => Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t' k i) c - BM ω (s k) c) : ℝ) : ℂ) * Complex.I))
              atTop (𝓝 (Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * BM ω (t i) c : ℝ) : ℂ) * Complex.I))) := by
          intro ω
          have hBM0 : Tendsto (fun k => BM ω (s k)) atTop (𝓝 0) := by
            have hcont0 : ContinuousWithinAt (BM ω) (Set.Ici 0) 0 := BM_continuousOn ω 0 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
            rw [← BM_zero ω]
            exact hcont0.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
              (Eventually.of_forall fun k => (hs_pos k).le))
          have hsum_t : Tendsto (fun k => ∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t' k i) c - BM ω (s k) c))
              atTop (𝓝 (∑ i : Fin n, ∑ c : Fin 2, a i c * BM ω (t i) c)) := by
            refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun c _ => ?_
            by_cases hti : 0 < t i
            · simp only [t', hti, ↓reduceIte]
              have hc := (tendsto_pi_nhds.mp hBM0) c
              simpa [sub_zero] using Tendsto.const_mul (a i c) (tendsto_const_nhds.sub hc)
            · simp [a, hti]
          exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp hsum_t
        have hm_k : ∀ k, Measurable (fun ω : BSpace => ∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t' k i) c - BM ω (s k) c)) :=
          fun k => Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun c _ =>
            measurable_const.mul (((measurable_pi_apply c).comp (BM_measurable (t' k i))).sub
              ((measurable_pi_apply c).comp (BM_measurable (s k))))
        have hdom_G : Tendsto (fun k => ∫ ω in G,
            Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t' k i) c - BM ω (s k) c) : ℝ) : ℂ) * Complex.I) ∂PGauss)
            atTop (𝓝 (∫ ω in G, Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * BM ω (t i) c : ℝ) : ℂ) * Complex.I) ∂PGauss)) :=
          tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun k => aestronglyMeasurable_exp_ofReal_I (hm_k k)) (integrable_const 1)
            (fun k => Eventually.of_forall fun ω => by rw [mul_comm, Complex.norm_exp_I_mul_ofReal])
            (Eventually.of_forall hpt_tend)
        have hdom_all : Tendsto (fun k => ∫ ω,
            Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * (BM ω (t' k i) c - BM ω (s k) c) : ℝ) : ℂ) * Complex.I) ∂PGauss)
            atTop (𝓝 (∫ ω, Complex.exp (((∑ i : Fin n, ∑ c : Fin 2, a i c * BM ω (t i) c : ℝ) : ℂ) * Complex.I) ∂PGauss)) :=
          tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun k => aestronglyMeasurable_exp_ofReal_I (hm_k k)) (integrable_const 1)
            (fun k => Eventually.of_forall fun ω => by rw [mul_comm, Complex.norm_exp_I_mul_ofReal])
            (Eventually.of_forall hpt_tend)
        have heq_int := tendsto_nhds_unique hdom_G (by simpa only [← hstep] using hdom_all.const_mul (PGauss.real G : ℂ))
        rw [heq_int, Complex.real_smul]
        rfl
      · -- All `t i = 0`: `a = 0`, trivial!
        have ha0 : ∀ i c, a i c = 0 := fun i c => by
          have hnot : ¬ (0 < t i) := fun h => hpos_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
          simp [a, hnot]
        simp [ha0, Complex.real_smul, Measure.real]
    have happ := congr_arg (fun μ : Measure (Fin n → Point 2) => μ B) hmap_eq
    rw [Measure.map_apply hX hB, Measure.smul_apply, smul_eq_mul, Measure.map_apply hX hB,
      Measure.restrict_apply (hX hB), Set.inter_comm] at happ
    exact happ
  -- Step 4: By π-λ, `PGauss (G ∩ S) = PGauss G * PGauss S` for all `S ∈ mAll`, hence for `S = G`!
  let C : Set (Set BSpace) :=
    {S | ∃ (n : ℕ) (t : Fin n → ℝ) (_ : ∀ i, 0 ≤ t i) (B : Set (Fin n → Point 2)),
      MeasurableSet B ∧ S = (fun ω i => BM ω (t i)) ⁻¹' B}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨n₁, t₁, ht₁, B₁, hB₁, rfl⟩ _ ⟨n₂, t₂, ht₂, B₂, hB₂, rfl⟩ _
    refine ⟨n₁ + n₂, Fin.append t₁ t₂,
      Fin.addCases (fun i => by simpa [Fin.append_left] using ht₁ i)
        (fun i => by simpa [Fin.append_right] using ht₂ i),
      {f | (fun i => f (Fin.castAdd n₂ i)) ∈ B₁ ∧ (fun i => f (Fin.natAdd n₁ i)) ∈ B₂},
      (hB₁.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castAdd n₂ i))).inter
        (hB₂.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.natAdd n₁ i))),
      by ext ω; simp [Fin.append_left, Fin.append_right]⟩
  have hgen_all : mAll_BM = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine iSup_le fun u => ?_
      rintro _ ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨1, fun _ => u.1, fun _ => u.2, (fun f : Fin 1 → Point 2 => f 0) ⁻¹' B,
          hB.preimage (measurable_pi_apply 0), rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, t, ht, B, hB, rfl⟩
      have hm : @Measurable BSpace (Fin n → Point 2) mAll_BM inferInstance (fun ω i => BM ω (t i)) :=
        @measurable_pi_lambda BSpace (Fin n) (fun _ => Point 2) mAll_BM _ _ fun i =>
          (@measurable_iff_comap_le BSpace (Point 2) mAll_BM _ _).mpr (le_iSup_of_le ⟨t i, ht i⟩ le_rfl)
      exact hm hB
  have hind_mAll : ∀ S, MeasurableSet[mAll_BM] S → PGauss (G ∩ S) = PGauss G * PGauss S := by
    intro S hS
    refine @MeasurableSpace.induction_on_inter BSpace mAll_BM
      (fun S _ => PGauss (G ∩ S) = PGauss G * PGauss S) C hgen_all hC_pi
      (by simp) ?_ ?_ ?_ S hS
    · rintro S ⟨n, t, ht, B, hB, rfl⟩
      exact hind_G_all n t ht B hB
    · intro S hS ih
      have hS_meas : MeasurableSet S := mAll_BM_le S hS
      have h1 : PGauss (G ∩ S) + PGauss (G ∩ Sᶜ) = PGauss G := by
        rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
          (hG_meas.inter hS_meas.compl), Set.inter_union_compl]
      have h2 : PGauss G * PGauss S + PGauss G * PGauss Sᶜ = PGauss G := by
        rw [← mul_add, measure_add_measure_compl hS_meas, measure_univ, mul_one]
      rw [ih] at h1
      have hfin : PGauss G * PGauss S ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top PGauss G) (measure_ne_top PGauss S)
      exact (ENNReal.add_right_inj hfin).mp (h1.trans h2.symm)
    · intro f hdisj hf ih
      have hf_meas : ∀ k, MeasurableSet (f k) := fun k => mAll_BM_le (f k) (hf k)
      have hdisj' : Pairwise (Function.onFun Disjoint fun k => G ∩ f k) := fun i j hij =>
        (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
      rw [Set.inter_iUnion, measure_iUnion hdisj' (fun k => hG_meas.inter (hf_meas k)),
        measure_iUnion hdisj hf_meas, ← ENNReal.tsum_mul_left]
      exact tsum_congr ih
  have hsq : PGauss G = PGauss G * PGauss G := by
    simpa [Set.inter_self] using hind_mAll G hG_mAll
  have hfin : PGauss G ≠ ⊤ := measure_ne_top PGauss G
  have hreal : (PGauss G).toReal = (PGauss G).toReal * (PGauss G).toReal := by
    have := congr_arg ENNReal.toReal hsq
    rwa [ENNReal.toReal_mul] at this
  rcases mul_eq_zero.mp (by linarith : (PGauss G).toReal * ((PGauss G).toReal - 1) = 0) with h0 | h1
  · left; exact (ENNReal.toReal_eq_zero_iff (PGauss G)).mp h0 |>.resolve_right hfin
  · right
    have h1' : (PGauss G).toReal = 1 := sub_eq_zero.mp h1
    rw [← ENNReal.ofReal_toReal hfin, h1', ENNReal.ofReal_one]

/-- Proof of `regularBoundary Rset PGauss BM`. -/
private lemma BM_regularBoundary : regularBoundary Rset PGauss BM := by
  intro z hz
  -- For any `δ > 0`, define the hit event `A δ := {ω | ∃ t ∈ Set.Ioo 0 δ, z + BM ω t ∉ Rset}`
  let A : ℝ → Set BSpace := fun δ => {ω | ∃ t ∈ Set.Ioo 0 δ, z + BM ω t ∉ Rset}
  let G : Set BSpace := ⋂ k : ℕ, A (((k : ℝ) + 2)⁻¹)
  -- Express `A δ` using countable rationals on compact subintervals `[δ / (m + 2), δ * (m + 1) / (m + 2)]`,
  -- showing `A δ` is measurable in `mF δ`!
  have hA_meas : ∀ δ : ℝ, 0 < δ → MeasurableSet[mF_BM δ] (A δ) := by
    intro δ hδ
    have hsub_eq : A δ = ⋃ m : ℕ,
        ⋂ r : ℕ, ⋃ q : {q : ℚ // δ / ((m : ℝ) + 2) ≤ (q : ℝ) ∧ (q : ℝ) ≤ δ * ((m : ℝ) + 1) / ((m : ℝ) + 2)},
          {ω : BSpace | Metric.infDist (z + BM ω (q : ℝ)) Rsetᶜ < ((r : ℝ) + 1)⁻¹} := by
      ext ω
      simp only [A, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · rintro ⟨t, ⟨ht0, htδ⟩, htnotR⟩
        -- Choose `m ≥ 1` large enough that `δ / (m + 2) < t < δ * (m + 1) / (m + 2)`
        obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (max (δ / t) (δ / (δ - t))))
        have hm_pos : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
        have hm_max : max (δ / t) (δ / (δ - t)) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
        have hm1 : δ / ((m : ℝ) + 2) < t := by
          have h1 : δ / t < (m : ℝ) + 2 := lt_trans (lt_of_le_of_lt (le_max_left _ _) hm_max) (by linarith)
          exact (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ ht0).mp h1; linarith)
        have hm2 : t < δ * ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
          have h1 : δ / (δ - t) < (m : ℝ) + 2 := lt_trans (lt_of_le_of_lt (le_max_right _ _) hm_max) (by linarith)
          have h2 : δ < ((m : ℝ) + 2) * (δ - t) := (div_lt_iff₀ (sub_pos.mpr htδ)).mp h1
          exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
        refine ⟨m, fun r => ?_⟩
        -- By continuity of `u ↦ infDist (z + BM ω u) Rsetᶜ` at `t` (where its value is `0`), pick a rational `q` near `t`!
        have hcont : ContinuousWithinAt (fun u => Metric.infDist (z + BM ω u) Rsetᶜ) (Set.Ici 0) t :=
          (Metric.continuous_infDist_pt Rsetᶜ).continuousAt.comp_continuousWithinAt
            (continuousWithinAt_const.add (BM_continuousOn ω t ht0.le))
        have hval0 : Metric.infDist (z + BM ω t) Rsetᶜ = 0 := Metric.infDist_zero_of_mem htnotR
        have hIci_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 t :=
          mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, ht0⟩
        have hnhds : {u | Metric.infDist (z + BM ω u) Rsetᶜ < ((r : ℝ) + 1)⁻¹} ∈ 𝓝[Set.Ici 0] t := by
          refine hcont.preimage_mem_nhdsWithin (isOpen_lt continuous_id continuous_const |>.mem_nhds ?_)
          show Metric.infDist (z + BM ω t) Rsetᶜ < ((r : ℝ) + 1)⁻¹
          rw [hval0]; positivity
        rw [nhdsWithin_eq_nhds.mpr hIci_nhds] at hnhds
        rcases Metric.mem_nhds_iff.mp hnhds with ⟨η, hη_pos, hη_sub⟩
        let lo := max (δ / ((m : ℝ) + 2)) (t - η / 2)
        let hi := min (δ * ((m : ℝ) + 1) / ((m : ℝ) + 2)) (t + η / 2)
        have hδ_lt : δ / ((m : ℝ) + 2) < δ * ((m : ℝ) + 1) / ((m : ℝ) + 2) :=
          div_lt_div_of_pos_right (by nlinarith) (by positivity)
        have hlohi : lo < hi := lt_min (max_lt hδ_lt (by linarith)) (max_lt (by linarith) (by linarith))
        rcases exists_rat_btwn hlohi with ⟨q, hq1, hq2⟩
        refine ⟨⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
        apply hη_sub
        rw [Metric.mem_ball, Real.dist_eq]
        have : t - η / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
        have : (q : ℝ) < t + η / 2 := lt_of_lt_of_le hq2 (min_le_right _ _)
        rw [abs_lt]; constructor <;> linarith
      · rintro ⟨m, hm⟩
        let a : ℝ := δ / ((m : ℝ) + 2)
        let b : ℝ := δ * ((m : ℝ) + 1) / ((m : ℝ) + 2)
        have ha_pos : 0 < a := by positivity
        have hb_lt : b < δ := by
          dsimp [b]; rw [div_lt_iff₀ (by positivity)]; nlinarith
        choose q hq_dist using hm
        have hq_mem : ∀ r : ℕ, ((q r).1 : ℝ) ∈ Set.Icc a b := fun r => (q r).2
        obtain ⟨t, ht_Icc, φ, hφ_mono, ht_tend⟩ := isCompact_Icc.tendsto_subseq hq_mem
        have ht0 : 0 < t := lt_of_lt_of_le ha_pos ht_Icc.1
        have htδ : t < δ := lt_of_le_of_lt ht_Icc.2 hb_lt
        refine ⟨t, ⟨ht0, htδ⟩, ?_⟩
        have hIci_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 t :=
          mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, ht0⟩
        have hcont : ContinuousAt (fun u => Metric.infDist (z + BM ω u) Rsetᶜ) t :=
          ((Metric.continuous_infDist_pt Rsetᶜ).continuousAt.comp_continuousWithinAt
            (continuousWithinAt_const.add (BM_continuousOn ω t ht0.le))).continuousAt hIci_nhds
        have hlim : Tendsto (fun r => Metric.infDist (z + BM ω ((q (φ r)).1 : ℝ)) Rsetᶜ) atTop
            (𝓝 (Metric.infDist (z + BM ω t) Rsetᶜ)) := hcont.tendsto.comp ht_tend
        have hlim0 : Tendsto (fun r => Metric.infDist (z + BM ω ((q (φ r)).1 : ℝ)) Rsetᶜ) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun r => (hq_dist (φ r)).le) ?_
          simpa [Function.comp_def, one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
        have hzero : Metric.infDist (z + BM ω t) Rsetᶜ = 0 := tendsto_nhds_unique hlim hlim0
        have hne : Rsetᶜ.Nonempty := ⟨fun _ => 200, fun h => by have := h.1.1; norm_num at this⟩
        exact isOpen_Rset.isClosed_compl.mem_iff_infDist_zero hne |>.mpr hzero
    rw [hsub_eq]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun r => MeasurableSet.iUnion fun q => ?_
    have hq_Icc : (q.1 : ℝ) ∈ Set.Icc (0 : ℝ) δ := by
      refine ⟨le_trans (by positivity : (0 : ℝ) ≤ δ / ((m : ℝ) + 2)) q.2.1,
        q.2.2.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)⟩
    have hm_q : @Measurable BSpace (Point 2) (mF_BM δ) inferInstance (fun ω => BM ω (q.1 : ℝ)) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le ⟨(q.1 : ℝ), hq_Icc⟩ le_rfl)
    have hopen : IsOpen {p : Point 2 | Metric.infDist (z + p) Rsetᶜ < ((r : ℝ) + 1)⁻¹} :=
      isOpen_lt ((Metric.continuous_infDist_pt Rsetᶜ).comp (continuous_const.add continuous_id)) continuous_const
    exact hm_q hopen.measurableSet
  -- `G` is measurable in `mF_BM s` for EVERY `s > 0`!
  have hG_mF : ∀ s : ℝ, 0 < s → MeasurableSet[mF_BM s] G := by
    intro s hs
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt s⁻¹
    have hG_eq : G = ⋂ k : ℕ, A (((k + k₀ : ℕ) : ℝ) + 2)⁻¹ := by
      ext ω; simp only [G, Set.mem_iInter]
      constructor
      · intro h k; exact h (k + k₀)
      · intro h k
        have h1 : (((k + k₀ : ℕ) : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ :=
          inv_anti₀ (by positivity) (by push_cast; linarith)
        rcases h k with ⟨t, ⟨ht0, ht1⟩, hnot⟩
        exact ⟨t, ⟨ht0, lt_of_lt_of_le ht1 h1⟩, hnot⟩
    rw [hG_eq]
    refine MeasurableSet.iInter fun k => ?_
    have hδ_le : (((k + k₀ : ℕ) : ℝ) + 2)⁻¹ ≤ s := by
      rw [inv_le_comm₀ (by positivity) hs]
      push_cast; linarith
    have hle : mF_BM (((k + k₀ : ℕ) : ℝ) + 2)⁻¹ ≤ mF_BM s :=
      iSup_le fun u => le_iSup_of_le ⟨u.1, ⟨u.2.1, u.2.2.trans hδ_le⟩⟩ le_rfl
    exact hle _ (hA_meas _ (by positivity))
  -- Lower bound `PGauss G > 0`
  have hPG_pos : 0 < PGauss G := by
    have hanti : Antitone (fun k : ℕ => A (((k : ℝ) + 2)⁻¹)) := fun i j hij ω ⟨t, ⟨ht0, ht1⟩, hnot⟩ =>
      ⟨t, ⟨ht0, lt_of_lt_of_le ht1 (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2))⟩, hnot⟩
    have hmeasA : ∀ k : ℕ, MeasurableSet (A (((k : ℝ) + 2)⁻¹)) := fun k =>
      mF_BM_le _ _ (hA_meas _ (by positivity))
    have hinf : PGauss G = ⨅ k : ℕ, PGauss (A (((k : ℝ) + 2)⁻¹)) :=
      hanti.measure_iInter (fun k => (hmeasA k).nullMeasurableSet) ⟨0, measure_ne_top PGauss _⟩
    rw [hinf]
    rw [frontier_Rset_eq] at hz
    rcases hz with hzBox | hzE
    · have hc : 0 < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
      refine lt_of_lt_of_le hc (le_iInf fun k => ?_)
      let tk : ℝ := ((k : ℝ) + 3)⁻¹
      have htk0 : 0 < tk := by positivity
      have htk_lt : tk < ((k : ℝ) + 2)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
      refine (prob_exit_Box_half hzBox htk0).trans (measure_mono fun ω hω => ?_)
      exact ⟨tk, ⟨htk0, htk_lt⟩, fun hR => hω hR.1⟩
    · have hc : 0 < ENNReal.ofReal (1 / (1152 * Real.pi * Real.exp 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      refine lt_of_lt_of_le hc (le_iInf fun k => ?_)
      let tk : ℝ := ((k : ℝ) + 3)⁻¹
      have htk0 : 0 < tk := by positivity
      have htk1 : tk < 1 := by
        dsimp [tk]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) k]
      have htk_lt : tk < ((k : ℝ) + 2)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
      refine (prob_hit_E_uniform hzE htk0 htk1).trans (measure_mono fun ω hω => ?_)
      exact ⟨tk, ⟨htk0, htk_lt⟩, fun hR => hR.2 hω⟩
  have hPG_one : PGauss G = 1 :=
    (BM_blumenthal_zero_one hG_mF).resolve_left hPG_pos.ne'
  have hG_ae : ∀ᵐ ω ∂PGauss, ω ∈ G := by
    have hG_meas : MeasurableSet G := mF_BM_le 1 G (hG_mF 1 one_pos)
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hG_meas).mpr hPG_one
  filter_upwards [hG_ae] with ω hω δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  have hk_lt : ((k : ℝ) + 2)⁻¹ < δ := by
    rw [inv_lt_comm₀ (by positivity) hδ]; linarith
  rcases Set.mem_iInter.mp hω k with ⟨t, ⟨ht0, ht1⟩, hnot⟩
  exact ⟨t, ⟨ht0, lt_trans ht1 hk_lt⟩, hnot⟩

/-- Positive lower bound on `PGauss {ω | BM ω 1 ∈ E ∧ ∀ s ∈ [0, 1], BM ω s ∈ Box}`! -/
private lemma PGauss_goodHit_pos :
    0 < PGauss {ω : BSpace | BM ω 1 ∈ E ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box} := by
  -- Step 1: `PGauss {ω | BM ω 1 ∈ E} ≥ (1 / 2 * (2π)^{-1/2} * e^{-1/2})^2 = 1 / (8 π e) > 1 / 100`
  have hhit_ge : ENNReal.ofReal (1 / 100) ≤ PGauss {ω : BSpace | BM ω 1 ∈ E} := by
    have h1d : ∀ c : Fin 2, ENNReal.ofReal (1 / 10) ≤ gaussianReal 0 1 K := by
      intro c
      rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpdf : ∀ x ∈ K, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) ≤ gaussianPDFReal 0 1 x := by
        intro x hx
        rw [gaussianPDFReal_def]
        simp only [sub_zero, NNReal.coe_one, mul_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hI := K_subset_Icc hx
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hI.1, hI.2]
        linarith
      have hvol_fin : volume K ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono K_subset_Icc)
      have hvol_real : (1 / 2 : ℝ) ≤ (volume K).toReal := by
        have := ENNReal.toReal_mono hvol_fin volume_K_ge_half
        rwa [ENNReal.toReal_ofReal (by norm_num)] at this
      have hconst : (1 / 10 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) * (1 / 2) := by
        -- `√(2π) < 3` (since `2π < 9`, as `π < 4`), `e^{1/2} < 5/3` (since `e < 25/9`, as `e < 2.7183`)
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hsq : Real.sqrt (2 * Real.pi) < 3 := by
          rw [Real.sqrt_lt' (by norm_num)]; linarith
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he_half : Real.exp (1 / 2) < 5 / 3 := by
          have hsqe : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
        have hinv1 : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [one_div]; exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsq
        have hinv2 : (3 / 5 : ℝ) < Real.exp (-(1 / 2)) := by
          rw [Real.exp_neg]
          have h1 : (5 / 3 : ℝ)⁻¹ < (Real.exp (1 / 2))⁻¹ :=
            inv_strictAnti₀ (Real.exp_pos _) he_half
          norm_num at h1; exact h1
        nlinarith [Real.exp_pos (-(1 / 2))]
      calc (1 / 10 : ℝ)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) * (1 / 2) := hconst
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) * (volume K).toReal :=
            mul_le_mul_of_nonneg_left hvol_real (by positivity)
        _ = ∫ _ in K, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) ∂volume := by
            simp [Measure.real, mul_comm]
        _ ≤ ∫ x in K, gaussianPDFReal 0 1 x ∂volume :=
            setIntegral_mono_on (integrableOn_const hvol_fin)
              (integrable_gaussianPDFReal 0 1).integrableOn isClosed_K.measurableSet hpdf
    have hprod : PGauss {ω : BSpace | BM ω 1 ∈ E} =
        PGauss {ω | BM ω 1 0 ∈ K} * PGauss {ω | BM ω 1 1 ∈ K} :=
      (BM_coords_indep 1).measure_inter_preimage_eq_mul K K isClosed_K.measurableSet isClosed_K.measurableSet
    have hm0 : PGauss {ω | BM ω 1 0 ∈ K} = gaussianReal 0 1 K := by
      change PGauss ((fun ω => BM ω 1 0) ⁻¹' K) = _
      have h : PGauss.map (fun ω => BM ω 1 0) = gaussianReal 0 1 := by
        convert BM_coord_map 0 one_pos
        congr 1
      rw [← h, Measure.map_apply (BM_coord_measurable 1 0) isClosed_K.measurableSet]
    have hm1 : PGauss {ω | BM ω 1 1 ∈ K} = gaussianReal 0 1 K := by
      change PGauss ((fun ω => BM ω 1 1) ⁻¹' K) = _
      have h : PGauss.map (fun ω => BM ω 1 1) = gaussianReal 0 1 := by
        convert BM_coord_map 1 one_pos
        congr 1
      rw [← h, Measure.map_apply (BM_coord_measurable 1 1) isClosed_K.measurableSet]
    rw [hprod, hm0, hm1]
    calc ENNReal.ofReal (1 / 100) = ENNReal.ofReal (1 / 10) * ENNReal.ofReal (1 / 10) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul' (h1d 0) (h1d 1)
  -- Step 2: Bound `PGauss {ω | ∃ s ∈ [0, 1], BM ω s ∉ Box} < 1 / 200` via Schauder tail bound!
  let BadSup : Set BSpace :=
    GoodBMᶜ ∪
    (⋃ c : Fin 2, {ω : BSpace | (50 : ℝ) ≤ |ω (c, 0, 0)|}) ∪
    (⋃ c : Fin 2, ⋃ n : ℕ, ⋃ j ∈ Finset.range (2 ^ n),
      {ω : BSpace | (10 + 2 * (n : ℝ)) ≤ |ω (c, 0, 2 ^ n + j)|})
  have hsub_bad : {ω : BSpace | ¬ ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box} ⊆ BadSup := by
    intro ω hω
    by_contra hnot
    simp only [BadSup, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq,
      Finset.mem_range, not_or, not_not, not_exists, not_le] at hnot
    rcases hnot with ⟨⟨hgood, h0_lt⟩, hlev_lt⟩
    apply hω
    intro s hs
    -- Show `|BM ω s c| < 100` for `c = 0, 1`
    have hcoord_lt : ∀ c : Fin 2, |BM ω s c| < 100 := by
      intro c
      have hBM_eq : BM ω s c = blockB ω c 0 s := by
        rcases lt_or_eq_of_le hs.2 with hlt | heq
        · have hfl : ⌊s⌋₊ = 0 := (Nat.floor_eq_iff hs.1).mpr ⟨by simp [hs.1], by simpa using hlt⟩
          simp [BM, hs.1, hfl]
        · rw [heq]; simp [BM, blockB_zero]
      rw [hBM_eq]
      unfold blockB
      simp only [hgood, ↓reduceIte]
      have hsum_term : ∀ n : ℕ, |levelTerm ω c 0 n s| ≤
          (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2) := fun n =>
        abs_sum_schauder_level_le n (fun j => ω (c, 0, 2 ^ n + j))
          (10 + 2 * (n : ℝ)) (by positivity) (fun j hj => (hlev_lt c n j hj).le) s
      have hgeom1 : Summable (fun n : ℕ => ((Real.sqrt 2)⁻¹ : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by positivity) (by
          rw [inv_lt_one_iff₀]; right; rw [Real.lt_sqrt (by norm_num)]; norm_num)
      have hsum_upper : Summable (fun n : ℕ => (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2)) := by
        have heq : (fun n : ℕ => (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2)) =
            fun n : ℕ => 5 * ((Real.sqrt 2)⁻¹ : ℝ) ^ n + 2 * ((n : ℝ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2)) := by
          funext n; rw [sqrt_two_pow n, inv_pow]; ring
        rw [heq]
        exact (hgeom1.mul_left 5).add (summable_n_mul_sqrt_inv.mul_left 2)
      have htsum_le : |∑' n : ℕ, levelTerm ω c 0 n s| ≤
          ∑' n : ℕ, (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2) := by
        have h1 := norm_tsum_le_tsum_norm (Summable.of_norm_bounded (f := fun n => levelTerm ω c 0 n s)
          hsum_upper (fun n => by simpa [Real.norm_eq_abs] using hsum_term n)).norm
        simpa [Real.norm_eq_abs] using h1.trans (Summable.tsum_le_tsum hsum_term
          (Summable.of_norm_bounded (f := fun n => levelTerm ω c 0 n s)
            hsum_upper (fun n => by simpa [Real.norm_eq_abs] using hsum_term n)).norm hsum_upper)
      -- Bound `∑' n, (10 + 2n) / (2 * (√2)^n) ≤ 50`:
      -- `1 / (√2) ≤ 3/4` (`(3/4)^2 = 9/16 > 1/2`), and `(10 + 2n)/2 * (3/4)^n ≤ 5 * (3/4)^n + n * (3/4)^n`:
      -- `∑ (3/4)^n = 4`, `n ≤ 2 * (8/7)^n`? Even simpler: `(n : ℝ) ≤ 4 * (8/7)^n`? Wait: `3/4 * 8/7 = 6/7`,
      -- `∑ n (3/4)^n = (3/4) / (1/4)^2 = 12`, so `5 * 4 + 12 = 32 < 50`!!
      have h34 : ((Real.sqrt 2)⁻¹ : ℝ) ≤ 3 / 4 := by
        have hsq : (4 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hge
        norm_num at this; exact this
      have hbound_50 : ∑' n : ℕ, (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2) ≤ 50 := by
        -- Compare `(10 + 2n) * (√2)^{-n} / 2 ≤ 5 * (3/4)^n + 8 * (15/16)^n`?
        -- Even cleaner: `n ≤ 12 * (15/16 / (3/4))^n = 12 * (5/4)^n` (actually `n ≤ 4 * (5/4)^n`,
        -- and `(3/4) * (5/4) = 15/16`? Wait `4 * 16 = 64` too big!).
        -- Use `n ≤ 3 * (4/3)^n`? Wait: `(3/4)` vs `(√2)⁻¹ ≈ 0.7071`:
        -- `2 * n ≤ 4 * (11/10)^n`? No, `(11/10)^n ≥ 1 + n/10`, so `n ≤ 10 * (11/10)^n`!
        -- Wait: `∑ n * r^n = r / (1 - r)^2` directly! Compute `(1 - 3/4) * ∑_{n<L} n * (3/4)^n` by telescoping!
        have hpart : ∀ L : ℕ, ∑ n ∈ Finset.range L, (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2) ≤ 50 := by
          intro L
          have h1 : ∀ n : ℕ, (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2) ≤
              5 * (3 / 4 : ℝ) ^ n + (n : ℝ) * (3 / 4 : ℝ) ^ n := fun n => by
            rw [sqrt_two_pow n, ← inv_pow]
            have hp : ((Real.sqrt 2)⁻¹ : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n :=
              pow_le_pow_left₀ (by positivity) h34 n
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hsum1 : ∑ n ∈ Finset.range L, (3 / 4 : ℝ) ^ n ≤ 4 := by
            have := geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) L
            rw [this]
            have hgeo : ((3 / 4 : ℝ) ^ L - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ L := by ring
            rw [hgeo]
            have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ L := by positivity
            linarith
          -- Exact telescoping identity: `(1 / 4) * ∑_{n < L} n * (3/4)^n ≤ (3/4) * ∑_{n < L} (3/4)^n ≤ 3`!
          have hsum2 : ∑ n ∈ Finset.range L, (n : ℝ) * (3 / 4 : ℝ) ^ n ≤ 12 := by
            have htele : ∀ K : ℕ,
                (1 / 4 : ℝ) * (∑ n ∈ Finset.range K, (n : ℝ) * (3 / 4 : ℝ) ^ n) +
                (K : ℝ) * (3 / 4 : ℝ) ^ K =
                (3 / 4 : ℝ) * (∑ n ∈ Finset.range K, (3 / 4 : ℝ) ^ n) := by
              intro K
              induction K with
              | zero => simp
              | succ K ihK =>
                  rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
                    Nat.cast_add, Nat.cast_one, pow_succ]
                  have hring : ((K : ℝ) + 1) * ((3 / 4 : ℝ) ^ K * (3 / 4)) =
                      (3 / 4 : ℝ) * ((K : ℝ) * (3 / 4 : ℝ) ^ K) + (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ K := by
                    ring
                  linarith
            have h1 := htele L
            have hnn : 0 ≤ (L : ℝ) * (3 / 4 : ℝ) ^ L := by positivity
            linarith
          calc ∑ n ∈ Finset.range L, (10 + 2 * (n : ℝ)) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ / 2)
              ≤ ∑ n ∈ Finset.range L, (5 * (3 / 4 : ℝ) ^ n + (n : ℝ) * (3 / 4 : ℝ) ^ n) :=
                Finset.sum_le_sum fun n _ => h1 n
            _ = 5 * (∑ n ∈ Finset.range L, (3 / 4 : ℝ) ^ n) + ∑ n ∈ Finset.range L, (n : ℝ) * (3 / 4 : ℝ) ^ n := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ ≤ 5 * 4 + 12 := by linarith
            _ ≤ 50 := by norm_num
        exact hsum_upper.tsum_le_of_sum_range_le hpart
      calc |ω (c, 0, 0) * s + ∑' n : ℕ, levelTerm ω c 0 n s|
          ≤ |ω (c, 0, 0) * s| + |∑' n : ℕ, levelTerm ω c 0 n s| := abs_add_le _ _
        _ = |ω (c, 0, 0)| * s + |∑' n : ℕ, levelTerm ω c 0 n s| := by rw [abs_mul, abs_of_nonneg hs.1]
        _ ≤ |ω (c, 0, 0)| * 1 + 50 := by linarith [mul_le_mul_of_nonneg_left hs.2 (abs_nonneg (ω (c, 0, 0)))]
        _ < 50 + 50 := by linarith [h0_lt c]
        _ = 100 := by norm_num
    exact ⟨hcoord_lt 0, hcoord_lt 1⟩
  have hBad_lt : PGauss BadSup < ENNReal.ofReal (1 / 100) := by
    have hgood0 : PGauss GoodBMᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_GoodBM).mpr PGauss_GoodBM_eq_one
    have h1 : PGauss (⋃ c : Fin 2, {ω : BSpace | (50 : ℝ) ≤ |ω (c, 0, 0)|}) ≤
        ENNReal.ofReal (4 * Real.exp (1 / 2) * Real.exp (-50)) := by
      calc PGauss (⋃ c : Fin 2, {ω : BSpace | (50 : ℝ) ≤ |ω (c, 0, 0)|})
          ≤ ∑ c : Fin 2, PGauss {ω : BSpace | (50 : ℝ) ≤ |ω (c, 0, 0)|} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _c : Fin 2, ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-50)) :=
            Finset.sum_le_sum fun c _ => PGauss_coord_abs_tail _ _
        _ = ENNReal.ofReal (4 * Real.exp (1 / 2) * Real.exp (-50)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by norm_num)]; congr 1; push_cast; ring
    have h2 : PGauss (⋃ c : Fin 2, ⋃ n : ℕ, ⋃ j ∈ Finset.range (2 ^ n),
        {ω : BSpace | (10 + 2 * (n : ℝ)) ≤ |ω (c, 0, 2 ^ n + j)|}) ≤
        ENNReal.ofReal (8 * Real.exp (1 / 2) * Real.exp (-10)) := by
      have hr : 2 / Real.exp 2 < 1 / 2 := by
        have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he2 : (4 : ℝ) < Real.exp 2 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        rw [div_lt_div_iff₀ (Real.exp_pos 2) (by norm_num)]; linarith
      have hgeom : Summable (fun n : ℕ => (4 * Real.exp (1 / 2) * Real.exp (-10)) * (2⁻¹ : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsum_eq : ∑' n : ℕ, (4 * Real.exp (1 / 2) * Real.exp (-10)) * (2⁻¹ : ℝ) ^ n =
          8 * Real.exp (1 / 2) * Real.exp (-10) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      calc PGauss (⋃ c : Fin 2, ⋃ n : ℕ, ⋃ j ∈ Finset.range (2 ^ n),
            {ω : BSpace | (10 + 2 * (n : ℝ)) ≤ |ω (c, 0, 2 ^ n + j)|})
          ≤ ∑ c : Fin 2, PGauss (⋃ n : ℕ, ⋃ j ∈ Finset.range (2 ^ n),
            {ω : BSpace | (10 + 2 * (n : ℝ)) ≤ |ω (c, 0, 2 ^ n + j)|}) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _c : Fin 2, ∑' n : ℕ, ENNReal.ofReal ((2 * Real.exp (1 / 2) * Real.exp (-10)) * (2⁻¹ : ℝ) ^ n) := by
            refine Finset.sum_le_sum fun c _ => (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_)
            calc PGauss (⋃ j ∈ Finset.range (2 ^ n), {ω : BSpace | (10 + 2 * (n : ℝ)) ≤ |ω (c, 0, 2 ^ n + j)|})
                ≤ ∑ j ∈ Finset.range (2 ^ n), PGauss {ω : BSpace | (10 + 2 * (n : ℝ)) ≤ |ω (c, 0, 2 ^ n + j)|} :=
                  measure_biUnion_finset_le _ _
              _ ≤ ∑ _j ∈ Finset.range (2 ^ n), ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-(10 + 2 * (n : ℝ)))) :=
                  Finset.sum_le_sum fun j _ => PGauss_coord_abs_tail _ _
              _ ≤ ENNReal.ofReal ((2 * Real.exp (1 / 2) * Real.exp (-10)) * (2⁻¹ : ℝ) ^ n) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hexp : Real.exp (-(10 + 2 * (n : ℝ))) = Real.exp (-10) * (Real.exp 2)⁻¹ ^ n := by
                    rw [neg_add, Real.exp_add, inv_pow, ← Real.exp_nat_mul]
                    congr 1
                    rw [Real.exp_neg]
                    congr 2; ring
                  rw [hexp, Nat.cast_pow, Nat.cast_ofNat]
                  have hpow : (2 : ℝ) ^ n * ((Real.exp 2)⁻¹) ^ n ≤ (2⁻¹ : ℝ) ^ n := by
                    rw [← mul_pow]
                    exact pow_le_pow_left₀ (by positivity) (by rw [← div_eq_mul_inv]; exact hr.le.trans (by norm_num)) n
                  have hcoef : 0 ≤ 2 * Real.exp (1 / 2) * Real.exp (-10) := by positivity
                  nlinarith
        _ = ENNReal.ofReal (8 * Real.exp (1 / 2) * Real.exp (-10)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← ENNReal.tsum_mul_left]
            have heq : ∀ n : ℕ, (2 : ENNReal) * ENNReal.ofReal ((2 * Real.exp (1 / 2) * Real.exp (-10)) * (2⁻¹ : ℝ) ^ n) =
                ENNReal.ofReal ((4 * Real.exp (1 / 2) * Real.exp (-10)) * (2⁻¹ : ℝ) ^ n) := fun n => by
              rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
            simp_rw [heq]
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom, hsum_eq]
    have hnum : 4 * Real.exp (1 / 2) * Real.exp (-50) + 8 * Real.exp (1 / 2) * Real.exp (-10) < 1 / 100 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he_half : Real.exp (1 / 2) < 2 := by
        have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have he10 : Real.exp (-10) < 1 / 10000 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)]
        have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h10 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hpow : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ h10 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
        norm_num at hpow; linarith
      have he50 : Real.exp (-50) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by norm_num)
      nlinarith [Real.exp_pos (1 / 2), Real.exp_pos (-10)]
    calc PGauss BadSup
        ≤ PGauss GoodBMᶜ + PGauss (⋃ c : Fin 2, {ω : BSpace | (50 : ℝ) ≤ |ω (c, 0, 0)|}) +
          PGauss (⋃ c : Fin 2, ⋃ n : ℕ, ⋃ j ∈ Finset.range (2 ^ n),
            {ω : BSpace | (10 + 2 * (n : ℝ)) ≤ |ω (c, 0, 2 ^ n + j)|}) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ 0 + ENNReal.ofReal (4 * Real.exp (1 / 2) * Real.exp (-50)) +
          ENNReal.ofReal (8 * Real.exp (1 / 2) * Real.exp (-10)) := by
          rw [hgood0]; exact add_le_add (add_le_add le_rfl h1) h2
      _ = ENNReal.ofReal (4 * Real.exp (1 / 2) * Real.exp (-50) + 8 * Real.exp (1 / 2) * Real.exp (-10)) := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal (1 / 100) := ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hnum
  -- Step 3: `P(BM ω 1 ∈ E) ≤ P(GoodHit) + P(BadSup)` forces `P(GoodHit) > 0`!
  have hcov : {ω : BSpace | BM ω 1 ∈ E} ⊆
      {ω : BSpace | BM ω 1 ∈ E ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box} ∪ BadSup := by
    intro ω hω
    by_cases hall : ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box
    · exact Or.inl ⟨hω, hall⟩
    · exact Or.inr (hsub_bad hall)
  have hle := (hhit_ge.trans (measure_mono hcov)).trans (measure_union_le _ _)
  by_contra h0
  push_neg at h0
  have hzero : PGauss {ω : BSpace | BM ω 1 ∈ E ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box} = 0 :=
    nonpos_iff_eq_zero.mp h0
  rw [hzero, zero_add] at hle
  exact not_lt_of_ge hle hBad_lt

/-- On the positive-measure event `GoodHit`, `payoff Rset fPayoff (0 + BM ω) = 1`. -/
private lemma payoff_eq_one_of_goodHit {ω : BSpace}
    (h1 : BM ω 1 ∈ E) (hbox : ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box) :
    payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) = 1 := by
  unfold payoff
  dsimp only
  have hne : {t : ℝ | 0 ≤ t ∧ (0 : Point 2) + BM ω t ∉ Rset}.Nonempty :=
    ⟨1, zero_le_one, fun hR => hR.2 (by simpa using h1)⟩
  simp only [hne, ↓reduceIte]
  let A := {t : ℝ | 0 ≤ t ∧ (0 : Point 2) + BM ω t ∉ Rset}
  let τ := sInf A
  have hbdd : BddBelow A := ⟨0, fun t ht => ht.1⟩
  have hτ_nn : 0 ≤ τ := le_csInf hne (fun t ht => ht.1)
  have hτ_le1 : τ ≤ 1 := csInf_le hbdd ⟨zero_le_one, fun hR => hR.2 (by simpa using h1)⟩
  -- Since `Rset` is open and `BM ω` is continuous on `[0, ∞)`, `BM ω τ ∉ Rset`!
  have hτ_notR : (0 : Point 2) + BM ω τ ∉ Rset := by
    intro hR
    have hcont : ContinuousWithinAt (fun t => (0 : Point 2) + BM ω t) (Set.Ici 0) τ :=
      continuousWithinAt_const.add (BM_continuousOn ω τ hτ_nn)
    rcases Metric.mem_nhdsWithin_iff.mp (hcont.preimage_mem_nhdsWithin (isOpen_Rset.mem_nhds hR)) with
      ⟨η, hη_pos, hη_sub⟩
    rcases exists_lt_of_csInf_lt hne (by linarith : τ < τ + η / 2) with ⟨t, htA, ht_lt⟩
    have ht_ge : τ ≤ t := csInf_le hbdd htA
    have hdist : dist t τ < η := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith
    exact htA.2 (hη_sub ⟨Metric.mem_ball.mpr hdist, htA.1⟩)
  have hτ_box : (0 : Point 2) + BM ω τ ∈ Box := by simpa using hbox τ ⟨hτ_nn, hτ_le1⟩
  have hτ_E : (0 : Point 2) + BM ω τ ∈ E := by
    by_contra hnotE; exact hτ_notR ⟨hτ_box, hnotE⟩
  change fPayoff ((0 : Point 2) + BM ω τ) = 1
  rw [fPayoff, if_pos hτ_E]

/-- Main refutation of `OMA.S_mo_490216_c2.main`. -/
private lemma main_refuted : ¬ (type_of% @OMA.S_mo_490216_c2.main) := by
  intro hmain
  rcases hmain 2 (by norm_num) Rset isOpen_Rset isBounded_Rset BSpace PGauss PGauss_isProb
    BM BM_brownianLaw BM_regularBoundary fPayoff continuousOn_fPayoff
    walkMeasure walkMeasure_isProb walkMeasure_walkLaw 0 zero_mem_Rset with
    ⟨_, hH_int, htend⟩
  -- Along `ε_m = (N m)⁻¹ → 0+`, `∫ W ε_m ∂walkMeasure = 0`
  have hlim0 : Tendsto (fun m : ℕ => ∫ ω, payoff Rset fPayoff
      (segmentPath (0 : Point 2) ((N m : ℝ))⁻¹ ω) ∂walkMeasure) atTop
      (𝓝 (∫ ω, payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) ∂PGauss)) :=
    htend.comp inv_N_tendsto_nhdsGT
  have hzero_seq : (fun m : ℕ => ∫ ω, payoff Rset fPayoff
      (segmentPath (0 : Point 2) ((N m : ℝ))⁻¹ ω) ∂walkMeasure) = fun _ => 0 :=
    funext integral_W_eq_zero
  rw [hzero_seq] at hlim0
  have hH_zero : ∫ ω, payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) ∂PGauss = 0 :=
    tendsto_nhds_unique hlim0 tendsto_const_nhds
  -- Meanwhile `∫ H ∂PGauss > 0` because `H ≥ 0` everywhere and `H = 1` on `GoodHit` with `PGauss GoodHit > 0`!
  let GoodHit : Set BSpace := {ω : BSpace | BM ω 1 ∈ E ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box}
  have hGoodHit_meas : MeasurableSet GoodHit := by
    have h1 : MeasurableSet {ω : BSpace | BM ω 1 ∈ E} :=
      (BM_measurable 1) isClosed_E.measurableSet
    have h2 : {ω : BSpace | ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box} =
        ⋃ r : ℕ, ⋂ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1},
          {ω : BSpace | |BM ω (q : ℝ) 0| ≤ 100 - ((r : ℝ) + 1)⁻¹ ∧ |BM ω (q : ℝ) 1| ≤ 100 - ((r : ℝ) + 1)⁻¹} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro h
        have hcont0 : ContinuousOn (fun s => |BM ω s 0|) (Set.Icc 0 1) :=
          continuous_abs.comp_continuousOn ((continuous_apply (ι := Fin 2) (A := fun _ => ℝ) 0).comp_continuousOn
            ((BM_continuousOn ω).mono Set.Icc_subset_Ici_self))
        have hcont1 : ContinuousOn (fun s => |BM ω s 1|) (Set.Icc 0 1) :=
          continuous_abs.comp_continuousOn ((continuous_apply (ι := Fin 2) (A := fun _ => ℝ) 1).comp_continuousOn
            ((BM_continuousOn ω).mono Set.Icc_subset_Ici_self))
        obtain ⟨s₀, hs₀, hmax0⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont0
        obtain ⟨s₁, hs₁, hmax1⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont1
        let gap : ℝ := min (100 - |BM ω s₀ 0|) (100 - |BM ω s₁ 1|)
        have hgap : 0 < gap := lt_min (sub_pos.mpr (h s₀ hs₀).1) (sub_pos.mpr (h s₁ hs₁).2)
        obtain ⟨r, hr⟩ := exists_nat_gt gap⁻¹
        have hr_lt : ((r : ℝ) + 1)⁻¹ < gap := by
          rw [inv_lt_comm₀ (by positivity) hgap]; linarith
        refine ⟨r, fun q => ⟨?_, ?_⟩⟩
        · have hle : |BM ω (q.1 : ℝ) 0| ≤ |BM ω s₀ 0| := hmax0 q.2
          have hgap_le : ((r : ℝ) + 1)⁻¹ < 100 - |BM ω s₀ 0| := lt_of_lt_of_le hr_lt (min_le_left _ _)
          linarith
        · have hle : |BM ω (q.1 : ℝ) 1| ≤ |BM ω s₁ 1| := hmax1 q.2
          have hgap_le : ((r : ℝ) + 1)⁻¹ < 100 - |BM ω s₁ 1| := lt_of_lt_of_le hr_lt (min_le_right _ _)
          linarith
      · rintro ⟨r, hr⟩ s hs
        -- Approximate `s ∈ [0, 1]` by rationals in `[0, 1]`
        have hcont0 : ContinuousWithinAt (fun u => |BM ω u 0|) (Set.Icc 0 1) s :=
          continuous_abs.continuousAt.comp_continuousWithinAt
            ((continuous_apply (ι := Fin 2) (A := fun _ => ℝ) 0).continuousAt.comp_continuousWithinAt
              ((BM_continuousOn ω).mono Set.Icc_subset_Ici_self s hs))
        have hcont1 : ContinuousWithinAt (fun u => |BM ω u 1|) (Set.Icc 0 1) s :=
          continuous_abs.continuousAt.comp_continuousWithinAt
            ((continuous_apply (ι := Fin 2) (A := fun _ => ℝ) 1).continuousAt.comp_continuousWithinAt
              ((BM_continuousOn ω).mono Set.Icc_subset_Ici_self s hs))
        have hle_lim : ∀ (c : Fin 2), |BM ω s c| ≤ 100 - ((r : ℝ) + 1)⁻¹ := by
          intro c
          by_contra hgt; push_neg at hgt
          have hcontc : ContinuousWithinAt (fun u => |BM ω u c|) (Set.Icc 0 1) s := by
            fin_cases c <;> [exact hcont0; exact hcont1]
          have hnhds := hcontc.preimage_mem_nhdsWithin
            (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt)
          rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨η, hη_pos, hη_sub⟩
          let lo := max (0 : ℝ) (s - η / 2)
          let hi := min (1 : ℝ) (s + η / 2)
          have hlohi : lo < hi := lt_min (max_lt zero_lt_one (by linarith [hs.2]))
            (max_lt (by linarith [hs.1]) (by linarith))
          rcases exists_rat_btwn hlohi with ⟨q, hq1, hq2⟩
          have hqI : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 :=
            ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
          have hdist : dist (q : ℝ) s < η := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hq1],
              by linarith [lt_of_lt_of_le hq2 (min_le_right _ _)]⟩
          have hbad : 100 - ((r : ℝ) + 1)⁻¹ < |BM ω (q : ℝ) c| :=
            hη_sub ⟨Metric.mem_ball.mpr hdist, hqI⟩
          have hgood := hr ⟨q, hqI⟩
          fin_cases c
          · change 100 - ((r : ℝ) + 1)⁻¹ < |BM ω (q : ℝ) 0| at hbad; linarith [hgood.1]
          · change 100 - ((r : ℝ) + 1)⁻¹ < |BM ω (q : ℝ) 1| at hbad; linarith [hgood.2]
        have hpos : (0 : ℝ) < ((r : ℝ) + 1)⁻¹ := by positivity
        exact ⟨by linarith [hle_lim 0], by linarith [hle_lim 1]⟩
    have h2_meas : MeasurableSet {ω : BSpace | ∀ s ∈ Set.Icc (0 : ℝ) 1, BM ω s ∈ Box} := by
      rw [h2]
      refine MeasurableSet.iUnion fun r => MeasurableSet.iInter fun q => ?_
      exact ((isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).measurableSet.preimage
          (BM_measurable (q.1 : ℝ))).inter
        ((isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).measurableSet.preimage
          (BM_measurable (q.1 : ℝ)))
    exact h1.inter h2_meas
  have hH_nn : ∀ ω : BSpace, 0 ≤ payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) := fun ω => by
    unfold payoff fPayoff; dsimp only; split_ifs <;> norm_num
  have hpos_int : 0 < ∫ ω, payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) ∂PGauss := by
    have h1 : (PGauss GoodHit).toReal ≤ ∫ ω in GoodHit, payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) ∂PGauss := by
      have heq : Set.EqOn (fun ω => payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t)) (fun _ => (1 : ℝ)) GoodHit :=
        fun ω hω => payoff_eq_one_of_goodHit hω.1 hω.2
      rw [setIntegral_congr_fun hGoodHit_meas heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have h2 : ∫ ω in GoodHit, payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) ∂PGauss ≤
        ∫ ω, payoff Rset fPayoff (fun t => (0 : Point 2) + BM ω t) ∂PGauss :=
      setIntegral_le_integral hH_int (Eventually.of_forall hH_nn)
    have hPG_real : 0 < (PGauss GoodHit).toReal :=
      ENNReal.toReal_pos PGauss_goodHit_pos.ne' (measure_ne_top PGauss _)
    linarith
  linarith

end Mo490216Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490216_c2.main) :=
  Mo490216Proof.main_refuted
