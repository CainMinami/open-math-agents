import OMAReductions.R_oeis_a379153_R2_H2_R1
import Mathlib

open Filter Topology Finset

private theorem row_bound {l : ℕ} (f : Fin (l+1) → ℝ) (b : ℕ) :
    (b : ℝ)^2 * (∑ j, f j)^2 ≤ ((l : ℝ)+1) *
      ∑ j : Fin (l+1), (∑ i : Fin b, f (j + Fin.ofNat (l+1) i.val))^2 := by
  let F := fun j : Fin (l+1) => ∑ i : Fin b, f (j + Fin.ofNat (l+1) i.val)
  have h (i : Fin b) : (∑ j, f (j + Fin.ofNat (l+1) i.val)) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.addRight (Fin.ofNat (l+1) i.val)) f
  have hs : (∑ j, F j) = (b : ℝ) * ∑ j, f j := by
    unfold F
    rw [sum_comm]
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_pow, ← hs]
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (l+1) => (1 : ℝ)) F

private theorem expand_row {l b : ℕ} (f : Fin (l+1) → Fin b → ℝ) :
    (∑ j, (∑ i, f j i)^2) = ∑ i, ∑ k, ∑ j, f j i * f j k := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem OMA.solution : OMA.R_oeis_a379153_R2_H2_R1.H2 := by
  intro N w len bound corr
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hb⟩ := exists_nat_gt (110 / ε)
  have bp : 0 < (b : ℝ) := lt_trans (by positivity) hb
  let W := fun (n : ℕ) (j : Fin (N n+1)) (i : Fin b) =>
    w n (j + Fin.ofNat (N n+1) i.val)
  let C := fun (i k : Fin b) (m : ℕ) =>
    ∑ n ∈ Icc 1 m, ∑ j, W n j i * W n j k
  have diag (i : Fin b) (m : ℕ) : C i i m ≤ 10 * (m : ℝ)^2 := by
    calc
      C i i m ≤ ∑ _n ∈ Icc 1 m, 10 * (m : ℝ) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨h1,h2⟩ := mem_Icc.mp hn
        calc
          _ ≤ ∑ _j : Fin (N n+1), (1 : ℝ) := by
            apply sum_le_sum
            intro j _
            rw [← sq]
            exact bound n h1 _
          _ = (N n : ℝ) + 1 := by simp
          _ ≤ 10 * n := len n h1
          _ ≤ 10 * m := by gcongr
      _ = _ := by simp [Nat.card_Icc]; ring
  have ev : ∀ᶠ m : ℕ in atTop, ∀ i k : Fin b,
      C i k m ≤ (if i=k then 10 * (m : ℝ)^2 else 0) + (m : ℝ)^2 / b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases h : i = k
    · subst k
      exact Eventually.of_forall fun m => by
        rw [if_pos rfl]
        exact (diag i m).trans (le_add_of_nonneg_right (by positivity))
    have H : Tendsto (fun m : ℕ => C i k m / (m : ℝ)^2) atTop (𝓝 0) :=
      corr i.val k.val (fun e => h (Fin.ext e))
    filter_upwards [H.eventually (gt_mem_nhds (show (0:ℝ) < 1 / b by positivity)),
      eventually_gt_atTop (0:ℕ)] with m hm hm0
    rw [if_neg h, zero_add]
    have ht : C i k m < 1 / (b : ℝ) * (m : ℝ)^2 :=
      (div_lt_iff₀ (by positivity : 0 < (m : ℝ)^2)).mp hm
    exact ht.le.trans_eq (by ring)
  filter_upwards [ev, eventually_gt_atTop (0:ℕ)] with m hm hm0
  let E := fun n => ∑ j, (∑ i, W n j i)^2
  have hE : ∑ n ∈ Icc 1 m, E n ≤ 11 * (b : ℝ) * (m : ℝ)^2 := by
    calc
      _ = ∑ i, ∑ k, C i k m := by
        unfold E C
        simp_rw [expand_row]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ _i : Fin b, 11 * (m : ℝ)^2 := by
        apply sum_le_sum
        intro i _
        refine (sum_le_sum (s := univ) (fun k _ => hm i k)).trans_eq ?_
        rw [sum_add_distrib, sum_ite_eq]
        simp only [mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      _ = _ := by simp; ring
  let A := ∑ n ∈ Icc 1 m, (∑ j, w n j)^2
  have final : (b : ℝ)^2 * A ≤ 110 * b * (m : ℝ)^3 := by
    calc
      _ ≤ 10 * (m : ℝ) * ∑ n ∈ Icc 1 m, E n := by
        unfold A
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro n hn
        obtain ⟨lo, hi⟩ := mem_Icc.mp hn
        have ln : (N n : ℝ) + 1 ≤ 10 * m := (len n lo).trans (by gcongr)
        exact (row_bound (w n) b).trans (mul_le_mul_of_nonneg_right ln
          (sum_nonneg (fun _ _ => sq_nonneg _)))
      _ ≤ 10 * (m : ℝ) * (11 * b * (m : ℝ)^2) := by gcongr
      _ = _ := by ring
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  change dist (A / (m : ℝ)^3) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by positivity : 0 < (m : ℝ)^3)).mpr
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (b : ℝ))
  refine final.trans_lt ?_
  have hεb := (div_lt_iff₀ hε).mp hb
  calc
    _ < ((b : ℝ) * ε) * b * (m : ℝ)^3 := by gcongr
    _ = _ := by ring
