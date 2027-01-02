import OMAStatements.S_oeis_a179525
import Mathlib.Tactic

namespace A179525Proof

open Finset PowerSeries OMA.S_oeis_a179525

private noncomputable def q : PowerSeries ℤ := 1 + X

private lemma uq : u * q = 1 := by
  simpa [u, q, rescale_mk, rescale_X, sub_eq_add_neg] using
    congrArg (rescale (-1 : ℤ)) (mk_one_mul_one_sub_eq_one ℤ)

private lemma uq_pow (k : ℕ) : u ^ k * q ^ k = 1 := by
  rw [← mul_pow, uq, one_pow]

private lemma X_pow_dvd_prod (s : Finset ℕ) (f : ℕ → PowerSeries ℤ) (hf : ∀ k, X ∣ f k) :
    X ^ s.card ∣ ∏ k ∈ s, f k := by
  simpa using prod_dvd_prod_of_dvd (s := s) (fun _ => X) f fun k _ => hf k

private lemma X_dvd_q (k : ℕ) : X ∣ q ^ k - 1 := by
  simpa [q] using sub_one_dvd_pow_sub_one q k

private lemma X_pow_dvd_T0 (n : ℕ) : X ^ n ∣ T0 n := by
  simpa [T0, q] using X_pow_dvd_prod (Icc 1 n) _ X_dvd_q

private noncomputable def P (c n : ℕ) : PowerSeries ℤ := ∏ k ∈ range n, (q ^ (2 * k + c) - 1)

private lemma P_succ (c n : ℕ) : P c (n + 1) = P c n * (q ^ (2 * n + c) - 1) := prod_range_succ ..

private lemma X_pow_dvd_P (c n : ℕ) : X ^ n ∣ P c n := by
  simpa [P] using X_pow_dvd_prod (range n) _ fun k => X_dvd_q (2 * k + c)

private noncomputable def D (n : ℕ) : PowerSeries ℤ := u ^ (n ^ 2) * P 1 n

private noncomputable def U (n : ℕ) : PowerSeries ℤ := ∏ k ∈ Icc 1 n, (1 - u ^ (2 * k))

private noncomputable def Q (M : ℕ) : PowerSeries ℤ := ∑ j ∈ range M, u ^ ((M - j) ^ 2) * P 2 j

private lemma T0_succ (n : ℕ) : T0 (n + 1) = T0 n * (q ^ (n + 1) - 1) :=
  prod_Icc_succ_top (by omega) _

private lemma T0_odd (M : ℕ) : T0 (2 * M + 1) = P 1 (M + 1) * P 2 M := by
  induction M with
  | zero => simp [T0, P, q]
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 from rfl, T0_succ, T0_succ, ih,
      P_succ 1 (M + 1), P_succ 2 M]
    ring

private lemma finite (M : ℕ) :
    ∑ n ∈ range (2 * M + 1), T0 n - ∑ n ∈ range (M + 1), D n = P 1 (M + 1) * Q M := by
  induction M with
  | zero => simp [T0, D, P, Q]
  | succ M ih =>
    have h : Q (M + 1) + P 2 (M + 1) =
        ∑ j ∈ range (M + 1), u ^ ((M - j) ^ 2) * P 2 (j + 1) + u ^ ((M + 1) ^ 2) := by
      have := sum_range_succ' (fun j => u ^ ((M + 1 - j) ^ 2) * P 2 j) (M + 1)
      simpa [sum_range_succ _ (M + 1), Q, show P 2 0 = 1 from rfl] using this
    have h' : ∑ j ∈ range (M + 1), u ^ ((M - j) ^ 2) * P 2 j = Q M + P 2 M := by
      simp [sum_range_succ, Q]
    have hA : q ^ (2 * M + 3) * Q (M + 1) = ∑ j ∈ range (M + 1),
        (u ^ ((M - j) ^ 2) * P 2 (j + 1) + u ^ ((M - j) ^ 2) * P 2 j) := by
      rw [Q, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨d, rfl⟩ := Nat.le.dest (mem_range_succ_iff.mp hj)
      rw [P_succ, show j + d + 1 - j = d + 1 by omega, Nat.add_sub_cancel_left]
      linear_combination (q ^ (2 * j + 2) * u ^ (d ^ 2) * P 2 j) * uq_pow (2 * d + 1)
    rw [sum_add_distrib] at hA
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 from rfl, sum_range_succ, sum_range_succ,
      sum_range_succ D (M + 1), T0_succ (2 * M + 1), T0_odd, D, P_succ 1 (M + 1)]
    linear_combination ih - P 1 (M + 1) * (hA - h + h' + P_succ 2 M)

private lemma coeff_eq (m : ℕ) {f g : PowerSeries ℤ} (h : X ^ (m + 1) ∣ f - g) :
    coeff m f = coeff m g := by
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.mp h m m.lt_succ_self

private lemma trunc (m N : ℕ) (h : m + 1 ≤ N) : coeff m (∑ n ∈ range N, T0 n) = a m := by
  refine coeff_eq m ?_
  rw [← sum_Ico_eq_sub _ h]
  exact dvd_sum fun n hn => (pow_dvd_pow X (mem_Ico.mp hn).1).trans (X_pow_dvd_T0 n)

private lemma sum_D (m : ℕ) : coeff m (∑ n ∈ range (m + 1), D n) = a m := by
  rw [← trunc m (2 * m + 1) (by omega)]
  refine (coeff_eq m ?_).symm
  rw [finite]
  exact (X_pow_dvd_P 1 (m + 1)).mul_right _

private lemma step (m : ℕ) (b z : PowerSeries ℤ) (h : b * z = 1) :
    ∑ n ∈ range (m + 1), (u ^ 2 * z) ^ (n + 1) * U n =
      1 + (1 - b) * ∑ n ∈ range (m + 1), z ^ (n + 1) * U n - z ^ (m + 1) * U (m + 1) := by
  have hU (n) : U (n + 1) = U n * (1 - u ^ (2 * n + 2)) := prod_Icc_succ_top (by omega) _
  induction m with
  | zero =>
    simp [U]
    linear_combination h
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (m + 1), hU (m + 1)]
    linear_combination (z ^ (m + 1) * U (m + 1)) * h

private lemma coeff_sum_T1 (m : ℕ) : coeff m (∑ n ∈ range (m + 1), T1 n) = a m := by
  rw [← sum_D]
  refine coeff_eq m ?_
  let V (k : ℕ) := ∑ n ∈ range (m + 1), (q ^ (2 * k) * u) ^ (n + 1) * U n
  have hX : X ∣ 1 - u := ⟨u, by rw [← uq, q]; ring⟩
  have hU : X ^ (m + 1) ∣ U (m + 1) := by
    simpa [U] using X_pow_dvd_prod (Icc 1 (m + 1)) _
      fun k => hX.trans (one_sub_dvd_one_sub_pow u (2 * k))
  have h (K) : X ^ (m + 1) ∣ V 0 - (∑ n ∈ range K, D n + D K * V K) := by
    induction K with
    | zero => simp [D, P]
    | succ K ih =>
      have s : V K = 1 + (1 - u ^ (2 * K + 1)) * V (K + 1) -
          (q ^ (2 * (K + 1)) * u) ^ (m + 1) * U (m + 1) := by
        have := step m (u ^ (2 * K + 1)) (q ^ (2 * (K + 1)) * u)
          (by linear_combination uq_pow (2 * K + 2))
        rwa [show u ^ 2 * (q ^ (2 * (K + 1)) * u) = q ^ (2 * K) * u by
          linear_combination (q ^ (2 * K) * u) * uq_pow 2] at this
      have hD : D (K + 1) = (1 - u ^ (2 * K + 1)) * D K := by
        rw [D, D, P_succ]
        linear_combination (u ^ (K ^ 2) * P 1 K) * uq_pow (2 * K + 1)
      rw [sum_range_succ, hD]
      convert dvd_sub ih ((hU.mul_left ((q ^ (2 * (K + 1)) * u) ^ (m + 1))).mul_left (D K)) using 1
      linear_combination D K * s
  have e : V 0 = ∑ n ∈ range (m + 1), T1 n := sum_congr rfl fun n _ => by simp [T1, U]
  have t := dvd_add (h (m + 1)) (((X_pow_dvd_P 1 (m + 1)).mul_left (u ^ ((m + 1) ^ 2))).mul_right
    (V (m + 1)))
  rwa [← sub_sub, D, sub_add_cancel, e] at t

private lemma coeff_sum_T2 (m : ℕ) : coeff m (∑ n ∈ range (m + 1), T2 n) = a m := by
  have h (N) : ∑ n ∈ range N, T2 n = ∑ n ∈ range (2 * N), T0 n := by
    induction N with
    | zero => rfl
    | succ N ih =>
      have e : T0 (2 * N) = ∏ k ∈ Icc 1 (2 * N), (1 - q ^ k) := by
        rw [show T0 (2 * N) = ∏ k ∈ Icc 1 (2 * N), -(1 - q ^ k) by simp [T0, q], prod_neg]
        simp [pow_mul]
      rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc, T0_succ,
        show T2 N = q ^ (2 * N + 1) * ∏ k ∈ Icc 1 (2 * N), (1 - q ^ k) from rfl, e]
      ring
  rw [h]
  exact trunc m _ (by omega)

end A179525Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179525.main := by
  intro m
  exact ⟨A179525Proof.coeff_sum_T1 m, A179525Proof.coeff_sum_T2 m⟩
