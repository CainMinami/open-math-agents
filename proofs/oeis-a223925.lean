import OMAStatements.S_oeis_a223925
import Mathlib

namespace A223925Aux
open OMA.S_oeis_a223925 Finset ZMod PowerSeries

def H (a : ZMod 4) (n k : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℤ) * (χ₄ (j + a) * eulerZigzag (n - j))

lemma step (a : ZMod 4) (n k : ℕ) : H a (n + 1) (k + 1) = H a (n + 1) k + H (a + 1) n k := by
  unfold H
  rw [sum_choose_succ_mul (fun j _ => χ₄ (j + a) * (eulerZigzag (n + 1 - j) : ℤ))]
  simp [add_comm, add_left_comm]

lemma shift (x : ZMod 4) : χ₄ (x + 2) = -χ₄ x := by
  revert x
  decide

lemma H2 (n k : ℕ) : H 2 n k = -H 0 n k := by
  simp only [H, shift, add_zero, neg_mul, mul_neg, sum_neg_distrib]

lemma main : ∀ n k, k ≤ n → (entringer (n + 1) k : ℤ) = H 0 (n + 1) k ∧
    (entringer (n + 1) (n + 1 - k) : ℤ) = H 1 (n + 1) k
  | n, 0, _ => by simp [entringer, H, eulerZigzag]
  | n + 1, k + 1, h => by
      have a := main (n + 1) k (by omega)
      have b := main n k (by omega)
      have c := entringer.eq_4 (n + 1) k
      have d := entringer.eq_4 (n + 1) (n + 1 - k)
      rw [Nat.sub_sub_self (by omega : k ≤ n + 1), ← Nat.succ_sub (by omega : k ≤ n + 1)] at d
      simp only [Nat.succ_eq_add_one] at c d
      rw [step, step, zero_add, one_add_one_eq_two, H2, Nat.add_sub_add_right]
      omega

lemma h_step (m : ℕ) : H 1 (m + 3) (m + 3) = -H 1 (m + 1) (m + 1) := by
  have a := (main (m + 2) (m + 2) le_rfl).2
  have b := (main (m + 1) (m + 1) le_rfl).1
  have c : entringer (m + 2 + 1) (m + 2 + 1 - (m + 2)) = entringer (m + 1 + 1) (m + 1) := by
    simp [entringer]
  rw [step, one_add_one_eq_two, H2, step 0, zero_add]
  omega

lemma diag : ∀ p, H 1 (2 * p + 1) (2 * p + 1) = (-1) ^ p
  | 0 => by simp [H, sum_range_succ, eulerZigzag, entringer]; decide
  | p + 1 => by
    rw [pow_succ, ← diag p, mul_neg_one]
    exact h_step (2 * p)

def e (f : ℕ → ℤ) : ℚ⟦X⟧ := mk fun n => f n / n.factorial

lemma e_mul (f g : ℕ → ℤ) :
    e f * e g = e fun n => ∑ i ∈ range (n + 1), n.choose i * f i * g (n - i) := by
  ext n
  simp only [e, coeff_mul, coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Int.cast_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  push_cast
  rw [Nat.cast_choose ℚ (mem_range_succ_iff.mp hi)]
  field_simp

lemma d_e (f : ℕ → ℤ) : d⁄dX ℚ (e f) = e fun n => f (n + 1) := by
  ext n
  simp [e, coeff_derivative, Nat.factorial_succ]
  field_simp

def cs : ℚ⟦X⟧ := e fun n => χ₄ (n + 1)
def sn : ℚ⟦X⟧ := e fun n => χ₄ n

lemma d_sn : d⁄dX ℚ sn = cs := by
  simp [sn, cs, d_e]

lemma d_cs : d⁄dX ℚ cs = -sn := by
  rw [cs, d_e]
  ext
  simp only [sn, e, coeff_mk, map_neg, Nat.cast_add_one, add_assoc, one_add_one_eq_two,
    shift, Int.cast_neg, neg_div]

def t (n : ℕ) : ℤ := if n % 2 = 1 then eulerZigzag n else 0

lemma cs_tau : cs * e t = sn := by
  rw [cs, sn, e_mul]
  congr 1
  funext n
  have key : ∀ i ∈ range (n + 1), (n.choose i : ℤ) * χ₄ (i + 1) * t (n - i)
      = if n % 2 = 1 then (n.choose i : ℤ) * (χ₄ (i + 1) * eulerZigzag (n - i)) else 0 := by
    intro i hi
    rw [mem_range] at hi
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [t, show (n - i) % 2 = n % 2 by omega]
      split_ifs <;> ring
    · rw [← Nat.cast_add_one, χ₄_nat_eq_if_mod_four, if_pos (by omega)]
      simp
  rw [sum_congr rfl key]
  split_ifs with h
  · have := diag (n / 2)
    rw [show 2 * (n / 2) + 1 = n by omega] at this
    rw [χ₄_eq_neg_one_pow h]
    exact this
  · rw [χ₄_nat_eq_if_mod_four, if_pos (by omega)]
    simp

lemma tau_ode : d⁄dX ℚ (e t) = 1 + e t ^ 2 := by
  have h := congrArg (d⁄dX ℚ) cs_tau
  rw [Derivation.leibniz, d_cs, d_sn] at h
  simp only [smul_eq_mul] at h
  have hc : cs ≠ 0 := fun h => by simpa [cs, e] using congrArg (coeff 0) h
  apply mul_left_cancel₀ hc
  linear_combination h - e t * cs_tau

def F (m : ℕ) : ℤ := (m + 1) * t m

lemma Q (m : ℕ) : (2 : ℤ) ^ m ∣ F m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd m with hm | ⟨n, rfl⟩
    · simp [F, t, Nat.even_iff.mp hm]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, t, eulerZigzag]
    have h := congrArg (coeff (2 * n)) tau_ode
    rw [d_e, pow_two, e_mul, map_add, coeff_one, if_neg (by omega), zero_add] at h
    simp only [e, coeff_mk] at h
    rw [div_left_inj' (by positivity), Int.cast_inj] at h
    have sym : ∑ i ∈ range (2 * n + 1), ((2 * n + 1).choose i : ℤ) * (F i * F (2 * n - i))
        = ∑ i ∈ range (2 * n + 1), ((2 * n + 1).choose (i + 1) : ℤ) * (F i * F (2 * n - i)) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega),
        ← Nat.choose_symm (by omega : 2 * n - i ≤ 2 * n + 1),
        show 2 * n + 1 - (2 * n - i) = i + 1 by omega]
      ring
    have key : ∀ i ∈ range (2 * n + 1),
        (2 * n + 1) * (2 * n + 2) * (((2 * n).choose i : ℤ) * t i * t (2 * n - i))
        = ((2 * n + 1).choose i : ℤ) * (F i * F (2 * n - i))
          + ((2 * n + 1).choose (i + 1) : ℤ) * (F i * F (2 * n - i)) := by
      intro i hi
      rw [mem_range] at hi
      have h1 := Nat.add_one_mul_choose_eq (2 * n + 1) i
      have h2 := Nat.choose_mul_succ_eq (2 * n) i
      rw [Nat.choose_succ_succ'] at h1
      rw [show 2 * n + 1 - i = 2 * n - i + 1 by omega] at h2
      zify at h1 h2
      unfold F
      linear_combination t i * t (2 * n - i) *
        ((2 * n + 2) * h2 + (((2 * n - i : ℕ) : ℤ) + 1) * h1)
    have hc : IsCoprime (2 : ℤ) (2 * n + 1) := ⟨-n, 1, by ring⟩
    have D : (2 : ℤ) ^ (2 * n + 1) ∣ (2 * n + 1) * ((2 * n + 2) * t (2 * n + 1)) := by
      rw [← mul_assoc, h, mul_sum, sum_congr rfl key, sum_add_distrib, sym, ← two_mul, pow_succ']
      refine mul_dvd_mul_left 2 (dvd_sum fun i hi => Dvd.dvd.mul_left ?_ _)
      rw [mem_range] at hi
      rw [← pow_mul_pow_sub (2 : ℤ) (by omega : i ≤ 2 * n)]
      exact mul_dvd_mul (ih i (by omega)) (ih (2 * n - i) (by omega))
    exact_mod_cast hc.pow_left.dvd_of_dvd_mul_left D

lemma par : ∀ n k, k ≤ n + 1 →
    (entringer (n + 1) k % 2 = 1 ↔ n % 2 = 0 ∧ k = 1 ∨ n % 2 = 1 ∧ n ≤ k)
  | 0, k, h => by interval_cases k <;> simp [entringer]
  | n + 1, 0, _ => by simp [entringer]
  | n + 1, k + 1, h => by
      have := par (n + 1) k (by omega)
      have := par n (n + 1 - k) (by omega)
      rw [entringer.eq_4]
      omega

end A223925Aux

open A223925Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a223925.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine Nat.dvd_div_of_mul_dvd ((Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    ?_).symm.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) ?_)
  · have h := (par (2 * m + 1) _ le_rfl).2 (by omega)
    rw [← Nat.odd_iff, ← Nat.coprime_two_left] at h
    exact (h.pow_left 2).pow_left _
  · have h := Q (2 * m + 1)
    rw [F, t, if_pos (by omega)] at h
    norm_cast at h
    rw [show 4 ^ (m + 1) = 2 * 2 ^ (2 * m + 1) by rw [pow_succ 2, pow_mul, pow_succ]; ring,
      mul_assoc]
    exact mul_dvd_mul_left 2 h
