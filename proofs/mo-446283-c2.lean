import OMAStatements.S_mo_446283_c2
import Mathlib

namespace W4g446283
open OMA.S_mo_446283_c2

theorem cost_eq (a b : ℕ) : cost a b = if a = 0 ∨ b = 0 ∨ a = b then 0 else
    if b < a then cost (a - b) b + 1 else cost a (b - a) + 1 := by
  rw [cost]

theorem symm_cost : ∀ s a b, a + b = s → 0 < a → 0 < b → cost a b = cost b a := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs ha hb
    rw [cost_eq a b, cost_eq b a]
    by_cases he : a = b
    · subst he; rfl
    rcases lt_or_gt_of_ne he with h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h,
        ih _ (by omega) a (b - a) rfl ha (by omega)]
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega),
        ih _ (by omega) (a - b) b rfl (by omega) hb]

theorem cost_add (a r : ℕ) (ha : 0 < a) (hr : 0 < r) : ∀ q, cost a (q * a + r) = q + cost a r := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [cost_eq, if_neg (by
      rintro (h | h | h)
      · omega
      · have : 0 < (q + 1) * a + r := by omega
        omega
      · nlinarith), if_neg (by nlinarith), show (q + 1) * a + r - a = q * a + r by
        rw [add_mul, one_mul]; omega, ih]
    ring

theorem cost_mul (a : ℕ) (ha : 0 < a) : ∀ q, cost a (q * a + a) = q := by
  intro q
  induction q with
  | zero => simp [cost_eq]
  | succ q ih =>
    rw [cost_eq, if_neg (by
      rintro (h | h | h)
      · omega
      · nlinarith
      · nlinarith), if_neg (by nlinarith), show (q + 1) * a + a - a = q * a + a by
        rw [add_mul, one_mul]; omega, ih]

theorem step (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (ih : b % a ≠ 0 → cost (b % a) a + 1 = qsum (b % a) a) :
    cost a b + 1 = b / a + qsum (b % a) a := by
  have hd := Nat.div_add_mod b a
  by_cases hr : b % a = 0
  · rw [hr, qsum]
    simp only [true_or, if_true, add_zero]
    have hq : 1 ≤ b / a := (Nat.one_le_div_iff ha).2 hab
    have : b = (b / a - 1) * a + a := by
      rw [hr, add_zero] at hd
      have e : (b / a - 1) * a + a = (b / a) * a := by
        rw [Nat.sub_mul, one_mul]; have := Nat.mul_le_mul_right a hq; rw [one_mul] at this; omega
      rw [e, mul_comm]; exact hd.symm
    rw [this, cost_mul a ha]
    rw [← this]; omega
  · have : b = (b / a) * a + b % a := by rw [mul_comm]; exact hd.symm
    rw [this, cost_add a _ ha (Nat.pos_of_ne_zero hr),
      symm_cost _ a (b % a) rfl ha (Nat.pos_of_ne_zero hr), add_assoc, ih hr, ← this]

theorem ident : ∀ s a b, a + b = s → 0 < a → 0 < b → cost a b + 1 = qsum a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs ha hb
    rw [qsum, if_neg (by omega)]
    split_ifs with h
    · refine step a b ha h fun hr => ih _ ?_ _ _ rfl (Nat.pos_of_ne_zero hr) ha
      have := Nat.mod_lt b ha; omega
    · rw [symm_cost _ a b rfl ha hb]
      refine step b a hb (by omega) fun hr => ih _ ?_ _ _ rfl (Nat.pos_of_ne_zero hr) hb
      have := Nat.mod_lt a hb; omega

theorem low (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) : (b : ℝ) / a - 2 ≤ cost a b := by
  have h1 := ident _ a b rfl ha (by omega)
  rw [qsum, if_neg (by omega), if_pos hab] at h1
  have h2 : b / a ≤ cost a b + 1 := by omega
  have hd := Nat.div_add_mod b a
  have hm := Nat.mod_lt b ha
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h3 : (b : ℝ) < a * ((b / a : ℕ) + 1) := by
    have : b < a * (b / a + 1) := by rw [mul_add, mul_one]; omega
    exact_mod_cast this
  have h4 : ((b / a : ℕ) : ℝ) ≤ cost a b + 1 := by exact_mod_cast h2
  rw [div_sub' ha'.ne', div_le_iff₀ ha']
  nlinarith

theorem low2 (n a : ℕ) (h1 : 1 ≤ a) (h2 : a < n) :
    (n : ℝ) / a + n / (n - a : ℕ) - 5 ≤ cost a (n - a) := by
  have hn : ((n - a : ℕ) : ℝ) = n - a := by push_cast [h2.le]; ring
  have ha : (0 : ℝ) < a := by exact_mod_cast h1
  have hb : (0 : ℝ) < n - a := by have : (a : ℝ) < n := by exact_mod_cast h2
                                  linarith
  rw [hn]
  rcases le_total a (n - a) with h | h
  · have := low a (n - a) h1 h
    rw [hn] at this
    have e : (n : ℝ) / (n - a) ≤ 2 := by
      have : (a : ℝ) ≤ n - a := by rw [← hn]; exact_mod_cast h
      rw [div_le_iff₀ hb]; linarith
    have e2 : ((n : ℝ) - a) / a = n / a - 1 := by field_simp
    linarith
  · have := low (n - a) a (by omega) h
    rw [← symm_cost _ a (n - a) rfl (by omega) (by omega), hn] at this
    have e : (n : ℝ) / a ≤ 2 := by
      have : (n : ℝ) - a ≤ a := by rw [← hn]; exact_mod_cast h
      rw [div_le_iff₀ ha]; linarith
    have e2 : (a : ℝ) / (n - a) = n / (n - a) - 1 := by field_simp; ring
    linarith

theorem prime_bound (n : ℕ) (hp : n.Prime) (h3 : 3 ≤ n) : 2 * Real.log n - 5 ≤ mean n := by
  have hc : choices n = Finset.Ico 1 n := by
    apply Finset.filter_true_of_mem
    intro a ha
    rw [Finset.mem_Ico] at ha
    rw [Nat.coprime_sub_self_right ha.2.le]
    exact (Nat.coprime_of_lt_prime (by omega) ha.2 hp).symm
  unfold mean
  rw [hc, Nat.card_Ico]
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hH : ∑ a ∈ Finset.Ico 1 n, (1 / (a : ℝ)) = (harmonic (n - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    rw [show Finset.Icc 1 (n - 1) = Finset.Ico 1 n by ext; simp; omega]
    simp
  have hR : ∑ a ∈ Finset.Ico 1 n, (1 / ((n - a : ℕ) : ℝ)) = ∑ a ∈ Finset.Ico 1 n, (1 / (a : ℝ)) := by
    apply Finset.sum_nbij' (fun a => n - a) (fun a => n - a)
    · intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe] at ha; omega
    · intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe] at ha; omega
    · intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe] at ha
      congr 2
  have hsum : ∑ a ∈ Finset.Ico 1 n, ((n : ℝ) / a + n / (n - a : ℕ) - 5) ≤
      ∑ a ∈ Finset.Ico 1 n, (cost a (n - a) : ℝ) :=
    Finset.sum_le_sum fun a ha => by
      rw [Finset.mem_Ico] at ha; exact low2 n a ha.1 ha.2
  have hval : ∑ a ∈ Finset.Ico 1 n, ((n : ℝ) / a + n / (n - a : ℕ) - 5) =
      2 * n * (harmonic (n - 1) : ℝ) - 5 * ((n - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico]
    have e1 : ∑ a ∈ Finset.Ico 1 n, (n : ℝ) / a = n * ∑ a ∈ Finset.Ico 1 n, (1 / (a : ℝ)) := by
      rw [Finset.mul_sum]; simp [div_eq_mul_inv]
    have e2 : ∑ a ∈ Finset.Ico 1 n, (n : ℝ) / (n - a : ℕ) =
        n * ∑ a ∈ Finset.Ico 1 n, (1 / ((n - a : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; simp [div_eq_mul_inv]
    rw [e1, e2, hR, hH, nsmul_eq_mul]; ring
  have hlog : Real.log n ≤ (harmonic (n - 1) : ℝ) := by
    have := log_add_one_le_harmonic (n - 1)
    rwa [show ((n - 1 + 1 : ℕ) : ℝ) = n by rw [Nat.sub_add_cancel (by omega)]] at this
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hnn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  rw [le_div_iff₀ hn1]
  have : (2 * Real.log n - 5) * ((n - 1 : ℕ) : ℝ) ≤ 2 * n * (harmonic (n - 1) : ℝ) - 5 * ((n - 1 : ℕ) : ℝ) := by
    nlinarith
  linarith

end W4g446283

open W4g446283 in
theorem OMA.solution : type_of% @OMA.S_mo_446283_c2.main :=
  ⟨fun a b ha hb => ident _ a b rfl ha hb, fun a b ha hb => symm_cost _ a b rfl ha hb, prime_bound⟩
