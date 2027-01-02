import OMAStatements.S_oeis_a330569
import Mathlib

namespace OMA
open Finset OMA.S_oeis_a330569

def g_R (N j : ℕ) : ZMod 2 := ∑ t ∈ range N, (gasket t j).1
def g_D (N n : ℕ) : ZMod 2 := ∑ t ∈ range N, ∑ u ∈ range n, (gasket t u).2

theorem g_two (f : ℕ → ZMod 2) (N : ℕ) :
    ∑ t ∈ range (2 * N), f t = ∑ t ∈ range N, (f (2 * t) + f (2 * t + 1)) := by
  induction N <;> simp [*, Nat.mul_succ, sum_range_succ, add_assoc]

theorem g_v_even (a j : ℕ) : (gasket (2 * a) j).1 = (gasket a (j / 2)).1 := by
  rw [gasket]
  split
  · rw [gasket, if_pos (by omega)]
  · simp

theorem g_h_even (i b : ℕ) : (gasket i (2 * b)).2 = (gasket (i / 2) b).2 := by
  rw [gasket]
  split
  · rw [gasket, if_pos (by omega)]
  · simp

theorem g_h_row0 : ∀ i, (gasket i 0).2 = 1
  | 0 => by rw [gasket]; rfl
  | i + 1 => (g_h_even _ 0).trans (g_h_row0 _)

theorem g_v_odd (a j : ℕ) : (gasket (2 * a + 1) j).1 = ∑ u ∈ range (j / 2 + 1), (gasket a u).2 := by
  rw [gasket, if_neg (by omega), sum_range_succ]
  simp [Nat.mul_add_div]
  split_ifs
  · rw [g_v_odd a (j - 2)]; congr 2; omega
  · rw [show j / 2 = 0 by omega, sum_range_zero]
termination_by j

theorem g_v_row (i j : ℕ) (hj : j / 2 = 0) : (gasket i j).1 = 1 := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [g_v_even, hj]
    obtain rfl | h := Nat.eq_zero_or_pos a
    · rw [gasket]; rfl
    · exact g_v_row a 0 rfl
  · simp [g_v_odd, hj, g_h_row0]
termination_by i

theorem g_h_odd (b i : ℕ) : (gasket i (2 * b + 1)).2 = ∑ t ∈ range (i + 1), (gasket t (2 * b + 1)).1 := by
  induction i with
  | zero => rw [sum_range_one, gasket]; simp
  | succ n ih => rw [sum_range_succ, ← ih, gasket]; simp [Nat.add_mod]

theorem g_R_double (N j : ℕ) : g_R (2 * N) j = g_R N (j / 2) + g_D N (j / 2 + 1) := by
  simp only [g_R, g_D, g_two, g_v_even, g_v_odd, sum_add_distrib]

theorem g_D_double (N n : ℕ) : g_D (2 * N) n = ∑ b ∈ range (n / 2 + 1), g_D N b := by
  have h0 (b) : ∑ t ∈ range (2 * N), (gasket t (2 * b)).2 = 0 := by
    simp [g_two, g_h_even, Nat.mul_add_div, CharTwo.add_self_eq_zero]
  have h1 (b) : ∑ t ∈ range (2 * N), (gasket t (2 * b + 1)).2 = g_D N (b + 1) := by
    rw [g_two]
    refine sum_congr rfl fun t _ => ?_
    rw [g_h_odd _ (2 * t + 1), sum_range_succ, ← g_h_odd, CharTwo.add_cancel_left]
    simp [g_v_odd, Nat.mul_add_div]
  rw [sum_range_succ', show g_D N 0 = 0 by simp [g_D], add_zero, g_D, sum_comm]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    simp [g_two _ m, sum_range_succ, h0, h1, Nat.mul_add_div]

theorem g_D_pow (q : ℕ) (hq : Odd q) (a : ℕ) :
    ∀ n ≤ 2 ^ a, g_D (2 ^ a * q) n = if n = 2 ^ a then 1 else 0 := by
  induction a with
  | zero =>
    intro n hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp [g_D, g_h_row0, hq.natCast_zmod_two]
  | succ a ih =>
    intro n hn
    have := pow_succ 2 a
    rw [pow_succ', mul_assoc, g_D_double,
      sum_congr rfl fun b hb => ih b (by simp at hb; omega), sum_ite_eq']
    exact if_congr (by simp; omega) rfl rfl

theorem g_R_pow (q : ℕ) (hq : Odd q) (k : ℕ) :
    ∀ j, j / 2 * 2 ≤ 2 ^ k → g_R (2 ^ (k + 1) * q) j = if j / 2 * 2 = 2 ^ k then 1 else 0 := by
  induction k with
  | zero =>
    intro j hj
    rw [pow_one, g_R_double, show j / 2 = 0 by omega]
    simp [g_R, g_D, g_v_row, g_h_row0, CharTwo.add_self_eq_zero]
  | succ k ih =>
    intro j hj
    have := pow_succ 2 k
    have := @Nat.one_le_two_pow k
    have : 2 ^ k % 2 = 0 ∨ 2 ^ k = 1 := by cases k <;> simp [pow_succ]
    rw [pow_succ', mul_assoc, g_R_double, ih _ (by omega), g_D_pow q hq _ _ (by omega)]
    split_ifs <;> first | rfl | omega

theorem g_bottom (q : ℕ) (hq : Odd q) (k : ℕ) :
    IsBottomHeight (2 ^ k * q) (heightForValuation k) := by
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ := hq
    simp only [IsBottomHeight, heightForValuation, pow_zero, one_mul, Nat.add_sub_cancel]
    refine ⟨Nat.one_pos, g_h_row0 _, (g_h_odd 0 _).trans ?_, fun j _ _ => by omega,
      fun j hj => ⟨g_v_row _ _ (by omega), g_v_row _ _ (by omega)⟩⟩
    simp [g_v_row, CharTwo.two_eq_zero]
  | succ k ih =>
    obtain ⟨-, -, htop, hmid, hv⟩ := ih
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero (pow_ne_zero k two_ne_zero) hq.pos.ne')
    have hn : 2 ^ (k + 1) * q = 2 * m + 1 + 1 := by rw [pow_succ', mul_assoc, hm, Nat.mul_succ]
    simp only [hm, Nat.add_sub_cancel] at htop hmid hv
    have e : (2 * m + 1) / 2 = m := by omega
    have hlt (j) (hj : j ≤ 2 ^ k) : j / 2 < heightForValuation k := by
      cases k <;> simp [heightForValuation, pow_succ] at * <;> omega
    have hH (b) (hb : 2 * b ≤ 2 ^ k) :
        (gasket (2 * m + 1) (2 * b + 1)).2 = if 2 * b = 2 ^ k then 1 else 0 := by
      have e' : (2 * b + 1) / 2 * 2 = 2 * b := by omega
      rw [g_h_odd, ← hn]
      exact (g_R_pow q hq k (2 * b + 1) (by omega)).trans (by rw [e'])
    simp only [IsBottomHeight, heightForValuation, hn, Nat.add_sub_cancel]
    refine ⟨Nat.succ_pos _, g_h_row0 _, ?_, fun j h0 hj => ?_, fun j hj => ?_⟩
    · obtain _ | k := k
      · exact (g_h_even _ 1).trans (by rwa [e])
      · rw [pow_succ'] at hH ⊢
        exact (hH _ le_rfl).trans (if_pos rfl)
    · obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' j
      · rw [g_h_even, e]
        exact hmid l (by omega) (by have := hlt (2 * l) (by omega); omega)
      · rw [hH l (by omega), if_neg (by omega)]
    · have := hlt j (by omega)
      refine ⟨?_, (g_v_even (m + 1) j).trans (hv _ this).2⟩
      rw [g_v_odd]
      exact (sum_eq_single 0 (fun u hu h => hmid u (Nat.pos_of_ne_zero h) (by simp at hu; omega))
        (by simp)).trans (g_h_row0 _)

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a330569.main := by
  intro n hn
  obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  simpa [Nat.factorization_mul, hq.pos.ne', Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat,
    Nat.prime_two.factorization_self] using OMA.g_bottom q hq e
