import OMAReductions.R_oeis_a083561_R2_H2_R1_H1_R1
import Mathlib

/-! The map to a large prime divisor and its bounded cofactor is injective. -/

open Filter Finset

open scoped Classical in
theorem bigDivisors (B : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ((∑ k ∈ range m, if ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ 3*k+2 ≤ B*d
        then 1 else 0 : ℕ) : ℝ) ≤ r * m + C := by
  classical
  let E := fun k : ℕ => ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ 3*k+2 ≤ B*d
  have count (m : ℕ) :
      ((range m).filter E).card ≤ (3*m).primeCounting * (B+1) := by
    let S := (range m).filter E
    have he : ∀ k ∈ S, ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ 3*k+2 ≤ B*d :=
      fun _ hk => (mem_filter.mp hk).2
    choose! d hd hdiv hle using he
    have hx (k : ℕ) (hk : k ∈ S) : d k * ((3*k+2)/d k) = 3*k+2 :=
      Nat.mul_div_cancel' (hdiv k hk)
    rw [← Nat.primesLE_card_eq_primeCounting, ← card_range (B+1), ← card_product]
    refine card_le_card_of_injOn (fun k => (d k, (3*k+2)/d k)) ?_ ?_
    · intro k hk
      have hk' := mem_range.mp (mem_filter.mp hk).1
      have hu := Nat.le_of_dvd (by omega : 0 < 3*k+2) (hdiv k hk)
      refine mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨by change d k ≤ 3*m; omega,hd k hk⟩, mem_range.mpr ?_⟩
      apply Nat.lt_succ_of_le
      apply Nat.le_of_mul_le_mul_left _ (hd k hk).pos
      rw [hx k hk, mul_comm (d k) B]
      exact hle k hk
    · intro i hi j hj heq
      have hh : d i = d j ∧ (3*i+2)/d i = (3*j+2)/d j := Prod.mk.inj heq
      have eq := hx i hi
      rw [hh.2, hh.1, hx j hj] at eq
      omega
  obtain ⟨A,hA⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  obtain ⟨D,hD⟩ := eventually_atTop.1
    (Real.tendsto_log_atTop.eventually (eventually_gt_atTop
      (3 * (Real.log 4 + 1) * ((B:ℝ)+1) / r)))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max A D) 2)
  refine ⟨N, by positivity, fun m => ?_⟩
  rw [sum_boole, Nat.cast_id]
  change (((range m).filter E).card : ℝ) ≤ _
  by_cases h : m ≤ N
  · have hc := card_le_card (filter_subset E (range m))
    rw [card_range] at hc
    have hc' : (((range m).filter E).card : ℝ) ≤ N := by exact_mod_cast hc.trans h
    exact hc'.trans (le_add_of_nonneg_left (by positivity))
  have hmn : (N:ℝ) ≤ (↑(3*m:ℕ) : ℝ) := by exact_mod_cast (show N ≤ 3*m by omega)
  have hi := hN.trans_le hmn
  have hw := hA _ ((le_max_left _ _).trans ((le_max_left _ _).trans hi.le))
  have hl := hD _ ((le_max_right _ _).trans ((le_max_left _ _).trans hi.le))
  have lp : 0 < Real.log (↑(3*m:ℕ):ℝ) := Real.log_pos (by linarith [(le_max_right _ _).trans hi.le])
  rw [Nat.floor_natCast] at hw
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hc : (((range m).filter E).card : ℝ) ≤ (3*m:ℕ).primeCounting * ((B:ℝ)+1) := by
    exact_mod_cast count m
  refine hc.trans ((mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (B:ℝ)+1)).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ lp]
  have step := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).mp hl).le (Nat.cast_nonneg (α:=ℝ) m)
  push_cast at *
  linarith only [step]

theorem OMA.solution : OMA.R_oeis_a083561_R2_H2_R1_H1_R1.H2 := bigDivisors
