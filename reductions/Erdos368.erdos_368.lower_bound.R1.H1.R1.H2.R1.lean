import OMAReductions.R_Erdos368_erdos_368_lower_bound_R1_H1_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/368
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5307763e84c8c278db9027087173f66ae1f9c5ce/reductions/Erdos368.erdos_368.lower_bound.R1.H1.R1.lean
/-
An integer criterion for the repeated-prime term of @Alewawa.

Under the prime cutoff (m+1)², the square root of every square
divisor on either side must be at most exponential in m. These two
bounds have no radical, logarithm or eventual qualifier. We prove
the converse as well, absorbing all finite exceptions into C.
-/

namespace OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R1_H2_R1
open Filter Erdos368 UniqueFactorizationMonoid

/-- Squares in the lower neighbour. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n m b : ℕ, 1 ≤ n → 1 ≤ m → F n < (m+1)^2 →
    b^2 ∣ n → b ≤ 2^(C*m)

/-- Squares in the upper neighbour. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n m b : ℕ, 1 ≤ n → 1 ≤ m → F n < (m+1)^2 →
    b^2 ∣ n+1 → b ≤ 2^(C*m)

theorem lower {u b : ℕ} (hu : 0 < u) (hb : b^2 ∣ u) : b ≤ u / radical u := by
  obtain ⟨a,rfl⟩ := hb
  apply (Nat.le_div_iff_mul_le (Nat.radical_pos _)).mpr
  have div : radical (b^2*a) ∣ b*a := by
    refine radical_mul_dvd.trans ?_
    rw [radical_pow b (by decide : 2 ≠ 0)]
    exact Nat.mul_dvd_mul radical_dvd_self radical_dvd_self
  have pos : 0 < b*a := Nat.pos_of_ne_zero (fun e => by
    rw [pow_two,mul_assoc,e,mul_zero] at hu
    omega)
  exact (Nat.mul_le_mul_left b (Nat.le_of_dvd pos div)).trans (by rw [pow_two,mul_assoc])

theorem upper {u T : ℕ} (hu : 0 < u) (h : ∀ b : ℕ, b^2 ∣ u → b ≤ T) :
    u ≤ T^2 * radical u := by
  obtain ⟨a,b,eq,sf⟩ := Nat.sq_mul_squarefree u
  have ale : a ≤ radical u := Nat.le_of_dvd (Nat.radical_pos u)
    ((dvd_radical_iff sf.isRadical hu.ne').mpr (by rw [← eq]; exact dvd_mul_left _ _))
  have ble : b ≤ T := h b ⟨a,eq.symm⟩
  exact eq.ge.trans (Nat.mul_le_mul (Nat.pow_le_pow_left ble 2) ale)

theorem main : H1 → H2 → OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R1.H2 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*((C:ℝ)+D+1)*Real.log 2,by positivity,Eventually.of_forall ?_⟩
  intro n hn
  let m := (F n).sqrt
  have fp : 0 < F n := (Nat.prime_maxPrimeFac_of_one_lt (n*(n+1)) (by nlinarith)).pos
  have hm : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
  have cut : F n < (m+1)^2 := Nat.lt_succ_sqrt' _
  have small : (m:ℝ) ≤ Real.sqrt (F n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' (F n)
  have h₁ := upper hn (hC n m · hn hm cut)
  have h₂ := upper (Nat.succ_pos n) (hD n m · hn hm cut)
  let T := 2*(C+D)*m
  let u := n*(n+1)
  have hu : 0 < u := Nat.mul_pos hn (Nat.succ_pos n)
  have mult : radical u = radical n * radical (n+1) :=
    radical_mul (Nat.coprime_iff_isRelPrime.mp (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)))
  have cap : u / radical u ≤ 2^T := by
    have le : u ≤ 2^T * radical u := by
      rw [mult]
      refine (Nat.mul_le_mul h₁ h₂).trans ?_
      rw [mul_mul_mul_comm,← pow_mul,← pow_mul,← pow_add]
      exact le_of_eq (by unfold T; ring)
    exact (Nat.div_le_div_right le).trans
      (by rw [Nat.mul_div_cancel _ (Nat.radical_pos _)])
  have qpos : 0 < u / radical u :=
    Nat.div_pos (Nat.le_of_dvd hu radical_dvd_self) (Nat.radical_pos _)
  calc
    Real.log ((u / radical u : ℕ) : ℝ) ≤ Real.log ((2:ℝ)^T) :=
      Real.log_le_log (by positivity) (by exact_mod_cast cap)
    _ = (2*((C:ℝ)+D)*m)*Real.log 2 := by rw [Real.log_pow]; unfold T; push_cast; ring
    _ ≤ (2*((C:ℝ)+D+1)*Real.log 2)*Real.sqrt (F n : ℝ) := by
      rw [mul_right_comm _ (Real.log 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) small (by positivity) (by positivity)) logpos.le

theorem necessary (h : OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R1.H2) :
    H1 ∧ H2 := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨D,hD⟩ := exists_nat_gt (2*B/Real.log 2)
  let C := D + N*(N+1)
  have lim : 2*B ≤ (C:ℝ)*Real.log 2 := by
    have le : D ≤ C := by unfold C; omega
    exact ((div_lt_iff₀ lp).mp hD).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le) lp.le)
  have both (n m b : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (cut : F n < (m+1)^2)
      (div : b^2 ∣ n*(n+1)) : b ≤ 2^(C*m) := by
    let u := n*(n+1)
    have hu : 0 < u := Nat.mul_pos hn (Nat.succ_pos n)
    have low : b ≤ u / radical u := lower hu div
    by_cases small : n < N
    · have le : u ≤ C := by
        exact (Nat.mul_le_mul small.le (Nat.succ_le_succ small.le)).trans
          (Nat.le_add_left _ _)
      exact low.trans ((Nat.div_le_self _ _).trans (le.trans
        ((Nat.le_mul_of_pos_right _ hm).trans Nat.lt_two_pow_self.le)))
    by_cases zero : b = 0
    · simp [zero]
    have root : Real.sqrt (F n : ℝ) ≤ 2*(m:ℝ) := by
      have up : F n ≤ (2*m)^2 := cut.le.trans (Nat.pow_le_pow_left (by omega) _)
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by exact_mod_cast up⟩
    have le : Real.log (b:ℝ) ≤ Real.log ((2:ℝ)^(C*m)) := by
      calc
        _ ≤ Real.log ((u / radical u : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast low)
        _ ≤ B * Real.sqrt (F n : ℝ) := hN n (le_of_not_gt small) hn
        _ ≤ B * (2*(m:ℝ)) := mul_le_mul_of_nonneg_left root hB.le
        _ = 2*B*(m:ℝ) := by ring
        _ ≤ (C:ℝ)*Real.log 2*m := mul_le_mul_of_nonneg_right lim (by positivity)
        _ = _ := by rw [Real.log_pow]; push_cast; ring
    have bound := (Real.log_le_log_iff (by positivity) (by positivity)).mp le
    exact_mod_cast bound
  exact ⟨⟨C,fun n m b hn hm cut d => both n m b hn hm cut (dvd_mul_of_dvd_left d _)⟩,
    ⟨C,fun n m b hn hm cut d => both n m b hn hm cut (dvd_mul_of_dvd_right d _)⟩⟩

end OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R1_H2_R1
