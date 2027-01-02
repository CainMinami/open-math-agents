import OMAStatements.S_oeis_a280352
import Mathlib

section

open Finset Filter Real
open scoped Topology

private theorem step (n d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    |((n+1).choose d : ℝ) - 2*n.choose d| ≤ ε*(n+1).choose d + (2*exp (-ε^2/2))^(n+1) := by
  rcases lt_or_ge (n+1) d with hd | hd
  · rw [Nat.choose_eq_zero_of_lt hd, Nat.choose_eq_zero_of_lt (show n < d by omega)]
    simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero, zero_add]
    positivity
  have h : (n.choose d : ℝ)*(n+1) = (n+1).choose d*(n+1-d) := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub hd]
    exact_mod_cast Nat.choose_mul_succ_eq n d
  have hn : (0:ℝ) < n+1 := by positivity
  set l : ℝ := (2*d-(n+1))/(n+1) with hl
  have key : ((n+1).choose d : ℝ) - 2*n.choose d = (n+1).choose d*l := by
    rw [hl]
    field_simp
    linear_combination -2*h
  have h1 : |l| ≤ 1 := by
    have : (d:ℝ) ≤ n+1 := by exact_mod_cast hd
    rw [abs_le, le_div_iff₀ hn, div_le_one hn]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [key, abs_mul, Nat.abs_cast]
  rcases le_or_gt |l| ε with hc | hc
  · rw [mul_comm ε]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((mul_le_of_le_one_right (by positivity) h1).trans ?_)
  have h3 := single_le_sum (f := fun j => exp l^j*exp (-l)^(n+1-j)*(n+1).choose j)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hd))
  rw [← add_pow] at h3
  have h4 : exp l^d*exp (-l)^(n+1-d) = exp (l^2)^(n+1) := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, Nat.cast_sub hd, hl]
    congr 1
    push_cast
    field_simp
    ring
  have h5 : exp l+exp (-l) ≤ 2*exp (-ε^2/2)*exp (l^2) := by
    rw [mul_assoc, ← exp_add]
    have : exp (l^2/2) ≤ exp (-ε^2/2+l^2) :=
      exp_le_exp.mpr (by nlinarith [mul_self_lt_mul_self hε.le hc, sq_abs l])
    linarith [cosh_le_exp_half_sq l, cosh_eq l]
  rw [h4] at h3
  have := h3.trans (pow_le_pow_left₀ (by positivity) h5 (n+1))
  rw [mul_pow (2*exp _), mul_comm (exp (l^2)^(n+1))] at this
  exact le_of_mul_le_mul_right this (by positivity)

private theorem lower (N : ℕ) (hs : 2 ≤ N.sqrt) :
    2^N ≤ (N+1)*2^(3*N.sqrt+2)*∑ k ∈ range (N+1), N.choose ((k+1)*(k+2)/2-1) := by
  obtain ⟨k, hk⟩ : ∃ k, N.sqrt = k+2 := ⟨N.sqrt-2, by omega⟩
  have h1 := Nat.sqrt_le N
  have h2 := Nat.sqrt_le_add N
  have h4 : (k+2)*(k+2) = k*k+4*k+4 := by ring
  rw [hk] at h1 h2 ⊢
  have h6 := single_le_sum (f := fun j => N.choose ((j+1)*(j+2)/2-1)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show k < N+1 by nlinarith))
  set d := (k+1)*(k+2)/2-1 with hd
  have h3 : 2*d = k*k+3*k := by
    have : (k+1)*(k+1+1) = k*k+3*k+2 := by ring
    have : (k+1)*(k+2) = k*k+3*k+2 := by ring
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (k+1)
    omega
  have h5 : 2*d ≤ N := by omega
  calc 2^N = 4^d*2^(N-2*d) := by
        rw [show (4:ℕ) = 2^2 by rfl, ← pow_mul, ← pow_add, Nat.add_sub_cancel' h5]
    _ ≤ ((N+1)*∑ j ∈ range (N+1), N.choose ((j+1)*(j+2)/2-1))*2^(3*(k+2)+2) :=
      Nat.mul_le_mul ((Nat.four_pow_le_two_mul_add_one_mul_central_binom d).trans
        (Nat.mul_le_mul (by omega) ((Nat.choose_le_choose d h5).trans h6)))
        (Nat.pow_le_pow_right two_pos (by omega))
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a280352.main := by
  intro a
  have h : Tendsto (fun n => (a n:ℝ)/a (n+1)) atTop (𝓝 (1/2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set r := exp (-ε^2/2) with hr
    have hr1 : r < 1 := exp_lt_one_iff.mpr (by nlinarith)
    have hs : Tendsto (fun n : ℕ => (n+1).sqrt) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b*b, fun n hn => Nat.le_sqrt.mpr (by omega)⟩
    have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hr1).comp hs).const_mul 512
    rw [mul_zero] at hp
    filter_upwards [hp.eventually_lt_const (lt_min one_pos hε), hs.eventually_ge_atTop 2] with n h1 h2
    have hL : 2^(n+1) ≤ (n+1+1)*2^(3*(n+1).sqrt+2)*a (n+1) := lower (n+1) h2
    replace hL : (2:ℝ)^(n+1) ≤ (n+1+1)*2^(3*(n+1).sqrt+2)*a (n+1) := by exact_mod_cast hL
    have hpos : (0:ℝ) < a (n+1) := pos_of_mul_pos_right ((pow_pos two_pos _).trans_le hL) (by positivity)
    have e : a n = ∑ k ∈ range (n+2), n.choose ((k+1)*(k+2)/2-1) := by
      symm
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt, add_zero]
      have : (n+2)*2 ≤ (n+1+1)*(n+1+2) := Nat.mul_le_mul_left _ (by omega)
      omega
    have e' : a (n+1) = ∑ k ∈ range (n+2), (n+1).choose ((k+1)*(k+2)/2-1) := rfl
    have hsum : |(a (n+1):ℝ) - 2*a n| ≤ ε*a (n+1) + (n+2)*(2*r)^(n+1) := by
      rw [e, e']
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => step n _ hε).trans_eq ?_)
      simp [sum_add_distrib, mul_sum, hr]
    have herr : ((n:ℝ)+1+1)*(2*r)^(n+1) < ε*a (n+1) := by
      have h3 : n+1+1 ≤ 4^(n+1).sqrt := by
        have h := Nat.lt_two_pow_self (n := (n+1).sqrt)
        calc n+1+1 ≤ ((n+1).sqrt+1)*((n+1).sqrt+1) := by linarith [Nat.sqrt_le_add (n+1)]
          _ ≤ 2^(n+1).sqrt*2^(n+1).sqrt := Nat.mul_le_mul h h
          _ = _ := by rw [← mul_pow]; rfl
      have h4 : r^(n+1) ≤ (r^(n+1).sqrt)^(n+1).sqrt := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (exp_pos _).le hr1.le (Nat.sqrt_le _)
      have h5 : (512*r^(n+1).sqrt)^(n+1).sqrt ≤ 512*r^(n+1).sqrt :=
        pow_le_of_le_one (by positivity) (h1.le.trans (min_le_left _ _)) (by omega)
      have h6 : (n+1+1)^2*2^(3*(n+1).sqrt+2) ≤ 512^(n+1).sqrt := by
        calc _ ≤ (4^(n+1).sqrt)^2*2^(5*(n+1).sqrt) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left h3 2) (Nat.pow_le_pow_right two_pos (by omega))
          _ = _ := by
            rw [show (4:ℕ) = 2^2 by rfl, show (512:ℕ) = 2^9 by rfl, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
            ring_nf
      replace h6 : ((n:ℝ)+1+1)^2*2^(3*(n+1).sqrt+2) ≤ 512^(n+1).sqrt := by exact_mod_cast h6
      calc _ = ((n:ℝ)+1+1)*r^(n+1)*2^(n+1) := by rw [mul_pow]; ring
        _ ≤ (n+1+1)*r^(n+1)*((n+1+1)*2^(3*(n+1).sqrt+2)*a (n+1)) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
        _ = (n+1+1)^2*2^(3*(n+1).sqrt+2)*r^(n+1)*a (n+1) := by ring
        _ ≤ 512^(n+1).sqrt*(r^(n+1).sqrt)^(n+1).sqrt*a (n+1) := by gcongr
        _ = (512*r^(n+1).sqrt)^(n+1).sqrt*a (n+1) := by rw [mul_pow]
        _ < _ := mul_lt_mul_of_pos_right (h5.trans_lt (h1.trans_le (min_le_right _ _))) hpos
    obtain ⟨h7, h8⟩ := abs_le.mp hsum
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
    constructor <;> linarith
  simpa [inv_div] using h.inv₀ (by norm_num)

end
