import OMAStatements.S_oeis_a078113_c2
import Mathlib

namespace PfA078113
open OMA.S_oeis_a078113_c2

theorem u_rec (m k : ℕ) : u m (k+4) = |2 * u m (k + 3) - u m (k + 2) - u m (k + 1)| / 2 := by
  rw [u]

theorem u1 (m : ℕ) : u m 1 = 1 := by simp [u]
theorem u2 (m : ℕ) : u m 2 = 1 := by simp [u]
theorem u3 (m : ℕ) : u m 3 = m := by simp [u]

theorem u_nonneg (m k : ℕ) : 0 ≤ u m k := by
  match k with
  | 0 => simp [u]
  | 1 => simp [u]
  | 2 => simp [u]
  | 3 => simp [u]
  | k+4 => rw [u_rec]; positivity

theorem desc (m : ℕ) (hm : 1 ≤ m) (i : ℕ) : 3 * 2^i ≤ m + 3 →
    u m (2*i+3) = (m+3)/2^i - 3 ∧ u m (2*i+4) = (m+3)/2^i + 3 - 7/2^i ∧
      u m (2*i+5) = |((m:ℚ)+3)/2^(i+1) - 3| ∧
      ∑ k ∈ Finset.range (2*i+4), u m (k+1) = 2 + (2*((m:ℚ)+3) - 7) * (2 - 1/2^i) := by
  have hm1 : (1:ℚ) ≤ m := by exact_mod_cast hm
  induction i with
  | zero =>
    intro _
    have h4 : u m 4 = m - 1 := by
      rw [show (4:ℕ) = 0+4 from rfl, u_rec]
      simp only [zero_add, u1, u2, u3]
      rw [abs_of_nonneg (by linarith)]; ring
    refine ⟨by simp [u3], by simp only [mul_zero, zero_add, h4]; ring, ?_, ?_⟩
    · rw [show 2*0+5 = 1+4 from rfl, u_rec]
      simp only [Nat.reduceAdd, h4, u2, u3]
      rw [show ((m:ℚ)+3)/2^(0+1) - 3 = (2 * (m-1) - m - 1)/2 by ring, abs_div, abs_two]
    · simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, u1, u2, u3, h4]
      ring
  | succ i ih =>
    intro h
    have h' : 3 * 2^i ≤ m + 3 := by rw [pow_succ] at h; omega
    obtain ⟨a, b, c, d⟩ := ih h'
    have hX : (3:ℚ) ≤ ((m:ℚ)+3)/2^(i+1) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast h
    rw [abs_of_nonneg (by linarith)] at c
    have eX : ((m:ℚ)+3)/2^i = 2 * (((m:ℚ)+3)/2^(i+1)) := by rw [pow_succ]; field_simp
    have eX2 : ((m:ℚ)+3)/2^(i+1+1) = (((m:ℚ)+3)/2^(i+1))/2 := by rw [pow_succ _ (i+1)]; field_simp
    have eY : (7:ℚ)/2^i = 2 * (7/2^(i+1)) := by rw [pow_succ]; field_simp
    have hY : (7:ℚ)/2^(i+1) ≤ 7/2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      rw [pow_succ]; have : (1:ℚ) ≤ 2^i := one_le_pow₀ (by norm_num)
      linarith
    rw [eX] at a b
    rw [eY] at b
    rw [eX2]
    have d' : ∑ k ∈ Finset.range (2*(i+1)+4), u m (k+1) = ∑ k ∈ Finset.range (2*i+4), u m (k+1) + u m (2*i+5) + u m (2*i+6) := by
      rw [show 2*(i+1)+4 = 2*i+4+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : (1:ℚ)/2^i = 2/7 * (7/2^(i+1)) := by rw [pow_succ]; field_simp
    have e2 : (1:ℚ)/2^(i+1) = 1/7 * (7/2^(i+1)) := by ring
    have e3 : ((m:ℚ)+3) * (7/2^(i+1)) = 7 * (((m:ℚ)+3)/2^(i+1)) := by ring
    generalize ((m:ℚ)+3)/2^(i+1) = X at *
    generalize (7:ℚ)/2^(i+1) = Y at *
    have h6 : u m (2*i+6) = X + 3 - Y := by
      rw [show 2*i+6 = 2*i+2+4 by ring, u_rec, show 2*i+2+3 = 2*i+5 by ring, show 2*i+2+2 = 2*i+4 by ring,
        show 2*i+2+1 = 2*i+3 by ring, a, b, c, abs_of_nonpos (by linarith)]
      ring
    refine ⟨c, h6, ?_, ?_⟩
    · rw [show 2*(i+1)+5 = 2*i+3+4 by ring, u_rec, show 2*i+3+3 = 2*i+6 by ring, show 2*i+3+2 = 2*i+5 by ring,
        show 2*i+3+1 = 2*i+4 by ring, h6, c, b,
        show 2*(X+3-Y) - (X-3) - (2*X+3-2*Y) = -(2*(X/2-3)) by ring, abs_neg, abs_mul, abs_two]
      ring
    · rw [d', d, c, h6, e1, e2]
      linear_combination (-2/7) * e3

theorem geo {x y : ℚ} {g : ℕ → ℚ} (h0 : g 0 = x) (h1 : g 1 = y) (h : ∀ j, g (j+2) = g j / 2) :
    HasSum (fun j => (g j : ℝ)) (2 * ((x:ℝ) + y)) := by
  have a : ∀ t, g (2*t) = x * (1/2)^t := by
    intro t; induction t with
    | zero => simp [h0]
    | succ t ih => rw [show 2*(t+1) = 2*t+2 by ring, h, ih, pow_succ]; ring
  have b : ∀ t, g (2*t+1) = y * (1/2)^t := by
    intro t; induction t with
    | zero => simp [h1]
    | succ t ih => rw [show 2*(t+1)+1 = 2*t+1+2 by ring, h, ih, pow_succ]; ring
  have s := hasSum_geometric_two
  have sa : HasSum (fun t => ((g (2*t) : ℚ) : ℝ)) ((x:ℝ)*2) := by
    refine (s.mul_left (x:ℝ)).congr_fun ?_ |> id
    intro t; rw [a]; push_cast; rfl
  have sb : HasSum (fun t => ((g (2*t+1) : ℚ) : ℝ)) ((y:ℝ)*2) := by
    refine (s.mul_left (y:ℝ)).congr_fun ?_ |> id
    intro t; rw [b]; push_cast; rfl
  have := HasSum.even_add_odd (f := fun j => (g j : ℝ)) sa sb
  convert this using 1; ring

theorem tail (m K : ℕ) (h : u m (K+3) = u m (K+1) / 2) (j : ℕ) : u m (K+1+(j+2)) = u m (K+1+j) / 2 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [show K+1+(j+1+2) = K+j+4 by ring, u_rec, show K+j+3 = K+1+(j+2) by ring, ih,
      show K+j+2 = K+1+(j+1) by ring, show K+j+1 = K+1+j by ring]
    have := u_nonneg m (K+1+(j+1))
    rw [show 2 * (u m (K+1+j)/2) - u m (K+1+(j+1)) - u m (K+1+j) = - u m (K+1+(j+1)) by ring, abs_neg, abs_of_nonneg this]

theorem total (m K : ℕ) (h : u m (K+3) = u m (K+1) / 2)
    (hs : ∑ k ∈ Finset.range K, u m (k+1) + 2 * (u m (K+1) + u m (K+2)) = 4 * m) :
    HasSum (fun k : ℕ => (u m (k + 1) : ℝ)) (4 * (m : ℝ)) := by
  rw [← hasSum_nat_add_iff' K]
  have g := geo (g := fun j => u m (K+1+j)) rfl rfl (tail m K h)
  have e : 4 * (m:ℝ) - ∑ k ∈ Finset.range K, (u m (k+1) : ℝ) = 2 * ((u m (K+1+0) : ℝ) + (u m (K+1+1):ℝ)) := by
    have : (4 * (m:ℚ) - ∑ k ∈ Finset.range K, (u m (k+1))) = 2 * ((u m (K+1+0)) + (u m (K+1+1))) := by
      rw [← hs]; ring_nf
    exact_mod_cast this
  rw [e]
  refine g.congr_fun ?_ |> id
  intro j
  rw [show j + K + 1 = K+1+j by ring]

theorem five (j m : ℕ) (hm : m + 3 = 5 * 2^j) : HasSum (fun k : ℕ => (u m (k + 1) : ℝ)) (4 * (m : ℝ)) := by
  have hp : 1 ≤ 2^j := Nat.one_le_two_pow
  obtain ⟨a, b, c, d⟩ := desc m (by omega) j (by omega)
  have hq : (m:ℚ) + 3 = 5 * 2^j := by exact_mod_cast hm
  have hp0 : (2:ℚ)^j ≠ 0 := by positivity
  have hp1 : (1:ℚ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have e0 : ((m:ℚ)+3)/2^j = 5 := by rw [hq]; field_simp
  have e1 : ((m:ℚ)+3)/2^(j+1) = 5/2 := by rw [hq, pow_succ]; field_simp
  rw [e0] at a b
  rw [e1] at c
  rw [hq] at d
  have c : u m (2*j+5) = 1/2 := by rw [c]; norm_num [abs_of_neg]
  have hY : (7:ℚ)/2^j ≤ 7 := div_le_self (by norm_num) hp1
  have f : u m (2*j+6) = 9/2 - 7/2^j/2 := by
    rw [show 2*j+6 = 2*j+2+4 by ring, u_rec, show 2*j+2+3 = 2*j+5 by ring, show 2*j+2+2 = 2*j+4 by ring,
        show 2*j+2+1 = 2*j+3 by ring, a, b, c, abs_of_nonpos (by linarith)]
    ring
  have g : u m (2*j+7) = 1/4 := by
    rw [show 2*j+7 = 2*j+3+4 by ring, u_rec, show 2*j+3+3 = 2*j+6 by ring, show 2*j+3+2 = 2*j+5 by ring,
        show 2*j+3+1 = 2*j+4 by ring, f, b, c, abs_of_nonneg (by linarith)]
    ring
  refine total m (2*j+4) ?_ ?_
  · rw [show 2*j+4+3 = 2*j+7 by ring, show 2*j+4+1 = 2*j+5 by ring, g, c]; norm_num
  · rw [show 2*j+4+1 = 2*j+5 by ring, show 2*j+4+2 = 2*j+6 by ring, d, c, f]
    have : (m:ℚ) = 5*2^j - 3 := by linarith
    rw [this]; field_simp; ring

theorem nine (j m : ℕ) (hm : m + 3 = 9 * 2^j) : HasSum (fun k : ℕ => (u m (k + 1) : ℝ)) (4 * (m : ℝ)) := by
  have hp : 1 ≤ 2^j := Nat.one_le_two_pow
  obtain ⟨a, b, c, d⟩ := desc m (by omega) (j+1) (by rw [pow_succ]; omega)
  have hq : (m:ℚ) + 3 = 9 * 2^j := by exact_mod_cast hm
  have hp0 : (2:ℚ)^j ≠ 0 := by positivity
  have e0 : ((m:ℚ)+3)/2^(j+1) = 9/2 := by rw [hq, pow_succ]; field_simp
  have e1 : ((m:ℚ)+3)/2^(j+1+1) = 9/4 := by rw [hq, pow_succ, pow_succ]; field_simp; norm_num
  rw [e0] at a b
  rw [e1] at c
  rw [hq] at d
  have c : u m (2*(j+1)+5) = 3/4 := by rw [c]; norm_num [abs_of_neg]
  have d2 : ∑ k ∈ Finset.range (2*(j+1)+4), u m (k+1) =
      ∑ k ∈ Finset.range (2*j+4), u m (k+1) + (u m (2*(j+1)+3) + u m (2*(j+1)+4)) := by
    rw [show 2*(j+1)+4 = 2*j+4+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]; rfl
  refine total m (2*j+4) ?_ ?_
  · rw [show 2*j+4+3 = 2*(j+1)+5 by ring, show 2*j+4+1 = 2*(j+1)+3 by ring, a, c]; norm_num
  · rw [show 2*j+4+1 = 2*(j+1)+3 by ring, show 2*j+4+2 = 2*(j+1)+4 by ring]
    rw [d] at d2
    rw [two_mul (_ + _), ← add_assoc, ← d2, a, b]
    have : (m:ℚ) = 9*2^j - 3 := by linarith
    rw [this, pow_succ]; field_simp; ring

/-- natural number version of Barker's values, index n ≥ 1 -/
def B (n : ℕ) : ℕ := if n % 2 = 1 then 5 * 2^((n-1)/2) - 3 else 9 * 2^((n-2)/2) - 3

theorem B_eq (n : ℕ) (hn : 1 ≤ n) : (B n : ℝ) = barker n := by
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs : (0:ℝ) < √2 := by positivity
  unfold B barker
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t-1, by omega⟩
    rw [if_neg (by omega), show (2*(s+1)-2)/2 = s by omega, Even.neg_one_pow (by simp)]
    have hp : 1 ≤ 2^s := Nat.one_le_two_pow
    have e : (2:ℝ) ^ ((1 / 2 : ℝ) * (-5 + ((2*(s+1) : ℕ) : ℝ))) = 2^s / (2 * √2) := by
      rw [show (1 / 2 : ℝ) * (-5 + ((2*(s+1) : ℕ) : ℝ)) = (s:ℝ) - (1 + 1/2) by push_cast; ring,
        Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [e, Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  · rw [if_pos (by omega), show (2*t+1-1)/2 = t by omega, Odd.neg_one_pow ⟨t, rfl⟩]
    have hp : 1 ≤ 2^t := Nat.one_le_two_pow
    have e : (2:ℝ) ^ ((1 / 2 : ℝ) * (-5 + ((2*t+1 : ℕ) : ℝ))) = 2^t / 4 := by
      rw [show (1 / 2 : ℝ) * (-5 + ((2*t+1 : ℕ) : ℝ)) = (t:ℝ) - (2:ℕ) by push_cast; ring,
        Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]; norm_num
    rw [e, Nat.cast_sub (by omega)]; push_cast; ring

theorem B_sum (n : ℕ) : HasSum (fun k : ℕ => (u (B n) (k + 1) : ℝ)) (4 * (B n : ℝ)) := by
  unfold B
  split_ifs
  · have hp : 1 ≤ 2^((n-1)/2) := Nat.one_le_two_pow
    exact five ((n-1)/2) _ (by omega)
  · have hp : 1 ≤ 2^((n-2)/2) := Nat.one_le_two_pow
    exact nine ((n-2)/2) _ (by omega)

theorem B_term (n : ℕ) : IsTerm (B n) := by
  refine ⟨?_, 4 * (B n : ℤ), by have := B_sum n; push_cast; exact this⟩
  unfold B
  have hp : 1 ≤ 2^((n-1)/2) := Nat.one_le_two_pow
  have hp : 1 ≤ 2^((n-2)/2) := Nat.one_le_two_pow
  split_ifs <;> omega

theorem B_lt (n : ℕ) : B (n+1) < B (n+2) := by
  unfold B
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [if_pos (by omega), if_neg (by omega), show (2*t+1-1)/2 = t by omega, show (2*t+2-2)/2 = t by omega]
    have hp : 1 ≤ 2^t := Nat.one_le_two_pow
    omega
  · rw [if_neg (by omega), if_pos (by omega), show (2*t+1+1-2)/2 = t by omega, show (2*t+1+2-1)/2 = t+1 by omega, pow_succ]
    have hp : 1 ≤ 2^t := Nat.one_le_two_pow
    omega

theorem B_mono : StrictMono (fun n => B (n+1)) := strictMono_nat_of_lt_succ B_lt

theorem inf : {m : ℕ | IsTerm m}.Infinite :=
  (Set.infinite_range_of_injective B_mono.injective).mono (by rintro _ ⟨n, rfl⟩; exact B_term (n+1))

theorem nth_le (n : ℕ) : Nat.nth IsTerm n ≤ B (n+1) := by
  induction n with
  | zero => rw [Nat.nth_zero]; exact Nat.sInf_le (B_term 1)
  | succ n ih =>
    by_contra h
    push Not at h
    have h1 := B_lt n
    have h2 := Nat.le_nth_of_lt_nth_succ h (B_term (n+2))
    exact absurd (h2.trans ih) (not_le.2 h1)

end PfA078113

theorem OMA.solution : type_of% @OMA.S_oeis_a078113_c2.main := by
  refine ⟨fun n hn => ⟨PfA078113.B n, PfA078113.B_eq n hn, PfA078113.B_term n, PfA078113.B_sum n⟩, PfA078113.inf, fun n hn => ?_⟩
  rw [← PfA078113.B_eq n hn]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  exact_mod_cast PfA078113.nth_le k
