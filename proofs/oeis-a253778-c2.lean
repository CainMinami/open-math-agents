import OMAStatements.S_oeis_a253778_c2
open OMA.S_oeis_a253778_c2 PowerSeries
namespace Barker

private theorem cubes (b : ℤ) (N : ℕ) :
    5184 * (∑ i ∈ Finset.range N, (b + (i : ℤ))^3) =
      (6*b + 6*N)^2 * (6*b + 6*N - 6)^2 - (6*b)^2 * (6*b-6)^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private def P (x : ℤ) := (x-1)*(x^2*(x-2)-4*(x+1))
private def Q (x : ℤ) := x*(x^2-1)*(x^2+2)
private def a (n : ℕ) : ℤ := P (m n) / 6

private theorem integral (n : ℕ) (hn : 1 ≤ n) :
    ∃ b c : ℤ, 6*b = P (m n) ∧ 6*c = Q (m n) := by
  set j := (n-1)/4
  have h : m n = 6*j+1 ∨ m n = 6*j+2 ∨ m n = 6*j+4 ∨ m n = 6*j+5 := by
    unfold m
    omega
  rcases h with h|h|h|h
  · rw [h]
    refine ⟨216*(j : ℤ)^4 + 36*(j : ℤ)^3 - 30*(j : ℤ)^2 - 9*(j : ℤ),
      1296*(j : ℤ)^5 + 1080*(j : ℤ)^4 + 396*(j : ℤ)^3 + 78*(j : ℤ)^2 + 6*(j : ℤ), ?_, ?_⟩ <;> simp only [P, Q] <;> push_cast <;> ring
  · rw [h]
    refine ⟨216*(j : ℤ)^4 + 180*(j : ℤ)^3 + 24*(j : ℤ)^2 - 12*(j : ℤ) - 2,
      1296*(j : ℤ)^5 + 2160*(j : ℤ)^4 + 1476*(j : ℤ)^3 + 516*(j : ℤ)^2 + 90*(j : ℤ) + 6, ?_, ?_⟩ <;> simp only [P, Q] <;> push_cast <;> ring
  · rw [h]
    refine ⟨216*(j : ℤ)^4 + 468*(j : ℤ)^3 + 348*(j : ℤ)^2 + 96*(j : ℤ) + 6,
      1296*(j : ℤ)^5 + 4320*(j : ℤ)^4 + 5796*(j : ℤ)^3 + 3912*(j : ℤ)^2 + 1326*(j : ℤ) + 180, ?_, ?_⟩ <;> simp only [P, Q] <;> push_cast <;> ring
  · rw [h]
    refine ⟨216*(j : ℤ)^4 + 612*(j : ℤ)^3 + 618*(j : ℤ)^2 + 255*(j : ℤ) + 34,
      1296*(j : ℤ)^5 + 5400*(j : ℤ)^4 + 9036*(j : ℤ)^3 + 7590*(j : ℤ)^2 + 3198*(j : ℤ) + 540, ?_, ?_⟩ <;> simp only [P, Q] <;> push_cast <;> ring
private theorem value (n : ℕ) (hn : 1 ≤ n) : 6*a n = P (m n) := by
  obtain ⟨b, _, hb, _⟩ := integral n hn
  unfold a
  omega

private theorem characterization (n : ℕ) (hn : 1 ≤ n) (b : ℤ) :
    start n b ↔ b = a n := by
  obtain ⟨_, c, _, hc⟩ := integral n hn
  have hs : ∑ i ∈ Finset.range (m n ^ 3), (a n + (i : ℤ))^3 = c^3 := by
    apply mul_left_cancel₀ (show (5184 : ℤ) ≠ 0 by decide)
    rw [cubes, value n hn, show 5184*c^3 = 24*(6*c)^3 by ring, hc]
    unfold P Q
    push_cast
    ring
  constructor
  · rintro ⟨d, hd, he⟩
    change 6*d = Q (m n) at hd
    rw [show d = c by omega] at he
    have hm : 0 < m n := by unfold m; omega
    have mono : StrictMono (fun x : ℤ => ∑ i ∈ Finset.range (m n ^ 3), (x + (i : ℤ))^3) := by
      intro x y h
      apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by positivity)⟩
      intro i _
      exact (show Odd 3 by decide).strictMono_pow (add_lt_add_left h _)
    exact mono.injective (he.trans hs.symm)
  · rintro rfl
    exact ⟨c, hc, hs⟩

private def f (n : ℕ) : ℚ :=
  if n = 0 then 0 else if n % 2 = 0 then
    (54*(n : ℚ)^4 - 252*(n : ℚ)^3 + 312*(n : ℚ)^2 - 144*n + 64)/64
  else (54*(n : ℚ)^4 - 180*(n : ℚ)^3 + 96*(n : ℚ)^2 - 12*n + 42)/64

private theorem form (n : ℕ) : (a n : ℚ) = f n := by
  by_cases hz : n = 0
  · subst n; norm_num [a, m, P, f]
  have h : 6*(a n : ℚ) = ((m n : ℚ)-1)*((m n : ℚ)^2*((m n : ℚ)-2)-4*((m n : ℚ)+1)) := by
    have hv := value n (by omega)
    unfold P at hv
    exact_mod_cast hv
  unfold f
  rw [if_neg hz]
  split
  · have hm : 2*(m n : ℚ) = 3*n-2 := by
      have t : 2*m n + 2 = 3*n := by unfold m; omega
      exact eq_sub_of_add_eq (by exact_mod_cast t)
    rw [show (m n : ℚ) = (3*n-2)/2 by linarith] at h
    linear_combination h/6
  · have hm : 2*(m n : ℚ) = 3*n-1 := by
      have t : 2*m n + 1 = 3*n := by unfold m; omega
      exact eq_sub_of_add_eq (by exact_mod_cast t)
    rw [show (m n : ℚ) = (3*n-1)/2 by linarith] at h
    linear_combination h/6

set_option maxHeartbeats 4000000 in
private theorem gf :
    mk f * ((X - 1)^5 * (X + 1)^4) =
      -X^2 * (X^7 + 5*X^6 + 60*X^5 + 69*X^4 + 147*X^3 + 36*X^2 + 8*X - 2) := by
  let S := mk f
  suffices h :
      X*(X*(X*(X*(X*(X*(X*(X*(X*(S + C 1) - S + C 5)
        - C 4*S + C 60) + C 4*S + C 69) + C 6*S + C 147)
        - C 6*S + C 36) - C 4*S + C 8) + C 4*S - C 2) + S) - S = 0 by
    norm_num only [map_one, map_ofNat] at h
    unfold S at h
    linear_combination h
  ext n
  have z (p : ℚ⟦X⟧) : coeff 0 (X*p) = 0 := by simp
  have t (p : ℚ⟦X⟧) (k : ℕ) : coeff k.succ (X*p) = coeff k p := by
    simp
  iterate 10
    cases n
    · simp only [map_zero, map_add, map_sub, z, t, coeff_C_mul, coeff_C, S, coeff_mk]
      norm_num [f]
    rename_i n
  simp only [map_zero, map_add, map_sub, t, coeff_C_mul, coeff_C, S, coeff_mk,
    Nat.succ_ne_zero, ↓reduceIte]
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩ <;> subst n <;>
    simp (disch := omega) only [f, if_pos, if_neg, Nat.cast_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] <;> ring

end Barker

open Barker in
theorem OMA.solution : type_of% @OMA.S_oeis_a253778_c2.main := by
  refine ⟨a, by decide, characterization, ?_, ?_, ?_⟩
  · intro n hn he
    have h := form n
    rw [f, if_neg (by omega), if_pos (Nat.even_iff.mp he)] at h
    have e := (eq_div_iff (by norm_num : (64 : ℚ) ≠ 0)).mp h
    rw [mul_comm] at e
    exact_mod_cast e
  · intro n hn ho
    have h := form n
    rw [f, if_neg (by omega), if_neg (by have := Nat.odd_iff.mp ho; omega)] at h
    have e := (eq_div_iff (by norm_num : (64 : ℚ) ≠ 0)).mp h
    rw [mul_comm] at e
    exact_mod_cast e
  · simp_rw [form]
    exact gf
