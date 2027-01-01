import OMAStatements.S_mo_348733_c2
import Mathlib

namespace Collatz348733
open OMA.S_mo_348733_c2

private lemma T_step {n : ℕ} (h : n ≠ 1) : T n = T (step n) + 1 := by
  apply le_antisymm
  · by_cases ht : T (step n) = ⊤
    · simp [ht]
    · have : ∃ t : ℕ, step^[t] (step n) = 1 ∧ T (step n) = t := by
        by_contra hc
        push Not at hc
        have hne : ∃ t : ℕ, step^[t] (step n) = 1 := by
          by_contra h'
          push Not at h'
          exact ht (by simp [T, h'])
        classical
        apply hc _ (Nat.find_spec hne)
        apply le_antisymm
        · exact iInf₂_le (f := fun (t : ℕ) (_ : step^[t] (step n) = 1) => (t : ℕ∞)) _ (Nat.find_spec hne)
        · exact le_iInf₂ fun t ht => by exact_mod_cast Nat.find_min' hne ht
      obtain ⟨t, h1, h2⟩ := this
      rw [h2]
      have h3 : step^[t+1] n = 1 := by rw [Function.iterate_succ_apply]; exact h1
      have := iInf₂_le (f := fun (t : ℕ) (_ : step^[t] n = 1) => (t : ℕ∞)) (t+1) h3
      exact_mod_cast this
  · refine le_iInf₂ fun t ht => ?_
    cases t with
    | zero => exact absurd ht h
    | succ s =>
      rw [Function.iterate_succ_apply] at ht
      have := iInf₂_le (f := fun (t : ℕ) (_ : step^[t] (step n) = 1) => (t : ℕ∞)) s ht
      push_cast
      exact add_le_add_left this 1

private lemma T_refl (x : ℕ) : T x = T x + (0:ℕ) := by simp

private lemma T_next {x n m j : ℕ} (h : T x = T n + (j:ℕ)) (h1 : n ≠ 1) (hm : step n = m) :
    T x = T m + (j+1:ℕ) := by
  rw [h, T_step h1, hm]; push_cast; rw [add_assoc, add_comm (1:ℕ∞)]

private lemma T_even {x n m j : ℕ} (h : T x = T n + (j:ℕ)) (h1 : n = 2*m) (_ : 1 ≤ m) :
    T x = T m + (j+1:ℕ) :=
  T_next h (by omega) (by unfold step; rw [if_pos (by omega)]; omega)

private lemma T_odd {x n m j : ℕ} (h : T x = T n + (j:ℕ)) (h1 : m = 3*n+1) (h2 : n % 2 = 1 ∧ 1 < n) :
    T x = T m + (j+1:ℕ) :=
  T_next h (by omega) (by unfold step; rw [if_neg (by omega)]; omega)

private lemma quad (y : ℕ) (hy : 1 ≤ y) : T (4*y+1) = T (3*y+1) + (3:ℕ) := by
  have h0 := T_refl (4*y+1)
  have h1 := T_odd (m := 12*y+4) h0 (by omega) (by omega)
  have h2 := T_even (m := 6*y+2) h1 (by omega) (by omega)
  exact T_even (m := 3*y+1) h2 (by omega) (by omega)

private lemma four (c b : ℕ) : T (4^c * 3^b + 1) = T (3^(b + c) + 1) + (3 * c : ℕ) := by
  induction c generalizing b with
  | zero => simp
  | succ c ih =>
    have e1 : 4^(c+1) * 3^b + 1 = 4*(4^c*3^b) + 1 := by ring
    have e2 : 3*(4^c*3^b) + 1 = 4^c*3^(b+1) + 1 := by ring
    have hp : 1 ≤ 4^c*3^b := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [e1, quad _ hp, e2, ih (b+1), show b + 1 + c = b + (c+1) by ring]
    push_cast
    rw [add_assoc]; congr 1

private lemma pow_step (n : ℕ) (hn : 1 ≤ n) : T (3^n) = T (3^(n+1) + 1) + 1 := by
  have h3 : 1 < 3^n := Nat.one_lt_pow (by omega) (by norm_num)
  have ho : 3^n % 2 = 1 := by rw [Nat.pow_mod]; simp
  have := T_odd (m := 3^(n+1)+1) (T_refl (3^n)) (by ring) ⟨ho, h3⟩
  simpa using this

private lemma slope (n : ℕ) (hn : 1 ≤ n) :
    T (3^n + 1) = T (3^(n+1) + 1) + 1 ↔ T (3^n) = T (3^n + 1) := by
  rw [pow_step n hn]; exact eq_comm

private lemma a1 (k : ℕ) : T (2048*k+315) = T (486*k+76) + (15:ℕ) := by
  have h0 := T_refl (2048*k+315)
  have h1 := T_odd (m := 6144*k+946) h0 (by omega) (by omega)
  have h2 := T_even (m := 3072*k+473) h1 (by omega) (by omega)
  have h3 := T_odd (m := 9216*k+1420) h2 (by omega) (by omega)
  have h4 := T_even (m := 4608*k+710) h3 (by omega) (by omega)
  have h5 := T_even (m := 2304*k+355) h4 (by omega) (by omega)
  have h6 := T_odd (m := 6912*k+1066) h5 (by omega) (by omega)
  have h7 := T_even (m := 3456*k+533) h6 (by omega) (by omega)
  have h8 := T_odd (m := 10368*k+1600) h7 (by omega) (by omega)
  have h9 := T_even (m := 5184*k+800) h8 (by omega) (by omega)
  have h10 := T_even (m := 2592*k+400) h9 (by omega) (by omega)
  have h11 := T_even (m := 1296*k+200) h10 (by omega) (by omega)
  have h12 := T_even (m := 648*k+100) h11 (by omega) (by omega)
  have h13 := T_even (m := 324*k+50) h12 (by omega) (by omega)
  have h14 := T_even (m := 162*k+25) h13 (by omega) (by omega)
  have h15 := T_odd (m := 486*k+76) h14 (by omega) (by omega)
  exact h15

private lemma a2 (k : ℕ) : T (2048*k+316) = T (486*k+76) + (15:ℕ) := by
  have h0 := T_refl (2048*k+316)
  have h1 := T_even (m := 1024*k+158) h0 (by omega) (by omega)
  have h2 := T_even (m := 512*k+79) h1 (by omega) (by omega)
  have h3 := T_odd (m := 1536*k+238) h2 (by omega) (by omega)
  have h4 := T_even (m := 768*k+119) h3 (by omega) (by omega)
  have h5 := T_odd (m := 2304*k+358) h4 (by omega) (by omega)
  have h6 := T_even (m := 1152*k+179) h5 (by omega) (by omega)
  have h7 := T_odd (m := 3456*k+538) h6 (by omega) (by omega)
  have h8 := T_even (m := 1728*k+269) h7 (by omega) (by omega)
  have h9 := T_odd (m := 5184*k+808) h8 (by omega) (by omega)
  have h10 := T_even (m := 2592*k+404) h9 (by omega) (by omega)
  have h11 := T_even (m := 1296*k+202) h10 (by omega) (by omega)
  have h12 := T_even (m := 648*k+101) h11 (by omega) (by omega)
  have h13 := T_odd (m := 1944*k+304) h12 (by omega) (by omega)
  have h14 := T_even (m := 972*k+152) h13 (by omega) (by omega)
  have h15 := T_even (m := 486*k+76) h14 (by omega) (by omega)
  exact h15

private lemma b1 (k : ℕ) : T (2048*k+945) = T (864*k+400) + (9:ℕ) := by
  have h0 := T_refl (2048*k+945)
  have h1 := T_odd (m := 6144*k+2836) h0 (by omega) (by omega)
  have h2 := T_even (m := 3072*k+1418) h1 (by omega) (by omega)
  have h3 := T_even (m := 1536*k+709) h2 (by omega) (by omega)
  have h4 := T_odd (m := 4608*k+2128) h3 (by omega) (by omega)
  have h5 := T_even (m := 2304*k+1064) h4 (by omega) (by omega)
  have h6 := T_even (m := 1152*k+532) h5 (by omega) (by omega)
  have h7 := T_even (m := 576*k+266) h6 (by omega) (by omega)
  have h8 := T_even (m := 288*k+133) h7 (by omega) (by omega)
  have h9 := T_odd (m := 864*k+400) h8 (by omega) (by omega)
  exact h9

private lemma b2 (k : ℕ) : T (2048*k+946) = T (864*k+400) + (9:ℕ) := by
  have h0 := T_refl (2048*k+946)
  have h1 := T_even (m := 1024*k+473) h0 (by omega) (by omega)
  have h2 := T_odd (m := 3072*k+1420) h1 (by omega) (by omega)
  have h3 := T_even (m := 1536*k+710) h2 (by omega) (by omega)
  have h4 := T_even (m := 768*k+355) h3 (by omega) (by omega)
  have h5 := T_odd (m := 2304*k+1066) h4 (by omega) (by omega)
  have h6 := T_even (m := 1152*k+533) h5 (by omega) (by omega)
  have h7 := T_odd (m := 3456*k+1600) h6 (by omega) (by omega)
  have h8 := T_even (m := 1728*k+800) h7 (by omega) (by omega)
  have h9 := T_even (m := 864*k+400) h8 (by omega) (by omega)
  exact h9
private lemma residue (n : ℕ) (h : n % 512 = 443) : 3^n % 2048 = 315 := by
  have e : n = 512*(n/512) + 443 := by omega
  rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
    show 3^512 % 2048 = 1 by decide +kernel, show 3^443 % 2048 = 315 by decide +kernel]
  simp

private lemma three (n : ℕ) (h : n % 512 = 443) :
    T (3^n + 1) = T (3^(n+1) + 1) + 1 ∧ T (3^(n+1) + 1) = T (3^(n+2) + 1) + 1 := by
  have hr := residue n h
  have hr' : 3^(n+1) % 2048 = 945 := by rw [pow_succ]; omega
  constructor
  · rw [slope n (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 3^n = 2048*k+315 := ⟨3^n/2048, by omega⟩
    rw [hk, a1 k, show 2048*k+315+1 = 2048*k+316 by ring, a2 k]
  · rw [slope (n+1) (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 3^(n+1) = 2048*k+945 := ⟨3^(n+1)/2048, by omega⟩
    rw [hk, b1 k, show 2048*k+945+1 = 2048*k+946 by ring, b2 k]

private lemma four' (n : ℕ) : T (4^n + 1) = T (3^n + 1) + (3*n : ℕ) := by
  simpa using four n 0

private lemma four_step (n : ℕ) (h : T (3^n + 1) = T (3^(n+1) + 1) + 1) :
    T (4^(n+1) + 1) = T (4^n + 1) + 2 := by
  rw [four', four', h]
  generalize T (3^(n+1)+1) = x
  rw [add_assoc, add_assoc]
  congr 1
  norm_cast
  omega

end Collatz348733

open Collatz348733 in
theorem OMA.solution : type_of% @OMA.S_mo_348733_c2.main := by
  refine ⟨four, slope, ?_, fun n hn => ?_⟩
  · intro b c A B K h n h1 h2
    have e : (2^(2*c) * 3^b)^n = 4^(c*n) * 3^(b*n) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
    have h3 := h _ h1 h2
    rw [e, four, ← h3, show b*n + c*n = (b+c)*n by ring, add_assoc, add_assoc]
    congr 1
    norm_cast
    ring
  · obtain ⟨h1, h2⟩ := three n hn
    exact ⟨h1, h2, four_step n h1, four_step (n+1) h2⟩
