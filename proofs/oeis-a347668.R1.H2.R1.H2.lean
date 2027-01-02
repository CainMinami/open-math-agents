import OMAReductions.R_oeis_a347668_R1_H2_R1
import Mathlib

open OMA.S_oeis_a347668 OMA.R_oeis_a347668_R1 Function

private def code (w : List Bool) := w.foldr (fun b (v : ℕ × ℕ) =>
  if b then (3*v.1,v.1+2*v.2) else (v.1,2*v.2)) (1,0)

private theorem odd_code (w : List Bool) : (code w).1 % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [code] at * <;> omega

private def half (x : ℕ) := if x%2 = 0 then x/2 else (3*x+1)/2

private theorem extract_bit (b : Bool) (w : List Bool) (x y : ℕ) :
    (code (b::w)).1*x + (code (b::w)).2 = 2^(b::w).length*y ↔
    (b = decide (x%2 ≠ 0) ∧ (code w).1 * half x + (code w).2 = 2^w.length*y) := by
  have h := odd_code w
  rw [List.length_cons,pow_succ',mul_assoc]
  cases b
  · change (code w).1*x + 2*(code w).2 = _ ↔ _
    constructor
    · intro eq
      have even : x%2 = 0 := by
        have hh := congrArg (fun n : ℕ => n%2) eq
        change (_+_)%2 = (2*_)%2 at hh
        rw [Nat.add_mod,Nat.mul_mod _ _ 2] at hh
        simp [h] at hh
        omega
      refine ⟨by simp [even],?_⟩
      rw [half,if_pos even]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [mul_add,mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even),eq]
    · rintro ⟨hb,eq⟩
      have even : x%2 = 0 := by simpa using hb
      rw [half,if_pos even] at eq
      rw [← eq,mul_add 2,mul_left_comm 2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
  · change 3*(code w).1*x + ((code w).1+2*(code w).2) = _ ↔ _
    rw [show 3*(code w).1*x + ((code w).1+2*(code w).2) =
      (code w).1*(3*x+1)+2*(code w).2 by ring]
    constructor
    · intro eq
      have odd : x%2 ≠ 0 := by
        have hh := congrArg (fun n : ℕ => n%2) eq
        change (_+_)%2 = (2*_)%2 at hh
        rw [Nat.add_mod,Nat.mul_mod _ _ 2] at hh
        simp [h] at hh
        omega
      refine ⟨by simp [odd],?_⟩
      rw [half,if_neg odd]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [mul_add,mul_left_comm,Nat.mul_div_cancel' (by omega : 2 ∣ 3*x+1),eq]
    · rintro ⟨hb,eq⟩
      have odd : x%2 ≠ 0 := by simpa using hb
      rw [half,if_neg odd] at eq
      rw [← eq,mul_add 2,mul_left_comm 2,Nat.mul_div_cancel' (by omega : 2 ∣ 3*x+1)]

private theorem decode (w : List Bool) (x y : ℕ)
    (h : (code w).1*x + (code w).2 = 2^w.length*y) :
    (∃ i, collatz^[i] x = y) ∧ 2^w.length*(y+1) ≤ 3^w.length*(x+1) := by
  induction w generalizing x with
  | nil =>
    have eq : x = y := by simpa [code] using h
    exact ⟨⟨0,eq⟩,by simp [eq]⟩
  | cons b w ih =>
    obtain ⟨⟨i,hit⟩,bound⟩ := ih (half x) ((extract_bit b w x y).mp h).2
    constructor
    · by_cases ev : x%2 = 0
      · refine ⟨i+1,?_⟩
        rw [iterate_succ_apply]
        simpa only [half,collatz,if_pos ev] using hit
      · refine ⟨i+2,?_⟩
        rw [iterate_succ_apply,iterate_succ_apply]
        rw [show collatz x = 3*x+1 from if_neg ev,collatz,if_pos (show (3*x+1)%2=0 by omega)]
        simpa only [half,if_neg ev] using hit
    · have le : 2*(half x+1) ≤ 3*(x+1) := by unfold half;split <;> omega
      simp only [List.length_cons,pow_succ']
      calc
        _ = 2*(2^w.length*(y+1)) := by ring
        _ ≤ 2*(3^w.length*(half x+1)) := Nat.mul_le_mul_left _ bound
        _ = 3^w.length*(2*(half x+1)) := by ring
        _ ≤ 3^w.length*(3*(x+1)) := Nat.mul_le_mul_left _ le
        _ = _ := by ring

private theorem encode (y : ℕ) (odd : Odd y) (i x : ℕ) (h : collatz^[i] x = y) :
    ∃ w : List Bool, (code w).1*x + (code w).2 = 2^w.length*y := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases iz : i = 0
    · subst i
      change x = y at h
      exact ⟨[], by simp [code,h]⟩
    have shorter : ∃ j < i, collatz^[j] (half x) = y := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
      rw [iterate_succ_apply] at h
      by_cases ev : x%2 = 0
      · exact ⟨j,by omega,by simpa only [half,collatz,if_pos ev] using h⟩
      rw [collatz,if_neg ev] at h
      cases j with
      | zero =>
        change 3*x+1 = y at h
        have := Nat.odd_iff.mp odd
        omega
      | succ j =>
        rw [iterate_succ_apply,collatz,if_pos (show (3*x+1)%2 = 0 by omega)] at h
        exact ⟨j,by omega,by simpa only [half,if_neg ev] using h⟩
    obtain ⟨j,lt,hj⟩ := shorter
    obtain ⟨w,hw⟩ := ih j lt _ hj
    exact ⟨decide (x%2 ≠ 0)::w,(extract_bit _ _ _ _).mpr ⟨rfl,hw⟩⟩

theorem OMA.solution : OMA.R_oeis_a347668_R1_H2_R1.H2 := by
  intro x y odd
  exact ⟨⟨fun ⟨i,h⟩ => encode y odd i x h,
    fun ⟨w,h⟩ => (decode w x y h).1⟩,fun w h => (decode w x y h).2⟩
