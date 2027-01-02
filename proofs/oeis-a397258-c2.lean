import OMAStatements.S_oeis_a397258_c2
import Mathlib.Init

open OMA.S_oeis_a397258_c2


private theorem dividesPrior (B : Nat → Nat) (i j : Nat) (h : i < j) :
    B i ∣ prior B j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [prior]
    by_cases e : i = j
    · subst i
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

theorem OMA.solution : type_of% @OMA.S_oeis_a397258_c2.main := by
  intro B hsum hall
  have hp (k : Nat) := (hall (B k)).mpr ⟨k,rfl⟩
  have pos (k : Nat) : 0 < prior B k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih =>
      rw [prior]
      exact Nat.mul_pos ih (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hp k).1)
  have unique (i j : Nat) (h : i < j) : B i ≠ B j := by
    intro e
    have hd : B j ∣ prior B j := e ▸ dividesPrior B i j h
    have he := (hsum j).2 (B j) (Nat.dvd_add hd (Nat.dvd_refl _))
    have := (hp j).1
    have := pos j
    omega
  refine ⟨unique, ?_⟩
  intro m
  constructor
  · intro late k hk
    by_cases h : B k < B m
    · obtain ⟨j,hj,e⟩ := late (B k) (hp k) h
      exact False.elim (unique j k (by omega) e)
    · omega
  · intro least p h lt
    obtain ⟨j,rfl⟩ := (hall p).mp h
    refine ⟨j, ?_, rfl⟩
    by_cases h : m < j
    · have := least j h
      omega
    · have : j ≠ m := by intro e; subst j; omega
      omega
