import OMAStatements.S_oeis_a273678

-- Adapted from @justusklocke-cloud's parity diamond proof.
open Finset OMA.S_oeis_a273678 PowerSeries

-- Outside the light cone only the background is visible.
private lemma far (t : ℕ) : ∀ i j : ℤ, t < i.natAbs ∨ t < j.natAbs →
    cell 833 t i j = decide (0 < t) := by
  induction t with
  | zero =>
    intro i j h
    simp only [cell]
    simp
    omega
  | succ t ih =>
    intro i j h
    simp only [cell]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    cases t <;> simp only [Nat.zero_lt_succ,decide_true] <;> decide

abbrev D (t : ℕ) (i j : ℤ) : Prop :=
  i+j ≤ t ∧ i-j ≤ t ∧ j-i ≤ t ∧ -i-j ≤ t ∧ (i+j+t)%2=0

-- The missing cells eventually form one colour of a diamond.
private def Fb (t : ℕ) (i j : ℤ) := decide (¬ D t i j)

set_option maxHeartbeats 1600000 in
private lemma patternAt (t : ℕ) (h : 3 ≤ t) : cell 833 t = Fb t := by
  induction t,h using Nat.le_induction with
  | base =>
    funext i j
    by_cases e : 3 < i.natAbs ∨ 3 < j.natAbs
    · rw [far _ _ _ e]
      exact (decide_eq_true (show ¬ D 3 i j by unfold D; omega)).symm
    · have q : ∀ x ∈ Icc (-3:ℤ) 3, ∀ y ∈ Icc (-3:ℤ) 3,
          cell 833 3 x y = Fb 3 x y := by decide +kernel
      exact q i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  | succ t h ih =>
    funext i j
    simp only [cell,ih]
    cases a : Fb t i j <;> cases b : Fb t (i+1) j <;>
      cases c : Fb t (i-1) j <;> cases d : Fb t i (j+1) <;>
      cases e : Fb t i (j-1) <;> cases f : Fb (t+1) i j <;>
      first | decide | (exfalso; simp only [Fb,decide_eq_true_eq,decide_eq_false_iff_not,not_not,D] at a b c d e f; omega)

-- The two diagonals give independent coordinates in [0,t].
private lemma tally (t : ℕ) (h : 3 ≤ t) :
    (onCount 833 t : ℚ) = (2*(t:ℚ)+1)^2 - ((t:ℚ)+1)^2 := by
  let S := range (2*t+1) ×ˢ range (2*t+1)
  let P (p : ℕ × ℕ) := D t ((p.1:ℤ)-t) ((p.2:ℤ)-t)
  have n : onCount 833 t = (S.filter (fun p => ¬ P p)).card := by
    simp only [onCount,patternAt t h,S,P,card_filter,sum_product,Fb,decide_eq_true_eq]
  have e : (S.filter P).card = (range (t+1) ×ˢ range (t+1)).card := by
    refine card_bij' (fun p _ => ((p.1+p.2-t)/2,(p.1+t-p.2)/2))
      (fun q _ => (q.1+q.2,q.1+t-q.2)) ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨x,y⟩ hp
      simp only [S,P,D,mem_filter,mem_product,mem_range,Prod.mk.injEq] at *
      omega
  have v := card_filter_add_card_filter_not (s:=S) P
  rw [e,← n] at v
  simp only [S,card_product,card_range] at v
  rw [eq_sub_iff_add_eq,add_comm,pow_two,pow_two]
  exact_mod_cast v

private lemma closed (n : ℕ) (h : 3 ≤ n) : (a n : ℚ) = 5+6*(n:ℚ) := by
  rw [a,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,tally _ (by omega),tally n h]
  push_cast; ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273678.main := by
  have recu (n : ℕ) (h : 5 ≤ n) : (a n : ℚ) = 2 * a (n - 1) - a (n - 2) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+5 := ⟨n-5,by omega⟩
    simp (disch := omega) only [closed,Nat.add_sub_assoc,Nat.reduceSub,pow_add]
    push_cast
    ring
  refine ⟨closed,recu,?_⟩
  have D (F : ℚ⟦X⟧) : F * (1-X)^2 =
      F - C 2*(F*X^1) + F*X^2 := by simp only [map_ofNat]; ring
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
    (map_ofNat C k).symm
  rw [D]
  ext n
  simp only [nc,map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow,coeff_C]
  by_cases h : 5 ≤ n
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recu n h]
  · have a0 : a 0 = 3 := by decide +kernel
    have a1 : a 1 = 13 := by decide +kernel
    have a2 : a 2 = 16 := by decide +kernel
    interval_cases n <;> norm_num [a0,a1,a2,closed]
