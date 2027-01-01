import OMAReductions.R_oeis_a304119_c2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a304119_c2 Finset

theorem down_hit {n : ℕ} (h : 1 < n) (e : ∃ k, step^[k] n = 1) :
    ∃ k, step^[k] (step n) = 1 := by
  obtain ⟨k,hk⟩ := e
  cases k with
  | zero => simp only [Function.iterate_zero_apply] at hk; omega
  | succ k => exact ⟨k,by rw [← Function.iterate_succ_apply,hk]⟩

theorem first_drop {n : ℕ} (h : 1 < n) (e : ∃ k, step^[k] n = 1) :
    steps n = steps (step n)+1 := by
  have hit (m : ℕ) (p : ∃ k, step^[k] m = 1) : step^[steps m] m = 1 :=
    Nat.sInf_mem (s := {k | step^[k] m = 1}) p
  apply le_antisymm
  · apply Nat.sInf_le (s := {k | step^[k] n = 1})
    exact (Function.iterate_succ_apply _ _ _).trans (hit (step n) (down_hit h e))
  · have v := hit n e
    generalize steps n = k at v ⊢
    cases k with
    | zero => simp at v; omega
    | succ k =>
      exact Nat.succ_le_succ (Nat.sInf_le (s := {j | step^[j] (step n) = 1})
        (show step^[k] (step n) = 1 by rw [← Function.iterate_succ_apply,v]))

theorem split_card (d k n : ℕ) :
    ((range (k+1)).filter (fun i => step^[i] n % 2 = d)).card =
      ((range k).filter (fun i => step^[i] (step n) % 2 = d)).card +
        if n % 2 = d then 1 else 0 := by
  rw [card_filter,card_filter,sum_range_succ']
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  rfl

theorem init_ratio : ratio 1 = 1 := by
  have hit : ∃ j, step^[j] 1 = 1 := ⟨0,rfl⟩
  have st : steps 1 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {k | step^[k] 1 = 1})
    (show step^[0] 1 = 1 from rfl))
  simp [ratio,trip,halv,hit,st]

theorem rstep {n : ℕ} (hn : 1 < n) (hit : ∃ j, step^[j] n = 1) :
    (if n%2=0 then 2 else 1 : ℚ) * (step n : ℚ) * ratio n =
      (n : ℚ) * (if n%2=0 then 1 else 3 : ℚ) * ratio (step n) := by
  have hd := down_hit hn hit
  have v := first_drop hn hit
  unfold ratio trip halv
  rw [if_pos hit,if_pos hit,if_pos hd,if_pos hd,v,split_card,split_card]
  by_cases h : n%2 = 0
  · simp only [h,zero_ne_one,if_false,if_true,Nat.cast_add,Nat.cast_one,add_zero,
      zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_one]
    ring
  · have h1 : n%2 = 1 := by omega
    simp only [h1,one_ne_zero,if_false,if_true,Nat.cast_add,Nat.cast_one,add_zero,
      zpow_add₀ (by norm_num : (3:ℚ) ≠ 0),zpow_one]
    ring

theorem halves {n : ℕ} (hn : 1 < n) (hit : ∃ j, step^[j] n = 1) (ev : n%2 = 0) :
    ratio n = ratio (step n) := by
  have h := rstep hn hit
  have en : (2:ℚ) * (step n : ℚ) = n := by
    exact_mod_cast (show 2 * step n = n by simp only [step,ev,if_true]; omega)
  rw [if_pos ev,if_pos ev,en,mul_one] at h
  exact mul_left_cancel₀ (by positivity : (n:ℚ) ≠ 0) h

theorem triples {n : ℕ} (hn : 1 < n) (hit : ∃ j, step^[j] n = 1) (od : n%2 = 1) :
    (3*(n:ℚ)+1) * ratio n = (3*(n:ℚ)) * ratio (step n) := by
  have h := rstep hn hit
  have en : (step n:ℚ) = 3*(n:ℚ)+1 := by simp [step,od]
  rw [if_neg (by omega : n%2 ≠ 0),if_neg (by omega : n%2 ≠ 0),en,one_mul,mul_comm (n:ℚ)] at h
  exact h

private def runs : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | k+1,n,a,b =>
    if n = 1 then decide (a ≤ b)
    else if n%2 = 0 then runs k (n/2) (a*2) b
    else runs k (3*n+1) a (b*3)

private def lowTest (i : ℕ) : Bool :=
  runs 300 (6*i+3) 1840049047529878113 ((6*i+3)*2305843009213693952)


private theorem sound (k n a b : ℕ) (hn : 1 ≤ n) (hit : ∃ j, step^[j] n = 1)
    (ok : runs k n a b = true) : (n:ℚ)*a ≤ (b:ℚ)*ratio n := by
  induction k generalizing n a b with
  | zero => simp [runs] at ok
  | succ k ih =>
    by_cases h : n = 1
    · subst n
      simp [runs] at ok
      rw [init_ratio,Nat.cast_one,one_mul,mul_one]
      exact_mod_cast ok
    have h1 : 1 < n := by omega
    have p : 1 ≤ step n := by unfold step; split <;> omega
    have hit' := down_hit h1 hit
    by_cases e : n%2=0
    · have q := ih (step n) (a*2) b p hit' (by simpa [runs,h,e,step] using ok)
      have hn2 : (step n : ℚ)*2 = n := by
        exact_mod_cast (show step n*2 = n by simp only [step,e,if_true]; omega)
      rw [halves h1 hit e,← hn2]
      rw [Nat.cast_mul,Nat.cast_ofNat] at q
      convert q using 1
      ring
    · have q := ih (step n) a (b*3) p hit' (by simpa [runs,h,e,step] using ok)
      have en : (step n:ℚ) = 3*(n:ℚ)+1 := by simp [step,e]
      rw [Nat.cast_mul,Nat.cast_ofNat,en] at q
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3*(n:ℚ)+1)
      calc
        _ = (n:ℚ) * ((3*n+1)*a) := by ring
        _ ≤ (n:ℚ) * ((b*3)*ratio (step n)) := mul_le_mul_of_nonneg_left q (by positivity)
        _ = b*((3*(n:ℚ))*ratio (step n)) := by ring
        _ = _ := by rw [← triples h1 hit (by omega)]; ring

private def block : ℕ → Bool
  | 0 => true
  | i+1 => lowTest i && block i

private theorem block_ok (s i : ℕ) (h : block s = true) (hi : i < s) : lowTest i = true := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [block,Bool.and_eq_true] at h
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq|lt
    · exact eq.symm ▸ h.1
    · exact ih h.2 lt

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
private theorem small_certificate : block 464 = true := by decide +kernel

theorem ratio_range {n : ℕ} (hn : 1 ≤ n) (hit : ∃ j, step^[j] n = 1) :
    0 < ratio n ∧ ratio n ≤ 1 := by
  obtain ⟨j,hj⟩ := hit
  induction j generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply] at hj
    simp [hj,init_ratio]
  | succ j ih =>
    by_cases e : n = 1
    · simp [e,init_ratio]
    have h : 1 < n := by omega
    have ht : ∃ k, step^[k] n = 1 := ⟨_,hj⟩
    rw [Function.iterate_succ_apply] at hj
    obtain ⟨l,u⟩ := ih (by unfold step; split <;> omega) hj
    by_cases ev : n%2=0
    · rw [halves h ht ev]
      exact ⟨l,u⟩
    · have t := triples h ht (by omega)
      constructor
      · exact pos_of_mul_pos_right (t.symm ▸ (by positivity : (0:ℚ) < 3*(n:ℚ)*ratio (step n)))
          (by positivity : (0:ℚ) ≤ 3*(n:ℚ)+1)
      · apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3*(n:ℚ)+1)
        rw [t,mul_one]
        nlinarith

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_oeis_a304119_c2_R1_H1_R1.H1 := by
  refine ⟨init_ratio,?_,?_,?_⟩
  · intro n hn hit
    obtain ⟨l,u⟩ := ratio_range hn hit
    exact ⟨l,u,fun h => halves h hit,fun h => triples h hit⟩
  · intro i hi hit
    have q := sound 300 (6*i+3) 1840049047529878113 ((6*i+3)*2305843009213693952)
      (by omega) hit (block_ok 464 i small_certificate hi)
    rw [Nat.cast_mul] at q
    norm_num only [Nat.cast_ofNat] at q
    rw [mul_assoc] at q
    have h := le_of_mul_le_mul_left q (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    rwa [mul_comm]
  · intro F ok n pn hit proof
    have go (k m a b : ℕ) (p : 1 ≤ m) (e : ∃ j, step^[j] m = 1)
        (check : let z := F^[k] (m,a,b)
                 z.1 = 1 ∧ z.2.1 ≤ z.2.2) :
        (m:ℚ)*a ≤ (b:ℚ)*ratio m := by
      induction k generalizing m a b with
      | zero =>
        change m = 1 ∧ a ≤ b at check
        rw [check.1,init_ratio,Nat.cast_one,one_mul,mul_one]
        exact_mod_cast check.2
      | succ k ih =>
        dsimp only at check
        rw [Function.iterate_succ_apply] at check
        by_cases endp : m = 1
        · rw [show F (m,a,b) = (m,a,b) by simp [F,endp]] at check
          exact ih m a b p e check
        have gt : 1 < m := by omega
        have p1 : 1 ≤ step m := by unfold step; split <;> omega
        have e1 := down_hit gt e
        by_cases ev : m%2 = 0
        · rw [show F (m,a,b) = (step m,2*a,b) by simp [F,endp,ev,step]] at check
          have w := ih (step m) (2*a) b p1 e1 check
          have en : (step m : ℚ)*2 = m := by
            exact_mod_cast (show step m*2 = m by simp [step,ev]; omega)
          rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,en] at w
          rw [halves gt e ev]
          exact w
        · have sm : step m = 3*m+1 := by simp [step,ev]
          have gt1 : 1 < step m := by omega
          have ev1 : step m % 2 = 0 := by omega
          have sm2 : step (step m) = (3*m+1)/2 := by rw [step,if_pos ev1,sm]
          rw [show F (m,a,b) = (step (step m),2*a,3*b) by simp [F,sm2,endp,ev]] at check
          have w := ih (step (step m)) (2*a) (3*b) (by omega) (down_hit gt1 e1) check
          have en : (step (step m) : ℚ)*2 = 3*(m:ℚ)+1 := by
            exact_mod_cast (show step (step m)*2 = 3*m+1 by omega)
          rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,en,Nat.cast_mul,Nat.cast_ofNat,
            ← halves gt1 e1 ev1] at w
          apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3*(m:ℚ)+1)
          calc
            _ = (m:ℚ) * ((3*m+1)*a) := by ring
            _ ≤ (m:ℚ) * ((3*b)*ratio (step m)) := mul_le_mul_of_nonneg_left w (by positivity)
            _ = b*((3*(m:ℚ))*ratio (step m)) := by ring
            _ = _ := by rw [← triples gt e (by omega)]; ring
    have v := go 512 n 798089675 (n*1000000000) pn hit proof
    rw [Nat.cast_mul] at v
    norm_num only [Nat.cast_ofNat] at v
    rw [mul_assoc] at v
    have h := le_of_mul_le_mul_left v (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    rwa [mul_comm]
