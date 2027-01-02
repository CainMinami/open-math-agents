import OMAStatements.S_oeis_a396102
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
open OMA.S_oeis_a396102 Finset

variable {g a : ℕ → ℤ}

lemma high (z : g 0 = 0) (k n : ℕ) (h : n < k) : powSeq g k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [powSeq]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    by_cases e : i=0
    · simp [e,z]
    rw [ih _ (by omega),mul_zero]

-- For a geometric inner series, multiplying a power by 1-rx
-- leaves the preceding power times x.
lemma nextP (z : g 0 = 0) (r : ℤ) (m k : ℕ)
    (h : ∀ i ≤ m, (i=m → k=0) → g (i+1) ≡ r*g i + (if i=0 then 1 else 0) [ZMOD 3]) :
    powSeq g (k+1) (m+1) ≡ r*powSeq g (k+1) m + powSeq g k m [ZMOD 3] := by
  have step (i) (hi : i ∈ range (m+1)) :
      g (i+1)*powSeq g k (m-i) ≡ (r*g i+(if i=0 then 1 else 0))*powSeq g k (m-i) [ZMOD 3] := by
    rw [mem_range] at hi
    by_cases p : i=m → k=0
    · exact (h i (by omega) p).mul_right _
    rw [high z _ _ (by omega),mul_zero,mul_zero]
  have e := Int.ModEq.sum step
  rw [powSeq,powSeq,sum_range_succ',z,zero_mul,add_zero]
  simpa [add_mul,ite_mul,sum_add_distrib,mul_assoc,← mul_sum] using e

lemma geo (z : a 0 = 0) (n) (h : ∀ i, 1 ≤ i → i ≤ n → a i ≡ 1 [ZMOD 3]) (k) :
    iterComp a k 0 = 0 ∧ ∀ m < n, iterComp a k (m+1) ≡
      (k:ℤ)*iterComp a k m + (if m=0 then 1 else 0) [ZMOD 3] := by
  induction k with
  | zero => simp [iterComp]
  | succ k ih =>
    let u := iterComp a k
    have c (m) (l : m ≤ n) :
        comp a u m ≡ ∑ i ∈ range m, powSeq u (i+1) m [ZMOD 3] := by
      rw [comp,sum_range_succ',z,zero_mul,add_zero]
      refine Int.ModEq.sum fun i hi => ?_
      rw [mem_range] at hi
      simpa using (h (i+1) (by omega) (by omega)).mul_right (powSeq u (i+1) m)
    refine ⟨by simp [iterComp,comp,z],fun m hm => ?_⟩
    have e := Int.ModEq.sum (s:=range (m+1)) fun i _ =>
      nextP (g:=u) ih.1 k m i (fun j l _ => ih.2 j (by omega))
    rw [sum_add_distrib,← mul_sum,sum_range_succ (fun i => powSeq u (i+1) m) m,high (g:=u) ih.1 (m+1) m (by omega),add_zero,
      sum_range_succ' (fun i => powSeq u i m),powSeq] at e
    rw [iterComp,iterComp]
    refine ((c _ hm).trans e).trans ?_
    simpa [add_mul,add_assoc] using
      (((c m hm.le).symm.mul_left ((k:ℤ)+1)).add_right (if m=0 then 1 else 0))

lemma diag (z : g 0 = 0) (o : g 1 = 1) (m : ℕ) : powSeq g m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [powSeq,sum_eq_single_of_mem 1 (by simp),o,one_mul,Nat.add_sub_cancel,ih]
    intro i hi e
    rw [mem_range] at hi
    by_cases t : i=0
    · simp [t,z]
    rw [high z m _ (by omega),mul_zero]

lemma first (m : ℕ) : powSeq g 1 m = g m := by
  rw [powSeq,sum_eq_single_of_mem m (by simp)]
  · simp [powSeq]
  intro i hi t
  rw [mem_range] at hi
  simp [powSeq,show m-i≠0 by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a396102.main := by
  intro a z o h n
  let u := iterComp a 2
  have o' : u 1=1 := by simp [u,iterComp,comp,sum_range_succ,powSeq,z,o]
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro l
  rcases n with _|_|j
  · omega
  · rw [o]
  have b (i) (p : 1 ≤ i) (v : i ≤ j+1) := ih i (by omega) p
  obtain ⟨t,r⟩ := geo z (j+1) b 2
  -- u behaves like x/(1+x) to degree j+1. For powers ≥ 2,
  -- this already determines the coefficient one degree further.
  have d (k : ℕ) (hk : k < j) : a (k+2)*powSeq u (k+2) (j+2) ≡
      powSeq u (k+1) (j+1) - powSeq u (k+2) (j+1) [ZMOD 3] := by
    have c := nextP (g:=u) t 2 (j+1) (k+1)
      (fun i hi w => r i (by omega))
    refine ((b (k+2) (by omega) (by omega)).mul_right _).trans ?_
    rw [one_mul]
    simp only [Nat.add_assoc,Nat.reduceAdd] at c
    unfold Int.ModEq at *
    omega
  have f := Int.ModEq.sum (s:=range j) fun k hk => d k (mem_range.mp hk)
  rw [sum_range_sub' (fun k => powSeq u (k+1) (j+1)),diag t o',first] at f
  have e : comp a u (j+2) = u (j+2)+u (j+1) := h (j+1)
  rw [comp,sum_range_succ,diag t o',mul_one,sum_range_succ',z,zero_mul,add_zero,
      sum_range_succ' _ j,o,one_mul,first] at e
  simp only [Nat.add_assoc,Nat.reduceAdd] at e
  calc
    a (j+2) = u (j+1) - ∑ k ∈ range j, a (k+2)*powSeq u (k+2) (j+2) := by omega
    _ ≡ 1 [ZMOD 3] := by simpa only [sub_sub_cancel] using f.sub_left (u (j+1))
