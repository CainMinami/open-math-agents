import OMAStatements.S_oeis_a273417

open OMA.S_oeis_a273417 PowerSeries Finset

-- From time three on, only the centre of the dark 3 by 3 square changes.
private def pic (b : Bool) (i j : ℤ) :=
  if i.natAbs ≤ 1 ∧ j.natAbs ≤ 1 then (i == 0 && j == 0 && b) else true

private def tick (f : ℤ → ℤ → Bool) (i j : ℤ) :=
  Nat.testBit 705 ((f i j).toNat + 2*((f (i+1) j).toNat + (f (i-1) j).toNat +
    (f i (j+1)).toNat + (f i (j-1)).toNat))

private lemma pattern (n : ℕ) (h : 3 ≤ n) : cell 705 n = pic (decide (n%2=1)) := by
  induction n,h using Nat.le_induction with
  | base =>
    have far (t : ℕ) : ∀ i j : ℤ, t < i.natAbs ∨ t < j.natAbs →
        cell 705 t i j = decide (0<t) := by
      induction t with
      | zero => intro i j h; simp [cell]; omega
      | succ t ih =>
        intro i j h
        simp (disch := omega) only [cell, ih]
        cases t <;> simp; decide
    have test : ∀ i ∈ Icc (-3:ℤ) 3, ∀ j ∈ Icc (-3:ℤ) 3,
        cell 705 3 i j = pic true i j := by decide +kernel
    funext i j
    by_cases e : 3 < i.natAbs ∨ 3 < j.natAbs
    · rw [far _ _ _ e,pic,if_neg (by omega)]; rfl
    · exact test i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  | succ n hn ih =>
    change tick (cell 705 n) = _
    rw [ih,decide_eq_decide.mpr (show (n+1)%2=1 ↔ ¬ n%2=1 by omega),decide_not]
    generalize decide (n%2=1) = b
    have test : ∀ b : Bool, ∀ i ∈ Icc (-2:ℤ) 2, ∀ j ∈ Icc (-2:ℤ) 2,
        tick (pic b) i j = pic (!b) i j := by decide +kernel
    funext i j
    by_cases e : 2 < i.natAbs ∨ 2 < j.natAbs
    · simp (disch := omega) only [tick,pic,if_neg]; rfl
    · exact test b i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))

private lemma closed (n : ℕ) (h : 3 ≤ n) :
    (a n : ℚ) = (-15 - (-1)^n + 8*(n:ℚ) + 8*(n:ℚ)^2)/2 := by
  let I := range (2*n+1)
  let m (i : ℕ) : ℚ := if i ∈ Icc (n-1) (n+1) then 1 else 0
  have size : ∑ i ∈ I, m i = 3 := by
    have sub : Icc (n-1) (n+1) ⊆ I := by intro i hi; simp [I] at *; omega
    simp only [m, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul,
      Nat.card_Icc, show n+1+1-(n-1)=3 by omega]
    norm_num
  let v : ℚ := if n%2=1 then 1 else 0
  have entry (i j : ℕ) :
      (if pic (decide (n%2=1)) ((i:ℤ)-n) ((j:ℤ)-n) then (1:ℚ) else 0) =
        1 - m i*m j + if i=n then (if j=n then v else 0) else 0 := by
    simp [pic,m,v]
    split_ifs <;> first | omega | norm_num
  rw [show (a n : ℚ) = (onCount 705 n : ℚ) by simp [a]]
  unfold onCount
  simp only [pattern n h,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,entry]
  have hn : n ∈ I := mem_range.mpr (by omega)
  have e : (I.card:ℚ) = 2*(n:ℚ)+1 := by simp [I]
  change (∑ i ∈ I, ∑ j ∈ I, _) = _
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,size,e,sum_const,nsmul_eq_mul,sum_ite_irrel,sum_ite_eq',if_pos hn,mul_zero]
  rcases Nat.even_or_odd n with p|p
  · rw [p.neg_one_pow]; simp [v,Nat.even_iff.mp p]; ring
  · rw [p.neg_one_pow]; simp [v,Nat.odd_iff.mp p]; ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273417.main := by
  have recu (n : ℕ) (h : 7 ≤ n) :
      (a n : ℚ) = 2*a (n-1) - 2*a (n-3) + a (n-4) := by
    obtain ⟨m,rfl⟩ : ∃ m, n=m+7 := ⟨n-7,by omega⟩
    simp (disch := omega) only [closed,Nat.add_sub_assoc,Nat.reduceSub,pow_add]
    push_cast
    ring
  refine ⟨closed, fun n h p => ?_, fun n h p => ?_, recu, ?_⟩
  · rw [closed n h,p.neg_one_pow]; ring
  · rw [closed n h,p.neg_one_pow]; ring
  · have D (F : ℚ⟦X⟧) : F*((1-X)^3*(1+X)) =
        F - C 2*(F*X^1) + C 2*(F*X^3) - F*X^4 := by rw [map_ofNat]; ring
    have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
      (map_ofNat C k).symm
    rw [D]
    ext n
    simp only [nc,map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow,coeff_C]
    by_cases h : 7 ≤ n
    · simp (disch := omega) only [if_pos,if_neg]
      linarith [recu n h]
    · have a0 : a 0 = 1 := by decide
      have a1 : a 1 = 4 := by decide
      have a2 : a 2 = 21 := by decide +kernel
      interval_cases n <;> norm_num [a0,a1,a2,closed]
