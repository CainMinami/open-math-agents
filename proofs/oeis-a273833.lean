import OMAStatements.S_oeis_a273833

-- Based on @justusklocke-cloud's proof and the finite pattern method of A273848.
open OMA.S_oeis_a273833
open Finset PowerSeries

-- Store the 3 by 3 square as a nine-bit integer. Outside it all
-- cells have the same background b.
private def pic (b : Bool) (m : ℕ) (i j : ℤ) :=
  if i.natAbs ≤ 1 ∧ j.natAbs ≤ 1 then
    m.testBit (3*(i+1).toNat + (j+1).toNat) else b

private def advance (c : ℕ) (f : ℤ → ℤ → Bool) (i j : ℤ) :=
  c.testBit ((f i j).toNat + 2*((f (i+1) j).toNat + (f (i-1) j).toNat +
    (f i (j+1)).toNat + (f i (j-1)).toNat))

private lemma seed (c : ℕ) : cell c 0 = pic false 16 := by
  funext i j
  by_cases h : i.natAbs ≤ 1 ∧ j.natAbs ≤ 1
  · have v : ∀ x ∈ Icc (-1:ℤ) 1, ∀ y ∈ Icc (-1:ℤ) 1,
        cell 0 0 x y = pic false 16 x y := by decide +kernel
    exact v i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp [cell,pic,h]; omega

-- Only the enlarged square can see a non-background neighbour.
private lemma step {c t m k : ℕ} {b d : Bool} (h : cell c t = pic b m)
    (bg : c.testBit (9*b.toNat) = d)
    (check : ∀ i ∈ Icc (-2:ℤ) 2, ∀ j ∈ Icc (-2:ℤ) 2,
      advance c (pic b m) i j = pic d k i j) : cell c (t+1) = pic d k := by
  change advance c (cell c t) = _
  rw [h]
  funext i j
  by_cases e : i.natAbs ≤ 2 ∧ j.natAbs ≤ 2
  · exact check i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega))
  · simp (disch := omega) only [advance,pic,if_neg]
    cases b <;> exact bg

private noncomputable def excess (b : Bool) (m : ℕ) : ℤ :=
  ∑ p ∈ (Icc (-1:ℤ) 1) ×ˢ (Icc (-1:ℤ) 1), ((pic b m p.1 p.2).toNat - (b.toNat:ℤ))

private lemma total {c t m : ℕ} {b : Bool} (h : cell c t = pic b m) (ht : 1 ≤ t)
    (v : ℤ) (hv : excess b m = v) :
    (onCount c t : ℤ) = v + b.toNat * (2*(t:ℤ)+1)^2 := by
  let I := Icc (-(t:ℤ)) t
  let f (p : ℤ × ℤ) := ((pic b m p.1 p.2).toNat : ℤ)
  have reindex : (onCount c t : ℤ) = ∑ p ∈ I ×ˢ I, f p := by
    unfold onCount
    rw [h]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [← sum_product']
    apply sum_nbij' (fun p : ℕ × ℕ => ((p.1:ℤ)-t,(p.2:ℤ)-t))
      (fun p : ℤ × ℤ => ((p.1+t).toNat,(p.2+t).toNat))
    all_goals
      rintro ⟨i,j⟩ h
      simp only [I,mem_product,mem_range,mem_Icc,Prod.mk.injEq] at *
    all_goals first | omega | (cases e : pic b m ((i:ℤ)-t) ((j:ℤ)-t) <;> simp [f,e])
  have sub : Icc (-1:ℤ) 1 ⊆ I := Icc_subset_Icc (by omega) (by omega)
  have e : v = ∑ p ∈ I ×ˢ I, (f p - (b.toNat:ℤ)) := by
    rw [← hv]
    apply sum_subset (product_subset_product sub sub)
    rintro ⟨i,j⟩ _ hn
    simp only [mem_product,mem_Icc] at hn
    simp [pic,show ¬(i.natAbs ≤ 1 ∧ j.natAbs ≤ 1) by omega]
  rw [reindex,e,sum_sub_distrib,sum_const,card_product,nsmul_eq_mul]
  have hI : (#I:ℤ) = 2*(t:ℤ)+1 := by simp only [I,Int.card_Icc]; omega
  rw [Nat.cast_mul,hI]
  ring

private lemma periodic (t : ℕ) (h : 3 ≤ t) :
    cell 961 t = if t%2=0 then pic true 170 else pic true 341 := by
  induction t,h using Nat.le_induction with
  | base =>
    have s0 := seed 961
    have s1 : cell 961 1 = pic true 325 := step s0 (by decide) (by decide +kernel)
    have s2 : cell 961 2 = pic true 186 := step s1 (by decide) (by decide +kernel)
    have s3 : cell 961 3 = pic true 341 := step s2 (by decide) (by decide +kernel)
    exact s3
  | succ t h ih =>
    split at ih
    · rw [if_neg (by omega)]
      exact step ih (by decide) (by decide +kernel)
    · rw [if_pos (by omega)]
      exact step ih (by decide) (by decide +kernel)

private lemma countAt (t : ℕ) (h : 3 ≤ t) :
    (onCount 961 t : ℤ) = if t%2=0 then (-5) + (2*(t:ℤ)+1)^2 else (-4) + (2*(t:ℤ)+1)^2 := by
  have e := periodic t h
  split at e
  · rw [if_pos (by omega)]
    simpa using total e (by omega) (-5) (by decide +kernel)
  · rw [if_neg (by omega)]
    simpa using total e (by omega) (-4) (by decide +kernel)

private lemma closed (n : ℕ) (h : 2 ≤ n) : (a n : ℚ) = (16 * (n : ℚ) ^ 3 + 48 * (n : ℚ) ^ 2 - 10 * (n : ℚ) - 3 * ((-1 : ℚ) ^ n - 5)) / 12 := by
  induction n,h using Nat.le_induction with
  | base => rw [show a 2 = 26 by decide +kernel]; norm_num
  | succ n h ih =>
    have e : a (n+1) = a n + onCount 961 (n+1) := Finset.sum_range_succ _ _
    rw [e,Int.cast_add,ih,countAt _ (by omega),pow_succ (-1:ℚ) n]
    rcases Nat.even_or_odd n with he|ho
    · have := Nat.even_iff.mp he
      rw [he.neg_one_pow,if_neg (by omega)]; push_cast; ring
    · have := Nat.odd_iff.mp ho
      rw [ho.neg_one_pow,if_pos (by omega)]; push_cast; ring

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273833.main := by
  have recu (n : ℕ) (h : 7 ≤ n) : (a n : ℚ) = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+7 := ⟨n-7,by omega⟩
    simp (disch := omega) only [closed, Nat.add_sub_assoc, Nat.reduceSub, pow_add]
    push_cast
    ring
  refine ⟨closed, fun n h p => ?_, fun n h p => ?_, recu, ?_⟩
  · rw [closed n h,p.neg_one_pow]; ring
  · rw [closed n h,p.neg_one_pow]; ring
  · have D (F : ℚ⟦X⟧) : F * ((1-X)^4 * (1+X)) =
        F - C 3*(F*X^1) + C 2*(F*X^2) + C 2*(F*X^3) - C 3*(F*X^4) + F*X^5 := by
      (try simp only [map_ofNat]); ring
    have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
      (map_ofNat C k).symm
    rw [D]
    ext n
    simp only [nc,map_sub,map_add,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_X_pow,coeff_C]
    by_cases h : 7 ≤ n
    · simp (disch := omega) only [if_pos,if_neg]
      linarith [recu n h]
    · have a0 : a 0 = 1 := by decide +kernel
      have a1 : a 1 = 5 := by decide +kernel
      interval_cases n <;> norm_num [a0,a1,closed]
