import OMAStatements.S_oeis_a273385

open OMA.S_oeis_a273385 PowerSeries Finset

private def others : Finset ℕ := {667,723,731,931,939,947,955,995,1003,1011,1019}
private def rules := insert 5 (insert 659 others)

-- Rule 5 has a blinking background. The others stay on after the first step.
private def sea (r t : ℕ) := decide (0 < t ∧ (r ≠ 5 ∨ t%2=1))

private lemma nextSea (r : ℕ) (hr : r ∈ rules) (t : ℕ) :
    let b := (sea r t).toNat
    Nat.testBit r (b+2*(b+b+b+b)) = sea r (t+1) := by
  have tab : ∀ r ∈ rules, ∀ b : Bool, (let x := b.toNat
    Nat.testBit r (x+2*(x+x+x+x))) = decide (r ≠ 5 ∨ b=false) := by decide +kernel
  dsimp only at tab ⊢
  rw [tab r hr (sea r t)]
  apply Bool.eq_iff_iff.mpr
  simp [sea]
  omega

-- From time three onward the whole plane has the background colour.
private lemma flat (r : ℕ) (hr : r ∈ rules) (t : ℕ) (h : 3 ≤ t) :
    ∀ x y, state r t x y = sea r t := by
  induction t,h using Nat.le_induction with
  | base =>
    have far (t : ℕ) : ∀ x y : ℤ, t < x.natAbs ∨ t < y.natAbs → state r t x y = sea r t := by
      induction t with
      | zero => intro x y h; simp [state,sea]; omega
      | succ t ih =>
        intro x y h
        simp (disch := omega) only [state,ih]
        exact nextSea r hr t
    have test : ∀ r ∈ rules, ∀ i ∈ Icc (-3:ℤ) 3, ∀ j ∈ Icc (-3:ℤ) 3,
        state r 3 i j = sea r 3 := by decide +kernel
    intro x y
    by_cases e : 3 < x.natAbs ∨ 3 < y.natAbs
    · exact far _ _ _ e
    exact test r hr x (mem_Icc.mpr (by omega)) y (mem_Icc.mpr (by omega))
  | succ t h ih =>
    intro x y
    simp only [state,ih]
    exact nextSea r hr t

private lemma square (r : ℕ) (hr : r ∈ rules) (n : ℕ) (h : 1 < n) :
    (count r (2^n-1) : ℤ) = (2^(n+1)-1)^2 := by
  have p : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  have odd : (2^n-1)%2=1 := by cases n with
    | zero => omega
    | succ n => rw [pow_succ] at p ⊢; omega
  have on (x y : ℤ) : state r (2^n-1) x y = true := by
    rw [flat r hr _ (by omega),sea]
    exact decide_eq_true ⟨by omega,.inr odd⟩
  rw [count,filter_true_of_mem (fun p _ => on p.1 p.2),card_product,Int.card_Icc]
  push_cast [show 1 ≤ 2^n by omega]
  rw [Int.toNat_of_nonneg (by have : 1 ≤ (2:ℤ)^n := one_le_pow₀ (by decide); omega),pow_succ]
  ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273385.main := by
  have sm : ∀ r ∈ insert 659 others, count r 0 = 1 ∧ count r 1 = 5 := by decide +kernel
  have c := square 659 (by decide)
  have cf (n : ℕ) (h : 1 < n) : (a n : ℤ) = 4*4^n-4*2^n+1 := by
    rw [a,c n h,pow_succ,show (4:ℤ)^n=2^n*2^n by rw [← mul_pow]; norm_num]
    ring
  have recu (n : ℕ) (h : 4 < n) : (a n : ℤ) = 7*a (n-1)-14*a (n-2)+8*a (n-3) := by
    obtain ⟨m,rfl⟩ : ∃ m,n=m+5 := ⟨n-5,by omega⟩
    simp (disch := omega) only [cf,Nat.add_sub_assoc,Nat.reduceSub,pow_add]
    ring
  refine ⟨fun r hr n => ?_,fun n h => ⟨cf n h,c n h⟩,recu,?_,fun n h => ?_⟩
  · have w : r ∈ insert 659 others := mem_insert_of_mem hr
    by_cases h : 1 < n
    · exact_mod_cast (square r (mem_insert_of_mem w) n h).trans (c n h).symm
    have v := sm 659 (by decide)
    interval_cases n
    · exact (sm r w).1.trans v.1.symm
    · exact (sm r w).2.trans v.2.symm
  · set F := PowerSeries.mk _
    rw [show F*((1-X)*(1-2*X)*(1-4*X)) =
        F-C 7*(F*X^1)+C 14*(F*X^2)-C 8*(F*X^3) by simp only [map_ofNat];ring]
    have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℤ⟦X⟧) = C (OfNat.ofNat k : ℤ) :=
      (map_ofNat C k).symm
    ext n
    simp only [F,nc,map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_C]
    by_cases h : 4 < n
    · simp (disch := omega) only [if_pos,if_neg]
      linarith [recu n h]
    · have a0 : a 0 = 1 := by decide +kernel
      have a1 : a 1 = 5 := by decide +kernel
      generalize a = f at cf a0 a1 ⊢
      interval_cases n <;> norm_num [a0,a1,cf]
  · exact_mod_cast (c n h).trans (square 5 (by decide) n h).symm
