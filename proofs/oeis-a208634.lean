import OMAStatements.S_oeis_a208634

open OMA.S_oeis_a208634 Finset PowerSeries

private abbrev R := Fin 5 → Fin 2
private def cnt (u v : R) (j : Fin 5) : ℕ :=
  (if ∃ k, k.val+1=j.val ∧ v k=v j then 1 else 0) +
  (if u j=v j then 1 else 0) +
  (if ∃ k, k.val=j.val+1 ∧ u k=v j then 1 else 0)
private def fits (u v : R) := ∀ j,cnt u v j ≤ 1
private instance : DecidableRel fits := fun u v => by unfold fits cnt;infer_instance
private abbrev chain {n} (x : Fin n → R) := ∀ i j, i.val+1=j.val → fits (x i) (x j)

private lemma bridge {n} (x : Fin n → R) : NbrCond x ↔ chain x := by
  have e (u i : Fin n) (h : u.val+1=i.val) (j) : eqNbrs x i j = cnt (x u) (x i) j := by
    have r (k : Fin n) : k.val+1=i.val ↔ k=u := by omega
    have f (p : Fin 5 → Fin n → Prop) : (∃ k l, k=u ∧ p l k) ↔ (∃ l,p l u) := by
      rw [exists_comm]
      simp
    simp only [eqNbrs,cnt,r,exists_eq_left,f]
  constructor
  · intro p i j h l
    rw [← e i j h];exact p j l
  intro p i j
  by_cases t : i.val=0
  · simp [eqNbrs,t];split <;> decide
  let u : Fin n := ⟨i.val-1,by omega⟩
  have h : u.val+1=i.val := by dsimp [u];omega
  rw [e u i h]
  exact p u i h j

private lemma first {n} (x : Fin (n+1) → R) : RowMajorNew x ↔ x 0 0=0 := by
  constructor
  · intro h
    by_contra b
    obtain ⟨i,j,y,_⟩ := h 0 0 0 (Fin.pos_of_ne_zero b)
    simp at y
  intro h i j u e
  refine ⟨0,0,?_,h.trans (by omega)⟩
  by_cases y : i=0
  · subst i
    exact .inr ⟨rfl,Fin.pos_of_ne_zero (by intro t;subst j;omega)⟩
  exact .inl (Fin.pos_of_ne_zero y)

private def Q : ℕ → R → ℕ
  | 0,_ => 1
  | n+1,p => ∑ q ∈ univ.filter (fits p),Q n q

private lemma ways (n : ℕ) (p : R) :
    (∑ x : Fin n → R, if chain (Fin.cons p x) then 1 else 0) = Q n p := by
  induction n generalizing p with
  | zero => simp [chain,Q]
  | succ n ih =>
    rw [Q,sum_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    have h (x : Fin n → R) :
        chain (Fin.cons p (Fin.cons q x)) ↔ fits p q ∧ chain (Fin.cons q x) := by
      simp only [chain,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,
        Fin.cons_succ,Nat.add_right_cancel_iff,Nat.add_one_ne_zero,false_implies,true_and]
      grind
    change (∑ x : Fin n → R, if chain (Fin.cons p (Fin.cons q x)) then 1 else 0) = _
    by_cases t : fits p q
    · rw [if_pos t,← ih]
      exact sum_congr rfl fun x _ => if_congr ((h x).trans (and_iff_right t)) rfl rfl
    simp [h,t]

private def heads := univ.filter fun p : R => p 0=0
private def A (n : ℕ) := ∑ p ∈ heads,Q n p
private lemma total (n : ℕ) : a (n+1)=A n := by
  rw [a,card_filter,← (Fin.consEquiv (fun _ => R)).sum_comp,
    Fintype.sum_prod_type,A,heads,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  change (∑ x : Fin n → R, if NbrCond (Fin.cons p x) ∧ RowMajorNew (Fin.cons p x)
    then 1 else 0) = _
  by_cases g : p 0=0
  · rw [if_pos g,← ways]
    simp [bridge,first,g]
  simp [first,g]

private instance (priority := high) (s : Finset R) (P : R → Prop) [DecidablePred P] :
    Decidable (∀ p ∈ s,P p) := Finset.decidableDforallFinset

set_option maxHeartbeats 5000000 in
private lemma step (n : ℕ) (p : R) (hp : p ∈ univ) :
    Q (n+7) p + 10*Q (n+5) p=6*Q (n+6) p+4*Q (n+4) p := by
  induction n generalizing p with
  | zero =>
    revert p
    decide +kernel
  | succ n ih =>
    have r (i) : Q i.succ p = ∑ q ∈ univ.filter (fits p),Q i q := by rw [Q]
    simp only [Nat.succ_add,r,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun q _ => ih _ (mem_univ _)

private lemma vals :
    a 1=16 ∧ a 2=47 ∧ a 3=150 ∧ a 4=494 ∧ a 5=1652 ∧ a 6=5572 ∧ a 7=18888 := by
  have f : ∀ k : Fin 7, A k.val=[16,47,150,494,1652,5572,18888][k.val]?.getD 0 := by decide +kernel
  simp_rw [← total] at f
  simpa [Fin.forall_fin_succ] using f

private lemma recA (m : ℕ) : a (m+4)+10*a (m+2)=6*a (m+3)+4*a (m+1) := by
  by_cases t : m ≤ 3
  · interval_cases m <;> norm_num [vals]
  obtain ⟨n,rfl⟩ : ∃ n,m=n+4 := ⟨m-4,by omega⟩
  have e : A (n+7)+10*A (n+5)=6*A (n+6)+4*A (n+4) := by
    simp only [A,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p _ => step n p (mem_univ _)
  rw [← total,← total,← total,← total] at e
  exact e

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208634.main := by
  constructor
  · ring_nf
    ext n
    by_cases s : n ≤ 3
    · interval_cases n <;> simp [vals,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow'] <;> norm_num
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    simp (disch:=omega) [← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_sub_assoc]
    have e := congrArg (Nat.cast (R:=ℚ)) (recA k)
    push_cast at e
    linear_combination e
  intro n h
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases t : n ≤ 3
    · interval_cases n <;> norm_num [vals] <;> ring_nf <;>
        simp only [s,show Real.sqrt 2 ^ 4 = 4 by linear_combination (Real.sqrt 2^2+2)*s] <;> ring
    obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
    have e := congrArg (Nat.cast (R:=ℝ)) (recA k)
    push_cast at e
    rw [ih (k+1) (by omega) (by omega),ih (k+2) (by omega) (by omega),
      ih (k+3) (by omega) (by omega)] at e
    have r (x : ℝ) (u : x^2=4*x-2) :
        x^(k+4)=6*x^(k+3)-10*x^(k+2)+4*x^(k+1) := by
      simp only [pow_add]
      linear_combination x^k*x*(x-2)*u
    rw [r (2-Real.sqrt 2) (by linear_combination s),r (2+Real.sqrt 2) (by linear_combination s)]
    simp only [pow_add] at e ⊢
    linear_combination e
