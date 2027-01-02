import OMAStatements.S_oeis_a026201

open OMA.S_oeis_a026201 PowerSeries

-- The left slot of an odd step has already been visited by the preceding even step.
private lemma stepAt (k q : ℕ) :
    stage (k+1) q = if stage k (k+2-(k+1)/2) = 0 then
      (if q=k+2-(k+1)/2 then k+2 else stage k q)
    else (if q=k+2+(k+1)/2 then k+2 else stage k q) := by
  simp only [stage,place,show k+2-1=k+1 by omega,ite_apply,Function.update_apply]

private lemma fill (k p : ℕ) (h : 2 ≤ p) (b : 2*p ≤ k+3) : stage k p ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [stepAt]
    by_cases e : 2*p ≤ k+3
    · specialize ih e
      split_ifs <;> omega
    · rw [show k+2-(k+1)/2=p by omega]
      split_ifs <;> omega

-- Track exactly the two congruence classes that contribute to the subsequence.
set_option maxHeartbeats 1400000 in
private lemma inv (k q : ℕ) :
    (q%3=0 → 1≤q → stage k q = if 2*q ≤ k+3 then 2*q-2 else 0) ∧
    (q%3=1 → stage k q = if 2*(q/3) ≤ k then 2*(q/3)+1 else 0) ∧
    (q%3=2 → stage k q % 3 ≠ 1) := by
  induction k generalizing q with
  | zero =>
    simp only [stage,start]
    refine ⟨fun _ _ => ?_,fun _ => ?_,fun _ => ?_⟩ <;> split_ifs <;> omega
  | succ k ih =>
    let L := k+2-(k+1)/2
    obtain ⟨hl,hm,_⟩ := ih L
    have filled : k%2=1 → stage k L ≠ 0 := fun _ => fill _ _ (by unfold L; omega) (by unfold L; omega)
    have z : stage k L = 0 → k%2=0 ∧ L%3≠1 := by
      intro hz
      have odd : k%2≠1 := fun e => filled e hz
      have : 2*(L/3) ≤ k ∨ L%3≠1 := by unfold L; omega
      constructor
      · omega
      intro h
      have := hm h
      split_ifs at this <;> omega
    have nz : stage k L ≠ 0 → k%2=0 → L%3≠0 := by
      intro hn hk he
      have := hl he (by unfold L; omega)
      rw [if_neg (by unfold L; omega)] at this
      contradiction
    obtain ⟨h0,h1,h2⟩ := ih q
    rw [stepAt]
    by_cases hz : stage k L = 0
    · rw [if_pos hz]
      obtain ⟨a,b⟩ := z hz
      unfold L at b
      refine ⟨fun h e => ?_,fun h => ?_,fun h => ?_⟩
      · rw [h0 h e]; split_ifs <;> omega
      · rw [h1 h]; split_ifs <;> omega
      · specialize h2 h; split_ifs <;> omega
    · rw [if_neg hz]
      specialize nz hz
      unfold L at nz
      refine ⟨fun h e => ?_,fun h => ?_,fun h => ?_⟩
      · rw [h0 h e]; split_ifs <;> omega
      · rw [h1 h]; split_ifs <;> omega
      · specialize h2 h; split_ifs <;> omega

private lemma val (p : ℕ) (hp : 0 < p) :
    (p%3=0 → A026166 p=2*p-2) ∧ (p%3=1 → A026166 p=2*(p/3)+1) ∧
    (p%3=2 → A026166 p%3≠1) := by
  unfold A026166
  obtain ⟨u,v,w⟩ := inv (2*p) p
  exact ⟨fun h => (u h hp).trans (if_pos (by omega)),fun h => (v h).trans (if_pos (by omega)),w⟩

-- Each block of nine positions contributes 1, 3, 6 and 9 in order.
private def pos (m : ℕ) := if m%4=0 then 9*(m/4)+1 else 3*(m-m/4)

private lemma positions : Nat.nth (fun p => 1 ≤ p ∧ A026166 p % 3 = 1) = pos := by
  have mono : StrictMono pos := by
    apply strictMono_nat_of_lt_succ
    intro m
    unfold pos
    split_ifs <;> omega
  have ran : Set.ofPred (fun p => 1 ≤ p ∧ A026166 p % 3 = 1) = Set.range pos := by
    ext p
    change 1 ≤ p ∧ A026166 p % 3 = 1 ↔ ∃ m, pos m=p
    constructor
    · rintro ⟨hp,h⟩
      obtain ⟨e,f,g⟩ := val p hp
      by_cases a : p%3=0
      · exact ⟨p/3+(p-1)/9,by unfold pos; split <;> omega⟩
      · exact ⟨4*(p/9),by unfold pos; split <;> omega⟩
    · rintro ⟨m,rfl⟩
      have hp : 0 < pos m := by unfold pos; split <;> omega
      obtain ⟨e,f,_⟩ := val _ hp
      refine ⟨hp,?_⟩
      unfold pos at *
      split_ifs at * <;> omega
  have inf := ran.symm ▸ Set.infinite_range_of_injective mono.injective
  exact (StrictMono.range_inj (Nat.nth_strictMono inf) mono).mp ((Nat.range_nth_of_infinite inf).trans ran)

private lemma value (k : ℕ) (h : 1≤k) : A026200 k =
    if (k-1)%4=0 then 2*((k-1)/4)+1 else 2*((k-1)-(k-1)/4) := by
  unfold A026200
  rw [positions]
  obtain ⟨e,f,_⟩ := val (pos (k-1)) (by unfold pos; split <;> omega)
  unfold pos at *
  split_ifs at * <;> omega

private lemma indexOf (n : ℕ) (h : 1≤n) :
    a n = if n%2=1 then 2*n-1 else n/2+(n-2)/6+1 := by
  unfold a
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by split <;> omega,?_⟩
    rw [value _ (by split <;> omega)]
    split_ifs <;> omega
  · rintro k ⟨hk,hk'⟩
    rw [value k hk] at hk'
    split_ifs at * <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a026201.main := by
  have recu (n : ℕ) (h : 8 < n) : (a n : ℤ) = a (n-2) + a (n-6) - a (n-8) := by
    simp (disch := omega) only [indexOf]
    split_ifs <;> omega
  refine ⟨?_,recu⟩
  set F := mk _
  rw [show F*((1-X)^2*(1+X)^2*(1-X+X^2)*(1+X+X^2)) =
      F-F*X^2-F*X^6+F*X^8 by ring, mul_add]
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℤ⟦X⟧) = C (OfNat.ofNat k : ℤ) :=
    (map_ofNat C k).symm
  rw [show X*(1+2*X+4*X^2+X^3+4*X^4+X^5 : ℤ⟦X⟧) =
    X+2*X^2+4*X^3+X^4+4*X^5+X^6 by ring,show X*(3*X^6 : ℤ⟦X⟧)=3*X^7 by ring]
  ext n
  simp only [F,nc,map_add,map_sub,coeff_mul_X_pow',coeff_mk,coeff_X,coeff_X_pow,coeff_C]
  by_cases h : 8 < n
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recu n h]
  · interval_cases n <;> norm_num [indexOf]
