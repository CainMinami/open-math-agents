import OMAReductions.R_oeis_a006370_R3

-- Credit: @retiredrats
-- Source: https://oeis.org/A006370.
-- The affine calculation is the classical principle behind the cycle
-- formula of Bohm and Sontacchi (see J. C. Lagarias, The 3x+1 problem
-- and its generalizations, 1985). A true letter absorbs two ordinary
-- steps, a false letter one. All inequalities compare integers.

namespace OMA.R_oeis_a006370_R3_H1_R1
open OMA.S_oeis_a006370 Function


lemma append_rule (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) (u v : List Bool) :
    (E (u++v)).1 = (E v).1*(E u).1 ∧
    (E (u++v)).2 = (E v).1*(E u).2 + 2^u.length*(E v).2 := by
  induction u with
  | nil => simp [hn]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append,List.length_cons,hc,ih.1,ih.2,
      Bool.false_eq_true,if_false,if_true,pow_succ] <;> constructor <;> first | trivial | ring

lemma join_rule (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) {u v : List Bool} {x y z : ℕ}
    (hu : (E u).1*x+(E u).2 = 2^u.length*y)
    (hv : (E v).1*y+(E v).2 = 2^v.length*z) :
    (E (u++v)).1*x+(E (u++v)).2 = 2^(u++v).length*z := by
  obtain ⟨ha,hb⟩ := append_rule E hn hc u v
  rw [ha,hb,List.length_append,pow_add]
  calc (E v).1*(E u).1*x+((E v).1*(E u).2 + 2^u.length*(E v).2) =
        (E v).1*((E u).1*x+(E u).2)+2^u.length*(E v).2 := by ring
    _ = 2^u.length*((E v).1*y+(E v).2) := by rw [hu];ring
    _ = _ := by rw [hv];ring

lemma zero_offset (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) (w : List Bool) :
    (E w).2 = 0 → (E w).1 = 1 := by
  induction w with
  | nil => simp [hn]
  | cons b w ih =>
    cases b <;> rw [hc] <;> simp only [Bool.false_eq_true, if_false,if_true] <;> omega

lemma prepend_rule (E : List Bool → ℕ × ℕ)
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) {x y z : ℕ} {b : Bool} {w : List Bool}
    (step : (if b then 3*x+1 else x) = 2*z)
    (h : (E w).1*z+(E w).2 = 2^w.length*y) :
    (E (b::w)).1*x+(E (b::w)).2 = 2^(b::w).length*y := by
  rw [hc,List.length_cons,pow_succ]
  have mul := congrArg ((E w).1 * ·) step
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at mul ⊢ <;> linarith only [mul,h]

lemma consume {x y k : ℕ} (hy : Odd y) (hp : 0 < k) (he : collatzStep^[k] x = y) :
    ∃ (b : Bool) (d z : ℕ), 0<d ∧ d≤k ∧ collatzStep^[d] x = z ∧
      (if b then 3*x+1 else x) = 2*z := by
  by_cases ev : Even x
  · exact ⟨false,1,x/2,by omega,hp,by rw [iterate_one,collatzStep,if_pos ev],
      by have := Nat.even_iff.mp ev;simpa using (show x=2*(x/2) by omega)⟩
  have h := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ev)
  have ey := Nat.odd_iff.mp hy
  have hk : 2 ≤ k := by
    by_contra! hsmall
    have ke : k=1 := by omega
    rw [ke,iterate_one,collatzStep,if_neg ev] at he
    omega
  refine ⟨true,2,(3*x+1)/2,by decide,hk,?_,?_⟩
  · have odd : collatzStep x = 3*x+1 := if_neg ev
    rw [iterate_succ_apply',iterate_one,odd,collatzStep,
      if_pos (Nat.even_iff.mpr (by omega))]
  · simp only [if_true]
    omega

/-- Encode a first-return segment to an odd minimum. Every interior
split visits a strictly larger integer. -/
lemma pack (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) {x y k : ℕ} (hy : Odd y) (he : collatzStep^[k] x = y)
    (strict : ∀ j : ℕ, 0 < j → j < k → y < collatzStep^[j] x) :
    ∃ w : List Bool, (w = [] ↔ k=0) ∧ (E w).1*x+(E w).2 = 2^w.length*y ∧
      ∀ u v : List Bool, w = u++v → u ≠ [] → v ≠ [] →
      ∃ z : ℕ, y<z ∧ (E u).1*x+(E u).2 = 2^u.length*z ∧
        (E v).1*z+(E v).2 = 2^v.length*y := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases kp : k=0
    · subst k
      change x=y at he
      exact ⟨[],by simp,by simp [he,hn],by simp⟩
    obtain ⟨b,d,z,dp,dk,step,half⟩ := consume hy (by omega) he
    have move (j : ℕ) : collatzStep^[j] z = collatzStep^[j+d] x := by
      rw [iterate_add_apply,step]
    have tail : collatzStep^[k-d] z = y := by rw [move,Nat.sub_add_cancel dk,he]
    have higher (j : ℕ) (hj : 0<j) (jb : j<k-d) : y<collatzStep^[j] z := by
      rw [move]
      exact strict _ (by omega) (by omega)
    obtain ⟨w,empty,tot,cuts⟩ := ih (k-d) (by omega) tail higher
    refine ⟨b::w,by simp [kp],prepend_rule E hc half tot,?_⟩
    intro u v eq un vn
    rcases List.cons_eq_append_iff.mp eq with h | ⟨u',rfl,hw⟩
    · exact (un h.1).elim
    by_cases e : u' = []
    · subst u'
      rw [List.nil_append] at hw
      subst v
      have hpos : d<k := by have := mt empty.mpr vn;omega
      have high : y<z := by rw [← step];exact strict d dp hpos
      exact ⟨z,high,prepend_rule E hc half
        (show (E []).1*z+(E []).2 = 2^(([] : List Bool).length)*z by simp [hn]),tot⟩
    obtain ⟨a,ha,left,right⟩ := cuts u' v hw e vn
    exact ⟨a,ha,prepend_rule E hc half left,right⟩


/-- Under a cyclic rotation the offset is multiplied by the ratio
of the new base point to the old base point. -/
lemma rotate_rule (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) {w u v : List Bool} {m z : ℕ}
    (split : w=u++v) (hu : (E u).1*m+(E u).2 = 2^u.length*z)
    (hv : (E v).1*z+(E v).2 = 2^v.length*m) :
    (2^w.length-(E w).1)*z = (E (v++u)).2 := by
  have r := join_rule E hn hc hv hu
  have eq : (E (v++u)).1 = (E w).1 := by
    rw [split,(append_rule E hn hc u v).1,(append_rule E hn hc v u).1,Nat.mul_comm]
  have len : (v++u).length = w.length := by
    rw [split,List.length_append,List.length_append,Nat.add_comm]
  rw [eq,len] at r
  rw [Nat.sub_mul]
  omega

lemma pos_denominator (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) {w : List Bool} {m : ℕ}
    (hw : w ≠ []) (hm : 0 < m)
    (he : (E w).1*m+(E w).2 = 2^w.length*m) :
    (E w).1 < 2^w.length ∧ (2^w.length-(E w).1)*m = (E w).2 := by
  have hpos : 0 < (E w).2 := by
    by_contra! hn'
    have e := zero_offset E hn hc w (by omega)
    rw [e,one_mul] at he
    have wt : 0 < w.length := List.length_pos_iff.mpr hw
    have h : (2:ℕ)^0 < 2^w.length := Nat.pow_lt_pow_right (by decide) wt
    have := Nat.mul_lt_mul_of_pos_right h hm
    rw [pow_zero,one_mul] at this
    omega
  exact ⟨Nat.lt_of_mul_lt_mul_right (by omega : (E w).1*m < 2^w.length*m),
    by rw [Nat.sub_mul];omega⟩

/-- A positive fixed point determines all its parity choices just
from the integer equality for the full word. -/
lemma decode_step {A B z y : ℕ} (ha : Odd A) (eq : A*z + 2*B = 2*y) :
    Even z ∧ A*(z/2)+B=y := by
  have he : Even (A*z) := Nat.even_iff.mpr (by omega)
  have ev := (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr ha)
  refine ⟨ev,?_⟩
  have zz : z=2*(z/2) := by have := Nat.even_iff.mp ev;omega
  have hh : 2*(A*(z/2)+B) = 2*y := by
    calc 2*(A*(z/2)+B) = A*(2*(z/2))+2*B := by ring
      _ = _ := by rw [← zz,eq]
  omega

lemma multiplier_odd (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) (w : List Bool) : Odd (E w).1 := by
  induction w with
  | nil => rw [hn];exact odd_one
  | cons b w ih =>
    rw [hc]
    cases b
    · exact ih
    · exact (show Odd (3:ℕ) from ⟨1,rfl⟩).mul ih

lemma unpack (E : List Bool → ℕ × ℕ) (hn : E [] = (1,0))
    (hc : ∀ b w, E (b::w) = if b then (3*(E w).1,(E w).1+2*(E w).2)
      else ((E w).1,2*(E w).2)) {x y : ℕ} (w : List Bool)
    (eq : (E w).1*x+(E w).2 = 2^w.length*y) :
    ∃ k : ℕ, (w ≠ [] → 0<k) ∧ collatzStep^[k] x = y ∧
      ∀ i : ℕ, i<k → ∃ (u v : List Bool) (z : ℕ),
        w = u++v ∧ z ≤ collatzStep^[i] x ∧
        (E u).1*x+(E u).2 = 2^u.length*z ∧ (E v).1*z+(E v).2 = 2^v.length*y := by
  induction w generalizing x with
  | nil =>
    simp [hn] at eq
    exact ⟨0,by simp,eq,by simp⟩
  | cons b w ih =>
    have start : (E w).1*(if b then 3*x+1 else x)+2*(E w).2 = 2*(2^w.length*y) := by
      rw [hc,List.length_cons,pow_succ] at eq
      cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at eq ⊢ <;> linarith only [eq]
    obtain ⟨even,tail⟩ := decode_step (multiplier_odd E hn hc w) start
    let d : ℕ := if b then 2 else 1
    let a := (if b then 3*x+1 else x)/2
    have half : (if b then 3*x+1 else x) = 2*a := by
      unfold a
      exact (Nat.mul_div_cancel' (even_iff_two_dvd.mp even)).symm
    have dp : 0<d := by unfold d;split <;> decide
    have step : collatzStep^[d] x = a := by
      cases b
      · change collatzStep x = x/2
        exact if_pos even
      · have ex : ¬Even x := by
          change Even (3*x+1) at even
          have := Nat.even_iff.mp even
          rw [Nat.even_iff]
          omega
        have hx : collatzStep x = 3*x+1 := if_neg ex
        change collatzStep (collatzStep x) = (3*x+1)/2
        rw [hx]
        exact if_pos even
    obtain ⟨k,_,last,inside⟩ := ih (x:=a) tail
    refine ⟨k+d,fun _ => by omega,by rw [iterate_add_apply,step,last],?_⟩
    intro i hi
    by_cases il : i<d
    · have lower : x ≤ collatzStep^[i] x := by
        cases b
        · have i0 : i=0 := by change i<1 at il;omega
          rw [i0,iterate_zero_apply]
        · change i<2 at il
          change Even (3*x+1) at even
          have := Nat.even_iff.mp even
          have ex : ¬Even x := by rw [Nat.even_iff];omega
          rcases show i=0 ∨ i=1 by omega with rfl|rfl
          · exact le_rfl
          · rw [iterate_one,collatzStep,if_neg ex];omega
      exact ⟨[],b::w,x,rfl,lower,by simp [hn],eq⟩
    obtain ⟨u,v,z,split,low,left,right⟩ := inside (i-d) (by omega)
    refine ⟨b::u,v,z,by rw [List.cons_append,split],?_,prepend_rule E hc half left,right⟩
    rw [← step,← iterate_add_apply,Nat.sub_add_cancel (by omega : d ≤ i)] at low
    exact low


/-- A positive proper rotation means a split into two nonempty pieces.
Only the least offset of a primitive cyclic word is tested. -/
def H1 : Prop :=
  ∀ w : List Bool, w ≠ [] →
    let E := fun u : List Bool => u.foldr
      (fun b (v : ℕ × ℕ) => if b then (3*v.1,v.1+2*v.2) else (v.1,2*v.2)) (1,0)
    (E w).1 < 2^w.length →
    (∀ u v : List Bool, w=u++v → u≠[] → v≠[] → (E w).2 < (E (v++u)).2) →
    (2^w.length-(E w).1) ∣ (E w).2 →
    (E w).2 ≤ (2^w.length-(E w).1)*120000

lemma first_cycle {x : ℕ} (hx : 0 < x) (hb : ¬ReachesOne x)
    (ret : ∃ p : ℕ, 0<p ∧ collatzStep^[p] x = x) :
    ∃ m k : ℕ, 1 < m ∧ 0<k ∧ collatzStep^[k] m = m ∧
      (∀ j : ℕ, m ≤ collatzStep^[j] m) ∧
      (∀ j : ℕ, 0<j → j<k → m < collatzStep^[j] m) := by
  classical
  have bad : ∃ m : ℕ, 0 < m ∧ ¬ReachesOne m ∧ ∃ p : ℕ, 0<p ∧ collatzStep^[p] m = m :=
    ⟨x,hx,hb,ret⟩
  let m := Nat.find bad
  have data : 0 < m ∧ ¬ReachesOne m ∧ ∃ p : ℕ, 0<p ∧ collatzStep^[p] m = m := Nat.find_spec bad
  obtain ⟨hm,bm,returnWitness⟩ := data
  let k := Nat.find returnWitness
  have per : 0<k ∧ collatzStep^[k] m = m := Nat.find_spec returnWitness
  have m1 : 1 < m := by
    by_contra! h
    exact bm ⟨0,by rw [iterate_zero_apply];omega⟩
  have lo (j : ℕ) : m ≤ collatzStep^[j] m := by
    apply Nat.find_min' bad
    refine ⟨?_,?_,k,per.1,?_⟩
    · induction j with
      | zero => exact hm
      | succ j ih =>
        rw [iterate_succ_apply',collatzStep]
        split
        · rename_i he
          have := Nat.even_iff.mp he
          omega
        · omega
    · rintro ⟨i,hi⟩
      exact bm ⟨i+j,by rw [iterate_add_apply,hi]⟩
    · rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,per.2]
  refine ⟨m,k,m1,per.1,per.2,lo,?_⟩
  intro j hp hj
  exact (lo j).lt_of_ne (fun h => Nat.find_min returnWitness hj ⟨hp,h.symm⟩)

lemma possible_minimum {m k : ℕ} (hm : 1 < m) (hk : 0<k) (hc : collatzStep^[k] m = m)
    (lo : ∀ j : ℕ, m ≤ collatzStep^[j] m) :
    Odd m ∧ (m%12=7 ∨ m%12=11) := by
  have e : ¬Even m := by
    intro even
    have h := lo 1
    rw [iterate_one,collatzStep,if_pos even] at h
    omega
  have h4 : m%4=3 := by
    have h := lo 3
    simp only [iterate_succ_apply',iterate_zero_apply,collatzStep,Nat.even_iff] at h
    have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp e)
    split_ifs at h <;> omega
  have h3 (j : ℕ) : ¬3 ∣ collatzStep^[j+1] m := by
    induction j with
    | zero => rw [iterate_one,collatzStep,if_neg e];omega
    | succ j ih =>
      rw [iterate_succ_apply',collatzStep]
      split
      · rename_i ev
        have := Nat.even_iff.mp ev
        omega
      · omega
  have h := h3 (k-1)
  rw [Nat.sub_add_cancel hk,hc] at h
  exact ⟨Nat.not_even_iff_odd.mp e,by omega⟩

lemma bounded_cycle (small : H1) {m k : ℕ} (hm : 1 < m) (hk : 0<k)
    (ho : Odd m) (hc : collatzStep^[k] m = m)
    (strict : ∀ j : ℕ, 0 < j → j < k → m < collatzStep^[j] m) :
    m ≤ 120000 := by
  let E := fun u : List Bool => u.foldr
    (fun b (v : ℕ × ℕ) => if b then (3*v.1,v.1+2*v.2) else (v.1,2*v.2)) (1,0)
  obtain ⟨w,empty,eq,cuts⟩ := pack E rfl (fun _ _ => rfl) ho hc strict
  have hw : w ≠ [] := mt empty.mp hk.ne'
  obtain ⟨den,eqm⟩ := pos_denominator E rfl (fun _ _ => rfl) hw (by omega) eq
  have dp : 0 < 2^w.length-(E w).1 := by omega
  have least (u v : List Bool) (e : w=u++v) (un : u≠[]) (vn : v≠[]) :
      (E w).2 < (E (v++u)).2 := by
    obtain ⟨z,mz,hu,hv⟩ := cuts u v e un vn
    have hr := rotate_rule E rfl (fun _ _ => rfl) e hu hv
    rw [← hr,← eqm]
    exact Nat.mul_lt_mul_of_pos_left mz dp
  have f : (E w).2 ≤ (2^w.length-(E w).1)*120000 :=
    small w hw den least ⟨m,eqm.symm⟩
  rw [← eqm] at f
  exact Nat.le_of_mul_le_mul_left f dp

lemma no_one {m k : ℕ} (hm : 1 < m) (hk : 0<k) (hc : collatzStep^[k] m = m)
    (lo : ∀ i : ℕ, i<k → m ≤ collatzStep^[i] m) : ¬ReachesOne m := by
  rintro ⟨i,h⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases il : i<k
    · have := lo i il
      omega
    · apply ih (i-k) (by omega)
      calc collatzStep^[i-k] m = collatzStep^[i-k] (collatzStep^[k] m) := by rw [hc]
        _ = 1 := by rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : k ≤ i),h]

theorem reverse_direction (cycles : OMA.R_oeis_a006370_R3.H1) : H1 := by
  intro w hw
  let E := fun u : List Bool => u.foldr
    (fun b (v : ℕ × ℕ) => if b then (3*v.1,v.1+2*v.2) else (v.1,2*v.2)) (1,0)
  change (E w).1 < 2^w.length →
    (∀ u v : List Bool, w=u++v → u≠[] → v≠[] → (E w).2 < (E (v++u)).2) →
    (2^w.length-(E w).1) ∣ (E w).2 → (E w).2 ≤ (2^w.length-(E w).1)*120000
  intro den least div
  obtain ⟨m,eq⟩ := div
  have dp : 0 < 2^w.length - (E w).1 := by omega
  by_contra! high
  rw [eq] at high
  have hm : 1 < m := by have := Nat.lt_of_mul_lt_mul_left high;omega
  have e : (E w).1*m+(E w).2 = 2^w.length*m := by
    have := Nat.mul_le_mul_right m den.le
    rw [eq,Nat.sub_mul]
    omega
  obtain ⟨k,pos,hc,visits⟩ := unpack E rfl (fun _ _ => rfl) w e
  have hk := pos hw
  have lo (i : ℕ) (hi : i<k) : m ≤ collatzStep^[i] m := by
    obtain ⟨u,v,z,split,le,hu,hv⟩ := visits i hi
    have rot : (E w).2 ≤ (E (v++u)).2 := by
      by_cases un : u=[]
      · simp [split,un]
      by_cases vn : v=[]
      · simp [split,vn]
      exact (least u v split un vn).le
    have r := rotate_rule E rfl (fun _ _ => rfl) split hu hv
    rw [← r,eq] at rot
    exact (Nat.le_of_mul_le_mul_left rot dp).trans le
  exact no_one hm hk hc lo (cycles m (by omega) ⟨k,hk,hc⟩)

/- The only possible residues of a nontrivial least cycle element are
7 and 11 modulo 12. Check descent directly, with 210 as the step cap. -/
set_option maxHeartbeats 9000000 in
lemma finite_descent (r : ℕ) (hr : r = 7 ∨ r = 11) :
    ∀ (i : Fin 100) (j : Fin 100),
      let m := 12*(100*i.val+j.val)+r
      Nat.rec (motive := fun _ => ℕ → Bool)
        (fun z => decide (z < m)) (fun _ f z => (z < m) || f
          (if z%2=0 then z/2 else 3*z+1)) 210 m = true := by
  rcases hr with rfl|rfl <;> decide +kernel

lemma cert_sound (m d z : ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun z => decide (z < m)) (fun _ f z => (z < m) || f
        (if z%2=0 then z/2 else 3*z+1)) d z = true) :
    ∃ j : ℕ, collatzStep^[j] z < m := by
  induction d generalizing z with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ d ih =>
    change ((z < m) || Nat.rec (motive := fun _ => ℕ → Bool)
      (fun z => decide (z < m)) (fun _ f z => (z < m) || f
        (if z%2=0 then z/2 else 3*z+1)) d (if z%2=0 then z/2 else 3*z+1)) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,of_decide_eq_true h⟩
    · obtain ⟨j,hj⟩ := ih _ h
      exact ⟨j+1,by simpa only [iterate_succ_apply,collatzStep,Nat.even_iff] using hj⟩

/-- Finite descent for the two possible residue classes. -/
def H2 : Prop :=
  ∀ m : ℕ, m ≤ 120000 → (m%12=7 ∨ m%12=11) →
    ∃ i : ℕ, collatzStep^[i] m < m

lemma certified_descent : H2 := by
  intro m hm hr
  have idx : 12*(100*(m/12/100) + (m/12)%100) + m%12 = m := by omega
  have v := finite_descent (m%12) hr ⟨m/12/100,by omega⟩ ⟨(m/12)%100,by omega⟩
  dsimp only at v
  rw [idx] at v
  exact cert_sound m 210 m v


theorem forward_direction (small : H1) (local_check : H2) :
    OMA.R_oeis_a006370_R3.H1 := by
  intro n hn ret
  by_contra bad
  obtain ⟨m,k,hm,hk,cycle,lo,strict⟩ := first_cycle hn bad ret
  obtain ⟨odd,hr⟩ := possible_minimum hm hk cycle lo
  have bound := bounded_cycle small hm hk odd cycle strict
  obtain ⟨i,lt⟩ := local_check m bound hr
  exact (lo i).not_gt lt

theorem arithmetic_equivalence : OMA.R_oeis_a006370_R3.H1 ↔ H1 :=
  ⟨reverse_direction,fun h => forward_direction h certified_descent⟩

theorem main : H1 → H2 → OMA.R_oeis_a006370_R3.H1 := forward_direction

end OMA.R_oeis_a006370_R3_H1_R1
