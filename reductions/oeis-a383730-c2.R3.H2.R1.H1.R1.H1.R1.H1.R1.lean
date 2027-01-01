import OMAReductions.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H1_R1

/-!
# A383730. Bounded prediction from an accepted proposal

Credit to @al5ar8. Source https://oeis.org/A383730 by Markel Zubia.

Rows are indexed from zero. U is the position offset in units of quarters.
P stays constant until another preferred move is accepted. Theorems below
give a uniform horizon of the rest of the current row and nine further
rows for all first arrivals at that phase, with at most three isolated
first arrivals. The coverage test uses only the prefix at the acceptance,
the accepted value and the arithmetic of future step lengths.

In each open estimate choose one direction e from the center P/4.
FilledArm means the schedule covers that whole side out to radius R.
Initial selects sites on this side that were missing at the start of
the phase and have absolute value below 9R/2.
-/
namespace OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3
open OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1 Finset

/-- Relative spread of the initially vacant sites on a covered side. -/
def H1 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
  let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
  let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
    (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
  let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
  let P := fun n : ℕ => 4*a n-U n
  let Mark := fun (q i : ℕ) (z : ℤ) =>
    z ∈ pre q ∨ ∃ j : ℕ, q < j ∧ j ≤ i ∧ 4*z=P (q+1)+U j
  let Schedule := fun q n : ℕ =>
    ∀ i, q < i → i ≤ n → ∃ z, 4*z=P (q+1)+J i ∧ Mark q i z
  let Covered := fun (q : ℕ) (z : ℤ) => z ∈ pre q ∨
    ∃ n, q ≤ n ∧ n < T (frame q+10) ∧ Schedule q n ∧ 4*z=P (q+1)+U (n+1)
  let D := fun (q : ℕ) (e z : ℤ) => e*(4*z-P (q+1))
  let FilledArm := fun (q R : ℕ) (e : ℤ) =>
    (e=1 ∨ e = -1) ∧ P (q+1) ≠ P q ∧ frame q+1 ≤ R ∧ R ≤ frame q+10 ∧
    ∀ z : ℤ, 0 ≤ D q e z → D q e z ≤ 4*R → Covered q z
  let Initial := fun (q R : ℕ) (e z : ℤ) =>
    z ∉ pre q ∧ 0 ≤ D q e z ∧ D q e z ≤ 4*R ∧ 2*|z| < 9*R
  ∃ b, ∀ q, b ≤ frame q → ∀ R e, FilledArm q R e →
    ∀ y w, Initial q R e y → Initial q R e w → 2*D q e y ≤ 3*D q e w

/-- An opposite gap survives, with room for the nearest initial vacancy
on the covered side and half its displacement again. -/
def H2 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
  let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
  let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
    (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
  let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
  let P := fun n : ℕ => 4*a n-U n
  let Mark := fun (q i : ℕ) (z : ℤ) =>
    z ∈ pre q ∨ ∃ j : ℕ, q < j ∧ j ≤ i ∧ 4*z=P (q+1)+U j
  let Schedule := fun q n : ℕ =>
    ∀ i, q < i → i ≤ n → ∃ z, 4*z=P (q+1)+J i ∧ Mark q i z
  let Covered := fun (q : ℕ) (z : ℤ) => z ∈ pre q ∨
    ∃ n, q ≤ n ∧ n < T (frame q+10) ∧ Schedule q n ∧ 4*z=P (q+1)+U (n+1)
  let D := fun (q : ℕ) (e z : ℤ) => e*(4*z-P (q+1))
  let FilledArm := fun (q R : ℕ) (e : ℤ) =>
    (e=1 ∨ e = -1) ∧ P (q+1) ≠ P q ∧ frame q+1 ≤ R ∧ R ≤ frame q+10 ∧
    ∀ z : ℤ, 0 ≤ D q e z → D q e z ≤ 4*R → Covered q z
  let Initial := fun (q R : ℕ) (e z : ℤ) =>
    z ∉ pre q ∧ 0 ≤ D q e z ∧ D q e z ≤ 4*R ∧ 2*|z| < 9*R
  ∃ b, ∀ q, b ≤ frame q → ∀ R e, FilledArm q R e →
    (∃ y, Initial q R e y) → ∃ w z, Initial q R e w ∧ ¬Covered q z ∧
      D q e z ≤ 0 ∧ 3*D q e w-2*D q e z ≤ 8*R

lemma locate :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    ∀ n, T (frame n) ≤ n ∧ n < T (frame n+1) := by
  intro T frame n
  have inc : StrictMono T := tri_inc
  refine ⟨Nat.findGreatest_spec (P := fun r => T r ≤ n) (Nat.zero_le _) (by simp [T]),?_⟩
  by_contra! h
  have u : frame n+1 ≤ frame n :=
    Nat.le_findGreatest (P := fun r => T r ≤ n) ((inc.id_le _).trans h) h
  omega

lemma in_frame :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    ∀ m i, i ≤ m → frame (T m+i) = m := by
  intro T frame m i hi
  have inc : StrictMono T := tri_inc
  have succ (k : ℕ) : T (k+1)=T k+(k+1) := tri_step k
  have interval : T (frame (T m+i)) ≤ T m+i ∧ T m+i < T (frame (T m+i)+1) := locate _
  have a := inc.lt_iff_lt.mp (show T m < T (frame (T m+i)+1) by omega)
  have b := inc.lt_iff_lt.mp (show T (frame (T m+i)) < T (m+1) by rw [succ]; omega)
  omega

lemma row_offset :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    ∀ m i, i ≤ m+1 → U (T m+i) =
      (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) - (-1 : ℤ)^(T m)*(1-2*u m) := by
  intro T frame u U m i hi
  rcases lt_or_eq_of_le hi with lt|rfl
  · have f : frame (T m+i)=m := in_frame m i (by omega)
    unfold U
    rw [f,Nat.add_sub_cancel_left]
  · have succ : T (m+1)=T m+(m+1) := tri_step m
    have f : frame (T m+(m+1))=m+1 := by
      rw [←succ]
      simpa only [add_zero] using (show frame (T (m+1)+0)=m+1 from in_frame _ _ (by omega))
    have ends : 4*a (T m+(m+1)) - (-1 : ℤ)^(T m+(m+1))*(2*((m+1 : ℕ) : ℤ)+1) +
        (-1 : ℤ)^(T m)*(1-2*u m)=2*(2*a (T (m+1))-(-1 : ℤ)^(T (m+1))*u (m+1)) :=
      (phase_ends m).2
    unfold U
    rw [f,←succ,Nat.sub_self,Nat.cast_zero]
    rw [←succ] at ends
    linear_combination ends

lemma offset_bound :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    ∀ n, |U (n+1)| ≤ 4*((frame n : ℤ)+1) := by
  intro T frame u U n
  let m := frame n
  let i := n-T m
  have h : T m ≤ n ∧ n < T (m+1) := locate n
  have st : T (m+1)=T m+(m+1) := tri_step m
  have e : T m+i=n := Nat.add_sub_of_le h.1
  have eq : U (T m+(i+1))=(-1 : ℤ)^(T m+(i+1))*(2*((i+1 : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T m)*(1-2*u m) := row_offset m (i+1) (by omega)
  rw [← Nat.add_assoc,e] at eq
  change |U (n+1)| ≤ 4*((m : ℤ)+1)
  rw [eq,abs_le]
  unfold u
  split <;> rcases neg_one_pow_eq_or ℤ (n+1) with s|s <;>
    rcases neg_one_pow_eq_or ℤ (T m) with t|t <;>
      rw [s,t] <;> simp only [one_mul,neg_one_mul] <;> omega

/-- At an odd step k, reflect across the start of the row. The minimum
in d also handles the two possible steps at the far boundary. -/
lemma reflected_slot :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    ∀ m k, 1 ≤ m → k ≤ m+1 → k%2=1 →
      U (T m-min (k+1) (2*m-k)) = U (T m+k) := by
  intro T frame u U
  have succ (r : ℕ) : T (r+1)=T r+(r+1) := tri_step r
  have expand (m i : ℕ) (h : i ≤ m+1) : U (T m+i) =
      (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) - (-1 : ℤ)^(T m)*(1-2*u m) := row_offset m i h
  have prev (m l : ℕ) (hm : 1 ≤ m) (h : l ≤ m) :
      U (T m)-U (T m-l) =
        (-1 : ℤ)^(T m)*(if l%2=0 then 2*(l : ℤ) else 4*m-2*l+2) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let j := r+1-l
    have tm : T (r+1) = T r+j+l := by rw [succ]; unfold j; omega
    have tj : T (r+1)-l = T r+j := by omega
    have s := congrArg (fun n => (-1 : ℤ)^n) tm
    change (-1 : ℤ)^(T (r+1)) = (-1 : ℤ)^(T r+j+l) at s
    rw [pow_add] at s
    have e : (r : ℤ)+1 = j + (l : ℤ) := by unfold j; omega
    rw [tj,expand r j (by omega),succ,expand r (r+1) le_rfl,←succ,s]
    push_cast
    rw [e]
    rcases Nat.even_or_odd l with ⟨v,hv⟩|⟨v,hv⟩
    · rw [if_pos (by omega),show l=2*v by omega,pow_mul]
      norm_num
      ring
    · rw [if_neg (by omega),show l=2*v+1 by omega,pow_succ (-1 : ℤ) (2*v),pow_mul]
      norm_num
      ring
  intro m k hm hk odd
  let d := min (k+1) (2*m-k)
  have hd : d ≤ m := by unfold d; omega
  have eq : (if d%2=0 then 2*(d : ℤ) else 4*m-2*d+2) = 2*k+2 := by
    unfold d
    split <;> omega
  have a := prev m d hm hd
  rw [eq] at a
  have b : U (T m)-U (T m+k)=(-1 : ℤ)^(T m)*(2*k+2) := by
    have g := expand m 0 (by omega)
    rw [add_zero] at g
    have p : (-1 : ℤ)^k = -1 := by
      rw [show k=2*(k/2)+1 by omega,pow_succ,pow_mul]
      norm_num
    rw [g,expand m k hk,pow_add,p]
    push_cast
    ring
  change U (T m-d)=U (T m+k)
  omega

/-- An even landing offset was tested by an earlier proposal. Choosing
the row by a congruence modulo six limits the lag to nine rows. -/
lemma previous_test :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
    ∀ m k : ℕ, 20 ≤ m → k ≤ m+1 → 0 < k → k%2=0 →
      ∃ r j, m ≤ r+9 ∧ r ≤ m ∧ j ≤ r ∧ T r+j+1 < T m+k ∧ J (T r+j)=U (T m+k) := by
  intro T frame u U J
  have T_mono : StrictMono T := tri_inc
  have T_succ (r : ℕ) : T (r+1)=T r+(r+1) := tri_step r
  have expand (m i : ℕ) (h : i ≤ m+1) : U (T m+i) =
      (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) - (-1 : ℤ)^(T m)*(1-2*u m) := row_offset m i h
  have row_sign_forward (m : ℕ) :
      (-1 : ℤ)^(T (m+4)) = (-1 : ℤ)^(T m) := by
    have h : T (m+4)=T m+2*(2*m+5) := by
      rw [show m+4=m+1+1+1+1 by omega,T_succ,T_succ,T_succ,T_succ]
      omega
    rw [h,pow_add,pow_mul]
    norm_num

  have shift_sign (m r : ℕ) (gap : m=r ∨ m=r+4 ∨ m=r+8) :
      (-1 : ℤ)^(T m) = (-1 : ℤ)^(T r) := by
    rcases gap with e|e|e
    · rw [e]
    · rw [e,row_sign_forward]
    · rw [e,show r+8=r+4+4 by omega,row_sign_forward,row_sign_forward]

  have row_sign_back (m r : ℕ) (odd : m%2=1)
      (gap : m=r+1 ∨ m=r+5 ∨ m=r+9) :
      (-1 : ℤ)^(T m) = -(-1 : ℤ)^(T r) := by
    rw [shift_sign m (r+1) (by omega),T_succ,pow_add]
    have p : (-1 : ℤ)^(r+1) = -1 := by
      rw [show r+1=2*(r/2)+1 by omega,pow_succ,pow_mul]
      norm_num
    rw [p,mul_neg_one]

  have site_even (m k : ℕ) (hk : k ≤ m+1) (even : k%2=0) :
      U (T m+k)=2*(-1 : ℤ)^(T m)*(u m+k) := by
    have a : (-1 : ℤ)^k=1 := by rw [show k=2*(k/2) by omega,pow_mul]; norm_num
    rw [expand m k hk,pow_add,a]
    ring
  have proposal_offset (r j : ℕ) (hj : j ≤ r) :
      J (T r+j)=2*(-1 : ℤ)^(T r)*(if j%2=0 then u r+3*j+2 else u r-3*j-3) := by
    have ht : t (T r+j+1)=j+1 := in_row r j hj
    unfold J
    rw [expand r j (by omega),ht,pow_add]
    rcases Nat.even_or_odd j with ⟨v,hv⟩|⟨v,hv⟩
    · rw [if_pos (by omega),show j=2*v by omega,pow_mul]
      norm_num
      ring
    · rw [if_neg (by omega),show j=2*v+1 by omega,pow_succ (-1 : ℤ) (2*v),pow_mul]
      norm_num
      ring
  intro m k hm hk kp even
  have sooner (r j : ℕ) (e : r < m) (l : j ≤ r) : T r+j+1 < T m+k := by
    have h := T_mono.monotone (show r+1 ≤ m by omega)
    rw [T_succ] at h
    omega
  by_cases em : m%2=0
  · have slots : ∃ d, (d=0 ∨ d=4 ∨ d=8) ∧ (k+d)%6=2 := by
      rcases (show k%6=2 ∨ k%6=4 ∨ k%6=0 by omega) with a|a|a
      · exact ⟨0,by omega⟩
      · exact ⟨4,by omega⟩
      · exact ⟨8,by omega⟩
    obtain ⟨d,dv,dm⟩ := slots
    let r := m-d
    let j := (k+d-2)/3
    have gap : m=r ∨ m=r+4 ∨ m=r+8 := by unfold r; omega
    have jm : j%2=0 := by unfold j; omega
    have jm' : j ≤ r := by unfold j r; omega
    refine ⟨r,j,by omega,by omega,jm',?_,?_⟩
    · rcases gap with e|e|e
      · have jr : j+1 < k := by unfold j r at *; omega
        rw [e]; omega
      · exact sooner r j (by omega) jm'
      · exact sooner r j (by omega) jm'
    rw [proposal_offset r j jm',site_even m k hk even,if_pos jm,shift_sign m r gap]
    congr 1
    unfold u
    rw [if_pos (by omega),if_pos em]
    unfold r j
    omega
  · have slots : ∃ d, (d=1 ∨ d=5 ∨ d=9) ∧ (m+2+k-d)%6=0 := by
      rcases (show (m+2+k)%6=1 ∨ (m+2+k)%6=5 ∨ (m+2+k)%6=3 by omega) with a|a|a
      · exact ⟨1,by omega⟩
      · exact ⟨5,by omega⟩
      · exact ⟨9,by omega⟩
    obtain ⟨d,dv,dm⟩ := slots
    let r := m-d
    let j := (m+2+k-d)/3-1
    have gap : m=r+1 ∨ m=r+5 ∨ m=r+9 := by unfold r; omega
    have jm : j%2≠0 := by unfold j; omega
    have jm' : j ≤ r := by unfold j r; omega
    refine ⟨r,j,by omega,by omega,jm',sooner r j (by omega) jm',?_⟩
    rw [proposal_offset r j jm',site_even m k hk even,if_neg jm,row_sign_back m r (by omega) gap]
    have eq : u r-3*(j : ℤ)-3 = -(u m+k) := by
      unfold u
      rw [if_pos (by omega),if_neg em]
      unfold r j
      omega
    rw [eq]
    ring

/-- A constant phase is equivalent to rejection of the preferred move.
A tested destination is always present by the end of its step. -/
lemma phase_rule :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
    let P := fun n : ℕ => 4*a n-U n
    ∀ n, (P (n+1)=P n ↔ ∃ z ∈ pre n, 4*z=P n+J n) ∧
      ∃ z ∈ pre (n+1), 4*z=P n+J n := by
  intro T frame u U J P n
  let m := frame n
  let i := n-T m
  let z := a n+(t (n+1) : ℤ)*(-1)^n
  have hist : T m ≤ n ∧ n<T (m+1) := locate n
  have st : T (m+1)=T m+(m+1) := tri_step m
  have e : T m+i=n := Nat.add_sub_of_le hist.1
  have hi : i ≤ m := by omega
  have ht : t (n+1)=i+1 := by
    have g : t (T m+i+1)=i+1 := in_row m i hi
    rwa [e] at g
  have key : 4*z=P n+J n := by unfold z P J; ring
  have off : U (n+1) = U n-4*((i : ℤ)+1)*(-1)^n := by
    have expand (l : ℕ) (h : l ≤ m+1) : U (T m+l) =
        (-1 : ℤ)^(T m+l)*(2*(l : ℤ)+1) - (-1 : ℤ)^(T m)*(1-2*u m) := row_offset m l h
    rw [←e,Nat.add_assoc,expand (i+1) (by omega),expand i (by omega),
      ←Nat.add_assoc,pow_succ (-1 : ℤ) (T m+i)]
    push_cast
    ring
  have old : (∃ w ∈ pre n, 4*w=P n+J n) ↔ z ∈ pre n := by
    constructor
    · rintro ⟨w,hw,g⟩
      rwa [show z=w by omega]
    · exact fun h => ⟨z,h,key⟩
  rw [old]
  by_cases b : z ∈ pre n
  · refine ⟨iff_of_true ?_ b, z, earlier b (by omega),key⟩
    unfold P
    rw [step,if_neg (not_not.mpr b),ht,off]
    push_cast
    ring
  · have land : a (n+1)=z := by rw [step,if_pos b]
    refine ⟨iff_of_false ?_ b,z,(mem_pre _ _).mpr ⟨n+1,le_rfl,land⟩,key⟩
    unfold P
    rw [land,off]
    unfold z
    rw [ht]
    push_cast
    rcases neg_one_pow_eq_or ℤ n with s|s <;> rw [s] <;>
      simp only [mul_one,mul_neg_one] <;> omega

/-- Every first visit in the indicated range has a latest accepted proposal and it
cannot be more than nine rows earlier. -/
theorem anchored :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    let P := fun n : ℕ => 4*a n-U n
    ∀ n, 20 ≤ frame n → a (n+1) ∉ pre n →
      ∃ q, T (frame n-9) ≤ q ∧ q ≤ n ∧ P (q+1) ≠ P q ∧
        ∀ j, q < j → j ≤ n+1 → P j=P (q+1) := by
  intro T frame u U P n late fresh
  let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
  have inc : StrictMono T := tri_inc
  have st (r : ℕ) : T (r+1)=T r+(r+1) := tri_step r
  let m := frame n
  let i := n-T m
  have hm : 20 ≤ m := late
  have hist : T m ≤ n ∧ n<T (m+1) := locate n
  have e : T m+i=n := Nat.add_sub_of_le hist.1
  have hi : i ≤ m := by rw [st] at hist; omega
  have witness : ∃ l, T (m-9) ≤ l ∧ l ≤ n ∧ P l ≠ P (n+1) := by
    rcases (show (i+1)%2=1 ∨ (i+1)%2=0 by omega) with odd|even
    · let l := T m-min (i+2) (2*m-(i+1))
      have em : T (m-1)+m=T m := by
        have a := st (m-1)
        rw [show m-1+1=m by omega] at a
        exact a.symm
      have lo := inc.monotone (show m-9 ≤ m-1 by omega)
      have a : T (m-9) ≤ l ∧ l ≤ n := by unfold l; omega
      have off : U l=U (T m+(i+1)) := reflected_slot m (i+1) (by omega) (by omega) odd
      rw [←Nat.add_assoc,e] at off
      refine ⟨l,a.1,a.2,?_⟩
      intro bad
      unfold P at bad
      exact fresh ((mem_pre _ _).mpr ⟨l,a.2,by omega⟩)
    · have slot : ∃ r j, m ≤ r+9 ∧ r ≤ m ∧ j ≤ r ∧ T r+j+1<T m+(i+1) ∧
          J (T r+j)=U (T m+(i+1)) :=
        previous_test m (i+1) hm (by omega) (by omega) even
      obtain ⟨r,j,lo,_,_,up,eq⟩ := slot
      rw [←Nat.add_assoc (T m),e] at up eq
      have low := inc.monotone (show m-9 ≤ r by omega)
      refine ⟨T r+j,by omega,by omega,?_⟩
      intro bad
      have seen : ∃ z ∈ pre (T r+j+1), 4*z=P (T r+j)+J (T r+j) := (phase_rule _).2
      obtain ⟨z,hz,key⟩ := seen
      rw [bad,eq] at key
      unfold P at key
      have g : z=a (n+1) := by omega
      rw [g] at hz
      exact fresh (earlier hz (by omega))
  obtain ⟨l,low,le,ne⟩ := witness
  let q := Nat.findGreatest (fun j => P j ≠ P (n+1)) n
  have lq : l ≤ q := Nat.le_findGreatest le ne
  have qn : q ≤ n := Nat.findGreatest_le n
  have neq : P q ≠ P (n+1) := Nat.findGreatest_spec (P:=fun j => P j ≠ P (n+1)) le ne
  have tail (j : ℕ) (g : q < j) (h : j ≤ n+1) : P j=P (n+1) := by
    rcases lt_or_eq_of_le h with u|rfl
    · by_contra bad
      exact g.not_ge (Nat.le_findGreatest (by omega : j ≤ n) bad)
    · rfl
  have eq := tail (q+1) (by omega) (by omega)
  refine ⟨q,low.trans lq,qn,?_,fun j g h => (tail j g h).trans eq.symm⟩
  exact fun h => neq (h.symm.trans eq)

/-- A first visit admitted by a given phase has row in the stated
window. This applies even if that phase continues indefinitely. -/
lemma phase_window :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    let P := fun n : ℕ => 4*a n-U n
    ∀ q n, 20 ≤ frame q → q ≤ n → P (q+1) ≠ P q →
      (∀ j, q < j → j ≤ n+1 → P j=P (q+1)) → a (n+1) ∉ pre n →
      frame q ≤ frame n ∧ frame n ≤ frame q+9 ∧
      |4*a (n+1)-P (q+1)| ≤ 4*((frame n : ℤ)+1) := by
  intro T frame u U P q n hq le d p fr
  have inc : StrictMono T := tri_inc
  have f (j : ℕ) : T (frame j) ≤ j ∧ j < T (frame j+1) := locate j
  have l := inc.lt_iff_lt.mp (((f q).1.trans le).trans_lt (f n).2)
  have ex : ∃ v, T (frame n-9) ≤ v ∧ v ≤ n ∧ P (v+1) ≠ P v ∧
      ∀ j, v < j → j ≤ n+1 → P j=P (v+1) := anchored n (show 20 ≤ frame n by omega) fr
  obtain ⟨v,low,high,chg,tail⟩ := ex
  have vq : v ≤ q := by
    by_contra! a
    exact chg ((p _ (by omega) (by omega)).trans (p _ a (by omega)).symm)
  have up := inc.lt_iff_lt.mp ((low.trans vq).trans_lt (f q).2)
  refine ⟨by omega,by omega,?_⟩
  rw [←p (n+1) (by omega) le_rfl]
  unfold P
  rw [sub_sub_cancel]
  exact offset_bound n

/-- A phase can account for at most three isolated arrivals. The middle
strip has width 18 and each outer strip has width at most the first
row length. Two isolated visits in one strip would be too close. -/
theorem three_visits :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    let P := fun n : ℕ => 4*a n-U n
    ∀ q, 20 ≤ frame q → P (q+1) ≠ P q → ∀ S : Finset ℕ,
      (∀ n ∈ S, q ≤ n ∧ (∀ j, q < j → j ≤ n+1 → P j=P (q+1)) ∧
        a (n+1) ∉ pre n ∧
        (∀ z : ℤ, z ≠ a (n+1) → |a (n+1)-z| ≤ (frame n : ℤ)+1 → z ∈ pre n)) →
      #S ≤ 3 := by
  intro T frame u U P q hq d S h
  let bin := fun n => if 4*a (n+1)-P (q+1) < -36 then 0 else
    if 36 < 4*a (n+1)-P (q+1) then 2 else (1 : ℕ)
  have bound (n : ℕ) (hn : n ∈ S) : frame q ≤ frame n ∧ frame n ≤ frame q+9 ∧
      |4*a (n+1)-P (q+1)| ≤ 4*((frame n : ℤ)+1) := by
    obtain ⟨le,p,f,_⟩ := h n hn
    exact phase_window q n hq le d p f
  have no (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (e : bin i=bin j) (lt : i<j) : False := by
    have ⟨il,ir,w⟩ := bound i hi
    have ⟨jl,jr,b⟩ := bound j hj
    have g := (h j hj).2.2.1
    have ne : a (j+1) ≠ a (i+1) := fun z => g ((mem_pre _ _).mpr ⟨i+1,lt,z.symm⟩)
    apply g
    refine earlier ((h i hi).2.2.2 _ ne ?_) lt.le
    rw [abs_le] at w b ⊢
    unfold bin at e
    split_ifs at e <;> omega
  have size : #S ≤ #(range 3) := by
    apply card_le_card_of_injOn bin
    · intro i hi
      rw [mem_coe,mem_range]
      unfold bin
      split_ifs <;> omega
    · intro i hi j hj eq
      exact le_antisymm (le_of_not_gt (no j i hj hi eq.symm)) (le_of_not_gt (no i j hi hj eq))
  simpa using size

/-- A prefix of the offset schedule is valid exactly when there is
no new acceptance after q in that prefix. -/
lemma schedule_exact :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
    let P := fun n : ℕ => 4*a n-U n
    let Mark := fun (q i : ℕ) (z : ℤ) =>
      z ∈ pre q ∨ ∃ j : ℕ, q < j ∧ j ≤ i ∧ 4*z=P (q+1)+U j
    let Schedule := fun q n : ℕ =>
      ∀ i, q < i → i ≤ n → ∃ z, 4*z=P (q+1)+J i ∧ Mark q i z
    ∀ q n, q ≤ n →
      (Schedule q n ↔ ∀ j, q < j → j ≤ n+1 → P j=P (q+1)) := by
  intro T frame u U J P Mark Schedule
  have test (n : ℕ) : P (n+1)=P n ↔ ∃ z ∈ pre n, 4*z=P n+J n := (phase_rule n).1
  have mark {q i : ℕ} (le : q ≤ i) (p : ∀ j, q < j → j ≤ i → P j=P (q+1)) (z : ℤ) :
      Mark q i z ↔ z ∈ pre i := by
    constructor
    · rintro (old|⟨j,hj,ju,h⟩)
      · exact earlier old le
      · rw [←p j hj ju] at h
        unfold P at h
        exact (mem_pre _ _).mpr ⟨j,ju,by omega⟩
    · intro h
      obtain ⟨j,hj,e⟩ := (mem_pre _ _).mp h
      rcases le_or_gt j q with lo|lo
      · exact .inl ((mem_pre _ _).mpr ⟨j,lo,e⟩)
      · refine .inr ⟨j,lo,hj,?_⟩
        rw [←e,←p j lo hj]
        unfold P
        ring
  intro q n le
  constructor
  · intro s
    induction n,le using Nat.le_induction with
    | base => intro j lo hi; rw [show j=q+1 by omega]
    | succ n le ih =>
      have prev := ih (fun i a b => s i a (by omega))
      intro j lo hi
      rcases lt_or_eq_of_le hi with b|rfl
      · exact prev j lo (by omega)
      have pc := prev (n+1) (by omega) le_rfl
      obtain ⟨z,h,hz⟩ := s (n+1) (by omega) le_rfl
      have seen := (mark (by omega) prev z).mp hz
      exact ((test _).mpr ⟨z,seen,by rw [pc]; exact h⟩).trans pc
  · intro p i lo hi
    have now := p i lo (by omega)
    have soon := p (i+1) (by omega) (by omega)
    obtain ⟨z,hz,h⟩ := (test i).mp (soon.trans now.symm)
    exact ⟨z,by rw [now] at h; exact h,(mark lo.le (fun j a b => p j a (by omega)) z).mpr hz⟩

/-- For an accepted step q the finite coverage calculation recovers the
entire occupied set through the phase, with no bound on phase duration. -/
theorem phase_coverage :
    let T := fun m : ℕ => m*(m+1)/2
    let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
    let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
    let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
      (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
    let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
    let P := fun n : ℕ => 4*a n-U n
    let Mark := fun (q i : ℕ) (z : ℤ) =>
      z ∈ pre q ∨ ∃ j : ℕ, q < j ∧ j ≤ i ∧ 4*z=P (q+1)+U j
    let Schedule := fun q n : ℕ =>
      ∀ i, q < i → i ≤ n → ∃ z, 4*z=P (q+1)+J i ∧ Mark q i z
    let Covered := fun (q : ℕ) (z : ℤ) => z ∈ pre q ∨
      ∃ n, q ≤ n ∧ n < T (frame q+10) ∧ Schedule q n ∧ 4*z=P (q+1)+U (n+1)
    ∀ q, 20 ≤ frame q → P (q+1) ≠ P q → ∀ z,
      Covered q z ↔ ∃ n, q ≤ n ∧ (∀ j, q < j → j ≤ n+1 → P j=P (q+1)) ∧ z ∈ pre (n+1) := by
  intro T frame u U J P Mark Schedule Covered q hq d z
  have sched (n : ℕ) (h : q ≤ n) :
      Schedule q n ↔ ∀ j, q < j → j ≤ n+1 → P j=P (q+1) := schedule_exact q n h
  constructor
  · rintro (old|⟨n,le,_,s,e⟩)
    · exact ⟨q,le_rfl,fun j a b => by rw [show j=q+1 by omega],earlier old (by omega)⟩
    · have p := (sched n le).mp s
      rw [←p (n+1) (by omega) le_rfl] at e
      unfold P at e
      exact ⟨n,le,p,(mem_pre _ _).mpr ⟨n+1,le_rfl,by omega⟩⟩
  · rintro ⟨n,le,p,hz⟩
    by_cases old : z ∈ pre q
    · exact .inl old
    obtain ⟨j,hj,eq⟩ := (mem_pre _ _).mp hz
    have ex : ∃ l, a l=z := ⟨j,eq⟩
    have ej : a (Nat.find ex)=z := Nat.find_spec ex
    have j0 := Nat.find_min' ex eq
    have lo : q < Nat.find ex := by
      by_contra! bad
      exact old ((mem_pre _ _).mpr ⟨_,bad,ej⟩)
    let v := Nat.find ex-1
    have c : v+1=Nat.find ex := by unfold v; omega
    have fresh : a (v+1) ∉ pre v := by
      intro prev
      obtain ⟨i,up,eq⟩ := (mem_pre _ _).mp prev
      rw [c,ej] at eq
      exact Nat.find_min ex (show i<Nat.find ex by omega) eq
    have tail (j : ℕ) (a : q < j) (b : j ≤ v+1) : P j=P (q+1) := p j a (by omega)
    have hi : frame v ≤ frame q+9 := (phase_window q v hq (by omega) d tail fresh).2.1
    have inc : StrictMono T := tri_inc
    have endv : v < T (frame v+1) := (locate v).2
    have bound := endv.trans_le (inc.monotone (show frame v+1 ≤ frame q+10 by omega))
    refine .inr ⟨v,by omega,bound,(sched v (by omega)).mpr tail,?_⟩
    rw [←tail (v+1) (by omega) le_rfl,c]
    unfold P
    omega

/-- The two estimates force a different missing site within one row
length of any proposed exception to the desired inequality. -/
theorem main : H1 → H2 → OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  let T := fun m : ℕ => m*(m+1)/2
  let frame := fun n : ℕ => Nat.findGreatest (fun r => T r ≤ n) n
  let u := fun m : ℕ => if m%2=0 then (m : ℤ)+1 else 1
  let U := fun n : ℕ => (-1 : ℤ)^n*(2*((n-T (frame n) : ℕ) : ℤ)+1) -
    (-1 : ℤ)^(T (frame n))*(1-2*u (frame n))
  let J := fun n : ℕ => U n+4*t (n+1)*(-1 : ℤ)^n
  let P := fun n : ℕ => 4*a n-U n
  let Mark := fun (q i : ℕ) (z : ℤ) =>
    z ∈ pre q ∨ ∃ j : ℕ, q < j ∧ j ≤ i ∧ 4*z=P (q+1)+U j
  let Schedule := fun q n : ℕ =>
    ∀ i, q < i → i ≤ n → ∃ z, 4*z=P (q+1)+J i ∧ Mark q i z
  let Covered := fun (q : ℕ) (z : ℤ) => z ∈ pre q ∨
    ∃ n, q ≤ n ∧ n < T (frame q+10) ∧ Schedule q n ∧ 4*z=P (q+1)+U (n+1)
  let D := fun (q : ℕ) (e z : ℤ) => e*(4*z-P (q+1))
  let FilledArm := fun (q R : ℕ) (e : ℤ) =>
    (e=1 ∨ e = -1) ∧ P (q+1) ≠ P q ∧ frame q+1 ≤ R ∧ R ≤ frame q+10 ∧
    ∀ z : ℤ, 0 ≤ D q e z → D q e z ≤ 4*R → Covered q z
  let Initial := fun (q R : ℕ) (e z : ℤ) =>
    z ∉ pre q ∧ 0 ≤ D q e z ∧ D q e z ≤ 4*R ∧ 2*|z| < 9*R
  intro h1 h2
  change ∃ b, ∀ q, b ≤ frame q → ∀ R e, FilledArm q R e →
    ∀ y w, Initial q R e y → Initial q R e w → 2*D q e y ≤ 3*D q e w at h1
  change ∃ b, ∀ q, b ≤ frame q → ∀ R e, FilledArm q R e →
    (∃ y, Initial q R e y) → ∃ w z, Initial q R e w ∧ ¬Covered q z ∧
      D q e z ≤ 0 ∧ 3*D q e w-2*D q e z ≤ 8*R at h2
  obtain ⟨b,hb⟩ := h1
  obtain ⟨c,hc⟩ := h2
  refine ⟨b+c+29,?_⟩
  intro m hm i hi n y fresh old
  change a (n+1) ∉ pre n at fresh
  change ∀ z : ℤ, z ≠ y → |y-z| ≤ (m : ℤ)+1 → z ∈ pre n at old

  by_contra! small
  have en : frame n=m := in_frame m i hi
  have ex : ∃ q, T (frame n-9) ≤ q ∧ q ≤ n ∧ P (q+1) ≠ P q ∧
        ∀ j, q < j → j ≤ n+1 → P j=P (q+1) := anchored n (show 20 ≤ frame n by omega) fresh
  obtain ⟨q,low,le,d,p⟩ := ex
  have inc : StrictMono T := tri_inc
  have endq : q < T (frame q+1) := (locate q).2
  have late := inc.lt_iff_lt.mp (low.trans_lt endq)
  have hq : 20 ≤ frame q := by omega
  have window : frame q ≤ frame n ∧ frame n ≤ frame q+9 ∧
      |4*y-P (q+1)| ≤ 4*((frame n : ℤ)+1) := phase_window q n hq le d p fresh
  obtain ⟨e,he,eq⟩ : ∃ e : ℤ, (e=1 ∨ e = -1) ∧ D q e y=|4*y-P (q+1)| := by
    rcases le_total 0 (4*y-P (q+1)) with g|g
    · exact ⟨1,.inl rfl,by unfold D; rw [one_mul,abs_of_nonneg g]⟩
    · exact ⟨-1,.inr rfl,by unfold D; rw [neg_one_mul,abs_of_nonpos g]⟩
  have ges : 0 ≤ D q e y := eq.symm ▸ abs_nonneg _
  have les : D q e y ≤ 4*((m : ℤ)+1) := by omega
  have covered (z : ℤ) (hz : |y-z| ≤ (m : ℤ)+1) : Covered q z := by
    apply (phase_coverage q hq d z).mpr
    refine ⟨n,le,p,?_⟩
    by_cases g : z=y
    · exact (mem_pre _ _).mpr ⟨n+1,le_rfl,g.symm⟩
    exact earlier (old z g hz) (by omega)
  have arm : FilledArm q (m+1) e := by
    refine ⟨he,d,by omega,by omega,?_⟩
    intro z g l
    apply covered z
    rw [abs_le]
    unfold D at g l ges les
    rcases he with rfl|rfl <;> simp only [one_mul,neg_one_mul] at g l ges les <;> omega
  have init : Initial q (m+1) e y :=
    ⟨fun seen => fresh (earlier seen le),ges,by omega,by omega⟩
  obtain ⟨w,z,hw,miss,neg,bound⟩ := hc q (by omega) _ _ arm ⟨y,init⟩
  have spread := hb q (by omega) _ _ arm y w init hw
  apply miss
  apply covered z
  rw [abs_le]
  unfold D at neg bound spread ges
  rcases he with rfl|rfl <;> simp only [one_mul,neg_one_mul] at neg bound spread ges <;> omega

end OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H1_R1_H1_R1
