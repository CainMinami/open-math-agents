import OMAStatements.S_oeis_a309156

namespace OMA.S_oeis_a309156

/-- The ones of e are enumerated by x. -/
structure JumpCode (c : ℕ) (a x e : ℕ → ℕ) : Prop where
  start : x 0=c
  bit : ∀ j, e j≤1
  ones : ∀ j, e j=1 ↔ ∃ i, x i=j
  position : ∀ i, a i=x i+i+2
  step : ∀ i, x (i+1)=x i+2+e i+e (2*i)+e (2*i+1)

end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156
open Finset

private theorem blower {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) (i : ℕ) : i+1≤b i := by
  simpa [h.b_zero] using h.b_mono.add_le_nat i 0

private theorem not_adjacent {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) (i j : ℕ) :
    a i + 1 ≠ a j := by
  intro e
  have w : i<j := h.a_mono.lt_iff_lt.mp (by omega)
  have := h.b_mono w
  have := h.b_mono (show 2*i < 2*i+1 by omega)
  have := h.b_mono (show 2*i+1 < 2*j by omega)
  rw [h.equation_row i,h.equation_row j] at e
  omega

private theorem before_rank {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) {i j : ℕ}
    (hij : b j+1=a i) : a i = i+j+2 := by
  have apos (k : ℕ) : 1≤a k := by
    have := blower h k
    have := h.equation_row k
    omega
  have split : Ico 1 (a i) = (range i).image a ∪ (range (j+1)).image b := by
    ext t
    simp only [mem_Ico, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨ht,ht'⟩
      by_cases w : ∃ k, a k=t
      · obtain ⟨k,rfl⟩ := w
        exact Or.inl ⟨k,h.a_mono.lt_iff_lt.mp ht',rfl⟩
      · obtain ⟨k,rfl⟩ := not_not.mp (mt (h.partition_pos t ht).mpr w)
        exact Or.inr ⟨k,by have := h.b_mono.le_iff_le.mp (show b k≤b j by omega); omega,rfl⟩
    · rintro (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
      · exact ⟨apos k,h.a_mono hk⟩
      · exact ⟨by have := blower h k; omega,by have := h.b_mono.monotone (show k≤j by omega); omega⟩
  have dis : Disjoint ((range i).image a) ((range (j+1)).image b) := by
    rw [Finset.disjoint_left]
    intro z za zb
    obtain ⟨k,_,rfl⟩ := mem_image.mp za
    obtain ⟨l,_,hl⟩ := mem_image.mp zb
    exact (h.partition_pos (a k) (apos k)).mp ⟨k,rfl⟩ ⟨l,hl⟩
  have cnt := congrArg Finset.card split
  rw [card_union_of_disjoint dis, card_image_of_injective _ h.a_mono.injective,
    card_image_of_injective _ h.b_mono.injective, card_range,card_range,Nat.card_Ico] at cnt
  omega

theorem coding {c : ℕ} {a b : ℕ → ℕ} (h : IsRow c a b) :
    ∃ x e : ℕ → ℕ, JumpCode c a x e := by
  have apos (i : ℕ) : i+2 ≤ a i := by
    have := blower h i
    have := blower h (2*i)
    have := h.equation_row i
    omega
  have skipped (j v : ℕ) (hv : b j < v) (hv' : v < b (j+1)) : ∃ i, a i=v := by
    apply (h.partition_pos v (by omega)).mpr
    rintro ⟨l,rfl⟩
    have := h.b_mono.lt_iff_lt.mp hv
    have := h.b_mono.lt_iff_lt.mp hv'
    omega
  have small (j : ℕ) : b (j+1) ≤ b j+2 := by
    by_contra! hn
    obtain ⟨i,hi⟩ := skipped j (b j+1) (by omega) (by omega)
    obtain ⟨l,hl⟩ := skipped j (b j+2) (by omega) (by omega)
    exact not_adjacent h i l (by omega)
  let x := fun i => a i-i-2
  let e := fun j => b (j+1)-b j-1
  have xpos (i : ℕ) : a i=x i+i+2 := by dsimp [x]; have := apos i; omega
  have bsucc (j : ℕ) : b (j+1)=b j+1+e j := by
    dsimp [e]; have hj : b j < b (j+1) := h.b_mono (Nat.lt_succ_self j); omega
  refine ⟨x,e,?_,?_,?_,xpos,?_⟩
  · have hz := h.equation_row 0
    simp [h.b_zero] at hz
    have := xpos 0
    omega
  · intro j
    have := small j
    have := bsucc j
    omega
  · intro j
    constructor
    · intro hj
      have := bsucc j
      obtain ⟨i,hi⟩ := skipped j (b j+1) (by omega) (by omega)
      have := before_rank h hi.symm
      exact ⟨i,by have := xpos i; omega⟩
    · rintro ⟨i,hi⟩
      have ai := apos i
      obtain ⟨l,hl⟩ : ∃ l, b l=a i-1 := by
        apply not_not.mp
        intro hn
        obtain ⟨k,hk⟩ := (h.partition_pos (a i-1) (by omega)).mpr hn
        exact not_adjacent h k i (by omega)
      have hl' : b l+1=a i := by omega
      have := before_rank h hl'
      have := xpos i
      have eq : l=j := by omega
      subst l
      have neq : b (j+1)≠a i := fun hb =>
        (h.partition_pos (a i) (by omega)).mp ⟨i,rfl⟩ ⟨j+1,hb⟩
      have := h.b_mono (Nat.lt_succ_self j)
      have := small j
      have := bsucc j
      omega
  · intro i
    have h0 := h.equation_row i
    have h1 := h.equation_row (i+1)
    rw [show 2*(i+1) = (2*i+1)+1 by omega] at h1
    have := bsucc i
    have := bsucc (2*i)
    have := bsucc (2*i+1)
    have := xpos i
    have := xpos (i+1)
    omega
end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156

theorem code_mono {c a x e} (h : JumpCode c a x e) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro i; have := h.step i; omega

theorem code_growth {c a x e} (h : JumpCode c a x e) : ∀ n, 2*n+c≤x n := by
  intro n; induction n with
  | zero => simp [h.start]
  | succ n ih => have := h.step n; omega

theorem code_period {c a x e} (h : JumpCode c a x e) (rec : Recurrent a) :
    ∃ N d v : ℕ, 0<d ∧ 0<v ∧ ∀ n, N≤n → x (n+d)=x n+v := by
  obtain ⟨k,hk,r,N,hr⟩ := rec
  let g (n : ℕ) := a (n+1)-a n
  have hg (n : ℕ) : a (n+1)=a n+g n := by
    dsimp [g]; have := h.step n; have := h.position n; have := h.position (n+1); omega
  have hgd (n : ℕ) : x (n+1)+1=x n+g n := by
    have := hg n; have := h.position n; have := h.position (n+1); omega
  have hgb (n : ℕ) : g n<7 := by
    have := hgd n; have := h.step n
    have := h.bit n; have := h.bit (2*n); have := h.bit (2*n+1); omega
  have diff (n : ℕ) : (a (n+1):ℝ)-(a n:ℝ)=(g n:ℝ) := by rw [hg]; push_cast; ring
  have recur (n : ℕ) (hn : N≤n) :
      (g (n+k):ℝ)=∑ j : Fin k, r j*(g (n+j.val):ℝ) := by
    rw [←diff,show n+k+1=n+1+k by omega,hr _ (by omega),hr _ hn,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←diff,show n+1+j.val=n+j.val+1 by omega]; ring
  let S (i : ℕ) (j : Fin k) : Fin 7 := ⟨g (N+i+j.val),hgb _⟩
  have det (i j : ℕ) (eq : S i=S j) : S (i+1)=S (j+1) := by
    have he (l : Fin k) : g (N+i+l.val)=g (N+j+l.val) := congrArg Fin.val (congrFun eq l)
    funext l; apply Fin.ext
    change g (N+(i+1)+l.val)=g (N+(j+1)+l.val)
    by_cases hl : l.val+1<k
    · simpa only [Nat.add_assoc,Nat.add_comm 1 l.val] using he ⟨l.val+1,hl⟩
    · have hl' : 1+l.val=k := by omega
      rw [show N+(i+1)+l.val=(N+i)+k by omega,show N+(j+1)+l.val=(N+j)+k by omega]
      have p := recur (N+i) (by omega)
      have q := recur (N+j) (by omega)
      simp_rw [he] at p
      exact_mod_cast p.trans q.symm
  obtain ⟨i,j,hij,eq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f:=S) (fun _ => Set.mem_univ _)
  have all (n : ℕ) : S (i+n)=S (j+n) := by
    induction n with
    | zero => simpa using eq
    | succ n ih => exact det _ _ ih
  have gv (n : ℕ) : g (N+i+n)=g (N+j+n) := by
    simpa [S,Nat.add_assoc] using congrArg Fin.val (congrFun (all n) ⟨0,hk⟩)
  have lt := code_mono h (show N+i<N+j by omega)
  refine ⟨N+i,j-i,x (N+j)-x (N+i),by omega,by omega,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have align : N+i+m+(j-i)=N+j+m := by omega
  rw [align]
  clear hn align
  induction m with
  | zero => simp; omega
  | succ m ih =>
    have l := hgd (N+i+m)
    have u := hgd (N+j+m)
    have d := gv m
    change x (N+j+m+1)=x (N+i+m+1)+(x (N+j)-x (N+i))
    omega

end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156

theorem recurrent_one {c a x e} (h : JumpCode c a x e) (r : Recurrent a) : c=1 := by
  obtain ⟨N,d,v,hd,hv,hper⟩ := code_period h r
  have mono := code_mono h
  have grow := code_growth h
  have iter (k n : ℕ) (hn : N ≤ n) : x (n+k*d)=x n+k*v := by
    induction k with
    | zero => simp
    | succ k ih => rw [add_one_mul,← add_assoc,hper _ (by omega),ih]; ring
  have key (k : ℕ) : ∀ n, x N ≤ n+k → x (n+6*v*d)=x n+6*v*v ∧ e (n+v)=e n := by
    induction k with
    | zero =>
      intro n hn
      have := grow N
      refine ⟨iter _ _ (by omega),?_⟩
      have eq : (∃ i, x i=n+v) ↔ ∃ i, x i=n := by
        constructor
        · rintro ⟨i,hi⟩
          have : N+d ≤ i := by
            by_contra! hl
            have := mono hl
            have := hper N le_rfl
            omega
          obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ i by omega)
          have := hper j (by omega)
          exact ⟨j,by omega⟩
        · rintro ⟨i,rfl⟩
          exact ⟨i+d,hper i (mono.le_iff_le.mp (by omega))⟩
      rw [← h.ones,← h.ones] at eq
      have := h.bit n; have := h.bit (n+v); omega
    | succ k ih =>
      intro n hn
      have IH (m : ℕ) (hm : n < m) := ih m (by omega)
      have per (m : ℕ) (hm : n < m) (q : ℕ) : e (m+q*v)=e m := by
        induction q with
        | zero => simp
        | succ q ih => rw [add_one_mul,← add_assoc,(IH _ (by omega)).2,ih]
      have pos : 0 < 6*v*d := by positivity
      have e1 : e (n+6*v*d)=e (n+v) := by
        rw [← per (n+6*v*d) (by omega) 1,← per (n+v) (by omega) (6*d)]; ring_nf
      have e2 : e (2*(n+6*v*d))=e (2*n+v) := by
        rw [← per (2*(n+6*v*d)) (by omega) 1,← per (2*n+v) (by omega) (12*d)]; ring_nf
      have e3 : e (2*(n+6*v*d)+1)=e (2*n+1) := by
        rw [← per (2*n+1) (by omega) (12*d)]; ring_nf
      have s := h.step (n+6*v*d)
      rw [add_right_comm n,(IH (n+1) (by omega)).1,h.step n,e1,e2,e3] at s
      have up : x (n+6*v*d) ≤ x n+6*v*v := by
        by_contra! hu
        have := grow n
        have h2 := per (x (n+6*v*d)-6*v*v) (by omega) (6*v)
        rw [Nat.sub_add_cancel (by omega),(h.ones _).mpr ⟨_,rfl⟩] at h2
        obtain ⟨i,hi⟩ := (h.ones _).mp h2.symm
        have hi' : n < i := mono.lt_iff_lt.mp (by omega)
        have := mono.injective (show x (i+6*v*d)=x (n+6*v*d) by rw [(IH i hi').1]; omega)
        omega
      have lo : n < x n → x n+6*v*v ≤ x (n+6*v*d) := by
        intro hx
        have h2 := per (x n) hx (6*v)
        rw [(h.ones _).mpr ⟨n,rfl⟩] at h2
        obtain ⟨j,hj⟩ := (h.ones _).mp h2
        have : j < n+1+6*v*d := mono.lt_iff_lt.mp (by
          rw [(IH (n+1) (by omega)).1,hj]; have := h.step n; omega)
        have := mono.monotone (show j ≤ n+6*v*d by omega)
        omega
      rcases n.eq_zero_or_pos with rfl|hn'
      · have : x 0=0 → e 0=1 := fun z => (h.ones 0).mpr ⟨0,z⟩
        have := h.bit v
        simp only [mul_zero,zero_add] at *
        omega
      · have := grow n
        have := lo (by omega)
        have := per (2*n) (by omega) 1
        rw [one_mul] at this
        omega
  have A (n : ℕ) := key (x N) n (by omega)
  have pv : Function.Periodic e v := fun m => (A m).2
  have Ew : Function.Periodic e (6*v*v) := pv.nat_mul _
  have Ep : Function.Periodic e (6*v*d) := by rw [mul_right_comm]; exact pv.nat_mul _
  have hp : 6 ≤ 6*v*d := by nlinarith [Nat.mul_pos hv hd]
  generalize 6*v*d=p at A Ep hp
  generalize 6*v*v=w at A Ew
  have x0 : x p=c+w := by simpa [h.start] using (A 0).1
  have hw : 2*p ≤ w := by have := grow p; omega
  have neg : x (p-1) < w := by
    by_contra! hn
    have h2 := Ew (x (p-1)-w)
    rw [Nat.sub_add_cancel hn,(h.ones _).mpr ⟨_,rfl⟩] at h2
    obtain ⟨j,hj⟩ := (h.ones _).mp h2.symm
    have := mono.injective (show x (j+p)=x (p-1) by rw [(A j).1]; omega)
    omega
  have top (m : ℕ) (hm : m < w) (hm' : e m=1) : m ≤ x (p-1) := by
    obtain ⟨i,rfl⟩ := (h.ones _).mp hm'
    have : i < p := mono.lt_iff_lt.mp (by omega)
    exact mono.monotone (by omega)
  have cg (j m : ℕ) (hj : j ≤ 6) (hm : m+j=2*p) : e m=e (w-j) := by
    rw [← Ew m,← Ep (w-j),← Ep (w-j+p),show w-j+p+p=m+w by omega]
  have st (j k m : ℕ) (hk : j+j=k) (hm : m+1=k) (hk' : k ≤ 6) :
      x (p-j+1)=x (p-j)+2+e (w-j)+e (w-k)+e (w-m) := by
    rw [h.step,← Ep (p-j),cg j (p-j+p) (by omega) (by omega),cg k (2*(p-j)) hk' (by omega),
      cg m (2*(p-j)+1) (by omega) (by omega)]
  have iso (j k : ℕ) (hk : j+1=k) (hk' : k ≤ w) : e (w-k)+e (w-j) ≤ 1 := by
    by_contra! bad
    have := h.bit (w-k); have := h.bit (w-j)
    obtain ⟨i,hi⟩ := (h.ones (w-k)).mp (by omega)
    obtain ⟨l,hl⟩ := (h.ones (w-j)).mp (by omega)
    have : i < l := mono.lt_iff_lt.mp (by omega)
    have := mono.monotone (show i+1 ≤ l by omega)
    have := h.step i
    omega
  have hit (k j : ℕ) (hk : x (p-k)+j=w) : e (w-j)=1 := by
    rw [show w-j=x (p-k) by omega]; exact (h.ones _).mpr ⟨_,rfl⟩
  have s1 := st 1 2 1 rfl rfl (by omega)
  have s2 := st 2 4 3 rfl rfl (by omega)
  have s3 := st 3 6 5 rfl rfl (by omega)
  rw [show p-1+1=p by omega] at s1
  rw [show p-2+1=p-1 by omega] at s2
  rw [show p-3+1=p-2 by omega] at s3
  have := iso 1 2 rfl (by omega); have := iso 3 4 rfl (by omega)
  have := iso 4 5 rfl (by omega); have := iso 6 7 rfl (by omega)
  have := hit 1 1; have := hit 1 2; have := hit 2 3
  have := hit 2 4; have := hit 3 6; have := hit 3 7
  have := top (w-1)
  have := top (w-2)
  omega

end OMA.S_oeis_a309156

namespace OMA.S_oeis_a309156

theorem one_row {a b : ℕ → ℕ} (h : IsRow 1 a b) : ∀ n, a n = 4*n+3 := by
  obtain ⟨x,e,hc⟩ := coding h
  have inc : StrictMono x := strictMono_nat_of_lt_succ (fun i => by have := hc.step i; omega)
  have prefix_x : ∀ n, ∀ i ≤ n, x i = 3*i+1 := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : i=0 := by omega
      simpa [this] using hc.start
    | succ n ih =>
      intro i hi
      by_cases hi' : i ≤ n
      · exact ih i hi'
      have heq : i=n+1 := by omega
      subst i
      have hx := ih n (le_refl _)
      have step := hc.step n
      have chk (j : ℕ) (hj : j ≤ 2*n+1) : e j = (if j%3=1 then 1 else 0) := by
        have hbit := hc.bit j
        have ho : e j = 1 ↔ j%3=1 := by
          rw [hc.ones]
          constructor
          · rintro ⟨t,ht⟩
            by_cases ht' : t ≤ n
            · have := ih t ht'
              omega
            · have := inc.monotone (show n+1≤t by omega)
              omega
          · intro hr
            exact ⟨j/3,by rw [ih (j/3) (by omega)]; omega⟩
        split <;> omega
      rw [chk n (by omega),chk (2*n) (by omega),chk (2*n+1) (by omega)] at step
      rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with hr|hr|hr <;>
        split_ifs at step <;> omega
  intro n
  have := prefix_x n n (le_refl _)
  have := hc.position n
  omega

theorem affine_recurrent {a : ℕ → ℕ} (h : ∀ n, a n = 4*n+3) : Recurrent a := by
  refine ⟨2,by decide,(fun j => if j=0 then -1 else 2),0,?_⟩
  intro n _
  simp [Fin.sum_univ_two,h]
  ring

theorem one_exists : ∃ a b, IsRow 1 a b := by
  refine ⟨fun n => 4*n+3, fun n => n+1+(n+1)/3, ?_⟩
  constructor
  · exact strictMono_nat_of_lt_succ (fun n => by omega)
  · exact strictMono_nat_of_lt_succ (fun n => by omega)
  · decide
  · intro m hm
    constructor
    · rintro ⟨i,hi⟩ ⟨j,hj⟩
      omega
    · intro hn
      by_cases hr : m%4=3
      · exact ⟨m/4,by omega⟩
      · exfalso
        exact hn ⟨m-1-m/4,by omega⟩
  · intro n
    omega

end OMA.S_oeis_a309156

theorem OMA.solution : type_of% @OMA.S_oeis_a309156.main := by
  unfold OMA.S_oeis_a309156.Statement
  refine ⟨?_,fun _ _ h => OMA.S_oeis_a309156.one_row h,OMA.S_oeis_a309156.one_exists⟩
  intro c a b h
  constructor
  · intro r
    obtain ⟨x,e,j⟩ := OMA.S_oeis_a309156.coding h
    exact OMA.S_oeis_a309156.recurrent_one j r
  · rintro rfl
    exact OMA.S_oeis_a309156.affine_recurrent (OMA.S_oeis_a309156.one_row h)
