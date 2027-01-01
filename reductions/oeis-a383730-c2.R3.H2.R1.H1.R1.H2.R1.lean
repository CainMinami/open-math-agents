import OMAReductions.R_oeis_a383730_c2_R3_H2_R1_H1_R1

/-!
# A383730. First visits from rows with a filled interval at the start

Credit: @al5ar8
Source: https://oeis.org/A383730

We use the corrected recurrence and the endpoint identity of the parent
reduction. The first test concerns the old set at a row boundary only.
The second concerns strictly ordered sequences of first visits in rows
that start well inside an interval of old sites.

Between two recent gains spaced by twelve rows, the first row gaining
a site starts at bounded distance from the origin. Prior to its first
gain all actual moves are fallbacks. At a new preferred landing, an
arithmetic progression of spacing three is already occupied behind it.
At a new fallback landing an entire interval behind it is occupied.
This forces strict order within each sufficiently narrow spatial cell
of a given residue and direction. The proof handles both move rules.
-/

namespace OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Finset
open OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1

/-- At a sufficiently small fixed relative radius, few bounded row
starts are near any still unvisited integer. -/
def H1 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  ∀ p : ℕ, 0 < p → ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, ∀ D ≥ N, ∀ S : Finset ℕ,
    (∀ m ∈ S, m < D ∧ |a (T m)| ≤ 4*(D : ℤ) ∧
      ∃ z : ℤ, z ∉ pre (T m) ∧ |z-a (T m)| ≤ 4*((D/L : ℕ) : ℤ)) →
      p * #S ≤ D

/-- Ordered first gains are sparse. Each starts from a filled interval
and arrives in a common direction and residue class. Only the first
actual new site of a row is involved, including gains by fallback. -/
def H2 : Prop :=
  let T := fun m : ℕ => m*(m+1)/2
  let F := fun m i : ℕ => i ≤ m ∧
      (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
  let Y := fun m i : ℕ => a (T m+i+1)
  ∀ L : ℕ, 0 < L → ∀ p : ℕ, ∃ N : ℕ, ∀ D ≥ N,
    let b := D/L
    let B := fun m : ℕ => m < D ∧ |a (T m)| ≤ 4*(D : ℤ) ∧
        ∀ z : ℤ, |z-a (T m)| ≤ 4*(b : ℤ) → z ∈ pre (T m)
    ∀ (S : Finset ℕ) (e : ℤ) (i : ℕ → ℕ), (e=1 ∨ e= -1) →
      (∀ m ∈ S, B m ∧ F m (i m) ∧ 2*b ≤ i m ∧
        Y m (i m)=a (T m+i m)+e*((i m : ℤ)+1)) →
      (∀ m ∈ S, ∀ n ∈ S, m < n →
        0 < e*Y n (i n)-e*Y m (i m) ∧
        e*Y n (i n)-e*Y m (i m) ≤ b ∧
        (e*Y n (i n))%3=(e*Y m (i m))%3) →
      p * #S ≤ D

lemma repeat_phase :
    let T := fun m : ℕ => m*(m+1)/2
    let F := fun m i : ℕ => i ≤ m ∧
        (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
    ∀ m i, F m i → ∀ j ≤ i,
      4*(a (T m+j)-a (T m)) = (-1 : ℤ)^(T m+j)*(2*(j : ℤ)+1)-(-1)^(T m) := by
  intro T F m i f j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have l : t (T m+j+1)=j+1 := in_row m j (by have := f.1;omega)
    rw [←Nat.add_assoc,fallback _ (f.2.1 j hj),l,pow_succ]
    push_cast
    linear_combination ih (by omega)

lemma launch :
    let T := fun m : ℕ => m*(m+1)/2
    let F := fun m i : ℕ => i ≤ m ∧
        (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
    let Y := fun m i : ℕ => a (T m+i+1)
    ∀ m i, F m i → ∃ e : ℤ, (e=1 ∨ e= -1) ∧
      Y m i=a (T m+i)+e*((i : ℤ)+1) ∧
      |Y m i-a (T m)| ≤ 2*((i : ℤ)+1) := by
  intro T F Y m i f
  have p : 4*(a (T m+i)-a (T m)) =
      (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1)-(-1)^(T m) := repeat_phase m i f i le_rfl
  have u : t (T m+i+1)=i+1 := in_row m i f.1
  have h : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ Y m i=a (T m+i)+e*((i : ℤ)+1) := by
    unfold Y
    rw [step,u]
    push_cast
    split
    · exact ⟨_,neg_one_pow_eq_or ℤ (T m+i),by ring⟩
    refine ⟨-((-1 : ℤ)^(T m+i)),?_,by ring⟩
    rcases neg_one_pow_eq_or ℤ (T m+i) with t|t <;> simp [t]
  obtain ⟨e,g,r⟩ := h
  refine ⟨e,g,r,?_⟩
  rw [r,abs_le]
  rcases g with rfl|rfl <;> rcases neg_one_pow_eq_or ℤ (T m+i) with w|w <;>
    rcases neg_one_pow_eq_or ℤ (T m) with v|v <;> rw [w,v] at p <;>
    norm_num at p ⊢ <;> omega

lemma trail :
    let T := fun m : ℕ => m*(m+1)/2
    let F := fun m i : ℕ => i ≤ m ∧
        (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
    let Y := fun m i : ℕ => a (T m+i+1)
    ∀ m i, F m i → ∀ e : ℤ, (e=1 ∨ e= -1) →
      Y m i=a (T m+i)+e*((i : ℤ)+1) →
      ∀ d : ℕ, 0 < d → 6*d ≤ i → Y m i-e*(3*(d : ℤ)) ∈ pre (T (m+1)) := by
  intro T F Y m i f e ge y d pos cap
  have pt (j) (hj : j ≤ i) : 4*(a (T m+j)-a (T m)) =
      (-1 : ℤ)^(T m+j)*(2*(j : ℤ)+1)-(-1)^(T m) := repeat_phase m i f j hj
  have st : T (m+1)=T m+(m+1) := tri_step m
  have small := f.1
  have shift (u : ℕ) (up : 0 < u) (ul : 2*u ≤ i) :
      ∃ j < i, j+2*u=i ∧ (-1 : ℤ)^(T m+j)=(-1)^(T m+i) ∧
        a (T m+i)=a (T m+j)+(-1 : ℤ)^(T m+i)*u := by
    let j := i-2*u
    have eq : j+2*u=i := Nat.sub_add_cancel ul
    have s : (-1 : ℤ)^(T m+j)=(-1)^(T m+i) := by
      conv => rhs; rw [←eq,←Nat.add_assoc,pow_add _ (T m+j),pow_mul]
      norm_num
    refine ⟨j,by omega,eq,s,?_⟩
    have a1 := pt j (by omega)
    have a2 := pt i le_rfl
    rw [s] at a1
    rcases neg_one_pow_eq_or ℤ (T m+i) with w|w <;>
      rw [w] at a1 a2 ⊢ <;> norm_num at a1 a2 ⊢ <;> omega
  by_cases good : e=(-1 : ℤ)^(T m+i)
  · obtain ⟨j,jl,dec,sg,eq⟩ := shift d pos (by omega)
    have old := reached (T m+j)
    obtain ⟨n,hn,hit⟩ := old
    have len : t (T m+j+1)=j+1 := in_row m j (by omega)
    rw [len,sg,←good] at hit
    rw [←good] at eq
    refine (mem_pre _ _).mpr ⟨n,by omega,?_⟩
    rw [y,eq,hit]
    push_cast
    rcases ge with rfl|rfl <;> norm_num <;> omega
  obtain ⟨j,jl,dec,sg,eq⟩ := shift (3*d) (by omega) (by omega)
  have neg : (-1 : ℤ)^(T m+i)= -e := by
    rcases neg_one_pow_eq_or ℤ (T m+i) with w|w <;> omega
  have hit := fallback _ (f.2.1 j jl)
  have len : t (T m+j+1)=j+1 := in_row m j (by omega)
  rw [len,sg,neg] at hit
  rw [neg] at eq
  refine (mem_pre _ _).mpr ⟨T m+j+1,by omega,?_⟩
  rw [y,eq,hit]
  push_cast
  rcases ge with rfl|rfl <;> norm_num <;> omega


lemma selected :
    let T := fun m : ℕ => m*(m+1)/2
    let F := fun m i : ℕ => i ≤ m ∧
        (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
    ∀ m n D : ℕ, m+12 ≤ n → n ≤ D →
      |a (T m)| < 2*(m : ℤ) →
      (∃ z : ℤ, z ∈ pre (T n) ∧ z ∉ pre (T (n-12))) →
      ∃ r, m ≤ r ∧ r < n ∧ |a (T r)| ≤ 4*(D : ℤ) ∧ ∃ i, F r i := by
  intro T F m n D gap dn am gain
  have inc : StrictMono T := tri_inc
  have ex : ∃ r, m ≤ r ∧ ∃ z : ℤ, z ∈ pre (T (r+1)) ∧ z ∉ pre (T m) := by
    obtain ⟨z,mem,out⟩ := gain
    exact ⟨n-1,by omega,z,by rwa [Nat.sub_add_cancel (by omega)],
      fun h => out (earlier h (inc.monotone (by omega : m ≤ n-12)))⟩
  classical
  let r := Nat.find ex
  obtain ⟨lo,z,zr,zm⟩ : m ≤ r ∧ ∃ z : ℤ, z ∈ pre (T (r+1)) ∧ z ∉ pre (T m) :=
    Nat.find_spec ex
  have rn : r < n := by
    obtain ⟨w,win,wout⟩ := gain
    have u : r ≤ n-1 := Nat.find_min' ex ⟨by omega,w,by rwa [Nat.sub_add_cancel (by omega)],
      fun h => wout (earlier h (inc.monotone (by omega : m ≤ n-12)))⟩
    omega
  have old (w) (hw : w ∈ pre (T r)) : w ∈ pre (T m) := by
    by_cases eq : r=m
    · rwa [eq] at hw
    by_contra bad
    exact Nat.find_min ex (show r-1<r by omega) ⟨by omega,w,
      by rwa [Nat.sub_add_cancel (by omega)],bad⟩
  have tst : T (r+1) = T r+(r+1) := tri_step r
  refine ⟨r,lo,rn,?_,?_⟩
  · let u := fun j : ℕ => if j%2=0 then (j : ℤ)+1 else 1
    let C := fun j : ℕ => 2*a (T j) - (-1 : ℤ)^(T j)*u j
    have eq : C m = C r := (reverse_block m r lo (fun w hw _ => old w hw)).1
    have h : |C m| ≤ 5*(m : ℤ) := center_bound m am
    rw [eq] at h
    unfold C u at h
    rw [abs_le] at h ⊢
    rcases neg_one_pow_eq_or ℤ (T r) with g|g <;> rw [g] at h <;>
      simp only [one_mul,neg_one_mul] at h <;> split_ifs at h <;> omega
  have fresh : ∃ i ≤ r, a (T r+i+1) ∉ pre (T r+i) := by
    by_contra! repeats
    have prev (l) (hl : l ≤ r+1) : z ∉ pre (T r+l) := by
      induction l with
      | zero => exact fun g => zm (old z g)
      | succ i ih =>
        intro hz
        rw [←Nat.add_assoc,extend,List.mem_append,List.mem_singleton] at hz
        rcases hz with h|h
        · exact ih (by omega) h
        rw [h] at ih
        exact ih (by omega) (repeats i (by omega))
    rw [tst] at zr
    exact prev _ le_rfl zr
  obtain ⟨up,hf⟩ := Nat.find_spec fresh
  refine ⟨Nat.find fresh,up,?_,hf⟩
  intro j hj
  by_contra bad
  exact Nat.find_min fresh hj ⟨by omega,bad⟩


lemma cell_bound (h : H2) (L : ℕ) (lp : 0 < L) (p : ℕ) :
    let T := fun m : ℕ => m*(m+1)/2
    let F := fun m i : ℕ => i ≤ m ∧
        (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
    let Y := fun m i : ℕ => a (T m+i+1)
    ∃ N : ℕ, ∀ D ≥ N,
      let b := D/L
      let B := fun m : ℕ => m < D ∧ |a (T m)| ≤ 4*(D : ℤ) ∧
          ∀ z : ℤ, |z-a (T m)| ≤ 4*(b : ℤ) → z ∈ pre (T m)
      ∀ R : Finset ℕ, (∀ m ∈ R, B m ∧ ∃ i, F m i) →
        ∃ v, p*v ≤ D ∧ #R ≤ (12*D/(b+1)+1)*6*v := by
  intro T F Y
  classical
  obtain ⟨N,all⟩ := h L lp p
  refine ⟨N,?_⟩
  intro D hd b B R act
  have get (m) (hm : m ∈ R) :
      ∃ i : ℕ, ∃ e : ℤ, F m i ∧ (e=1 ∨ e= -1) ∧
        Y m i=a (T m+i)+e*((i : ℤ)+1) ∧ 2*b ≤ i ∧ |Y m i| ≤ 6*(D : ℤ) := by
    obtain ⟨⟨l,u,old⟩,i,fi⟩ := act m hm
    obtain ⟨e,he,jump,dist⟩ := launch m i fi
    change |Y m i-a (T m)| ≤ 2*((i : ℤ)+1) at dist
    have out : 4*(b : ℤ) < |Y m i-a (T m)| := by
      apply lt_of_not_ge
      intro bad
      exact fi.2.2 (earlier (old _ bad) (by omega : T m ≤ T m+i))
    have := fi.1
    refine ⟨i,e,fi,he,jump,by omega,?_⟩
    rw [abs_le] at u dist ⊢
    omega
  choose! i dir hi using get
  let X := fun m => (Y m (i m)+6*(D : ℤ)).toNat
  let f := fun m => (X m/(b+1),X m%3,(dir m).toNat)
  let G := range (12*D/(b+1)+1) ×ˢ range 3 ×ˢ range 2
  let C := fun u => R.filter fun m => f m = u
  have info (m) (hm : m ∈ R) :
      (X m : ℤ)=Y m (i m)+6*D ∧ X m ≤ 12*D := by
    have a1 := abs_le.mp (hi m hm).2.2.2.2
    unfold X
    omega
  have valid (m) (hm : m ∈ R) : f m ∈ G := by
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (info m hm).2)),mem_product.mpr ⟨mem_range.mpr
        (Nat.mod_lt _ (by omega)),mem_range.mpr ?_⟩⟩
    change (dir m).toNat < 2
    have := (hi m hm).2.1
    omega
  have g0 : G.Nonempty := ⟨(0,0,0),by simp [G]⟩
  obtain ⟨u,hu,big⟩ := exists_max_image G (fun x => #(C x)) g0
  refine ⟨#(C u),?_,?_⟩
  · let e : ℤ := if u.2.2=0 then -1 else 1
    have he : e=1 ∨ e= -1 := by unfold e;split <;> simp
    have es (m) (hm : m ∈ C u) : dir m=e := by
      have eq : (dir m).toNat=u.2.2 := congrArg (fun v : ℕ × ℕ × ℕ => v.2.2) (mem_filter.mp hm).2
      have := (hi m (mem_filter.mp hm).1).2.1
      unfold e;split <;> omega
    have full (m) (hm : m ∈ C u) : B m ∧ F m (i m) ∧ 2*b ≤ i m ∧
        Y m (i m)=a (T m+i m)+e*((i m : ℤ)+1) := by
      have mem := (mem_filter.mp hm).1
      obtain ⟨fi,_,j,l,_⟩ := hi m mem
      rw [es m hm] at j
      exact ⟨(act m mem).1,fi,l,j⟩
    apply all D hd (C u) e i he full
    intro m hm n hn lt
    obtain ⟨lm,em⟩ := mem_filter.mp hm
    obtain ⟨ln,en⟩ := mem_filter.mp hn
    have eq : f m=f n := em.trans en.symm
    have div : X m/(b+1)=X n/(b+1) := congrArg Prod.fst eq
    have md : X m%3=X n%3 := congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) eq
    have gap := same_bucket (Nat.succ_pos b) div
    have r1 := (info m lm).1
    have r2 := (info n ln).1
    let delta := e*Y m (i m)-e*Y n (i n)
    have g : -↑b ≤ delta ∧ delta ≤ b ∧ (e*Y n (i n))%3=(e*Y m (i m))%3 := by
      unfold delta
      rcases he with s|s <;> rw [s] <;> norm_num <;> omega
    change 0 < e*Y n (i n)-e*Y m (i m) ∧ e*Y n (i n)-e*Y m (i m) ≤ b ∧ _
    refine ⟨?_,by unfold delta at g;omega,g.2.2⟩
    by_contra! bad
    let d := delta.toNat/3
    have de : delta=3*(d : ℤ) := by unfold d delta;omega
    have eqy : Y n (i n)=Y m (i m)-e*(3*(d : ℤ)) := by
      unfold delta at de
      rcases he with s|s <;> rw [s] at de ⊢ <;> norm_num at de ⊢ <;> omega
    obtain ⟨_,fm,lg,jm⟩ := full m hm
    have om := fm.1
    have te : T (m+1)=T m+(m+1) := tri_step m
    have old : Y n (i n) ∈ pre (T (m+1)) := by
      rw [eqy]
      by_cases dp : 0 < d
      · exact trail m _ fm e he jm d dp (by omega)
      rw [show d=0 by omega,Nat.cast_zero,mul_zero,mul_zero,sub_zero]
      exact (mem_pre _ _).mpr ⟨_,by omega,rfl⟩
    have hl : T (m+1) ≤ T n := tri_inc.monotone lt
    exact (full n hn).2.1.2.2 (earlier old (by omega : T (m+1) ≤ T n+i n))
  · have cover : R ⊆ G.biUnion C := fun m hm =>
      mem_biUnion.mpr ⟨f m,valid m hm,mem_filter.mpr ⟨hm,rfl⟩⟩
    have a1 := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum big))
    simp only [G,card_product,card_range,sum_const,smul_eq_mul] at a1
    exact a1


lemma rank_jump {S : Finset ℕ} {m n r : ℕ} (h : m ≤ r) (u : r < n) (mem : r ∈ S) :
    #(S.filter (· < m)) < #(S.filter (· < n)) := by
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨a1,b1⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨a1,by omega⟩
  · intro bad
    exact h.not_gt (mem_filter.mp (bad (mem_filter.mpr ⟨mem,u⟩))).2

lemma charge (D : ℕ) :
    let T := fun m : ℕ => m*(m+1)/2
    let F := fun m i : ℕ => i ≤ m ∧
        (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
    ∀ S R : Finset ℕ, (∀ m ∈ S, m ≤ D ∧ |a (T m)| < 2*(m : ℤ) ∧
      ∃ z : ℤ, z ∈ pre (T m) ∧ z ∉ pre (T (m-12))) →
      (∀ m < D, |a (T m)| ≤ 4*(D : ℤ) → (∃ i, F m i) → m ∈ R) →
      #S ≤ (#R+1)*12 := by
  intro T F S R hs hr
  let f := fun m : ℕ => (#(R.filter (· < m)),m%12)
  have uniq {m n : ℕ} (a1 : m ∈ S) (a2 : n ∈ S) (e : f m=f n) (l : m < n) : False := by
    have e1 : #(R.filter (· < m)) = #(R.filter (· < n)) := congrArg Prod.fst e
    have e2 : m%12=n%12 := congrArg Prod.snd e
    obtain ⟨r,w,x,y,z⟩ := selected m n D (by omega) (hs n a2).1 (hs m a1).2.1 (hs n a2).2.2
    exact (rank_jump w x (hr r (x.trans_le (hs n a2).1) y z)).ne e1
  have bound : #S ≤ #(range (#R+1) ×ˢ range 12) := by
    apply card_le_card_of_injOn f
    · intro m _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _))),
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    intro m hm n hn eq
    exact le_antisymm (le_of_not_gt (uniq hn hm eq.symm)) (le_of_not_gt (uniq hm hn eq))
  simpa only [card_product,card_range] using bound

lemma finish (hh : H1) (ht : H2) (q : ℕ) (qp : 0 < q) :
    let T := fun m : ℕ => m*(m+1)/2
    ∃ N : ℕ, ∀ D ≥ N, ∀ S : Finset ℕ,
      (∀ m ∈ S, m ≤ D ∧ |a (T m)| < 2*(m : ℤ) ∧
        ∃ z : ℤ, z ∈ pre (T m) ∧ z ∉ pre (T (m-12))) → q * #S ≤ D := by
  intro T
  classical
  obtain ⟨L,lp,N,small⟩ := hh (48*q) (by omega)
  let A := (12*L+1)*6
  obtain ⟨M,large⟩ := cell_bound ht L lp (48*q*A)
  refine ⟨max (max M N) (48*q),?_⟩
  intro D hd S hs
  let b := D/L
  let B := fun m : ℕ => m < D ∧ |a (T m)| ≤ 4*(D : ℤ) ∧
      ∀ z : ℤ, |z-a (T m)| ≤ 4*(b : ℤ) → z ∈ pre (T m)
  let F := fun m i : ℕ => i ≤ m ∧
      (∀ j < i, a (T m+j+1) ∈ pre (T m+j)) ∧ a (T m+i+1) ∉ pre (T m+i)
  let R := (range D).filter fun m => |a (T m)| ≤ 4*(D : ℤ) ∧ ∃ i, F m i
  let U := R.filter B
  let E := R \ U
  have c : 48*q * #E ≤ D := by
    apply small D (by omega)
    intro m hm
    obtain ⟨yes,no⟩ := mem_sdiff.mp hm
    obtain ⟨t,u,_⟩ := mem_filter.mp yes
    refine ⟨mem_range.mp t,u,?_⟩
    by_contra! h
    apply no
    exact mem_filter.mpr ⟨yes,mem_range.mp t,u,fun z hz =>
      by_contradiction fun bad => (h z bad).not_ge hz⟩
  obtain ⟨v,price,count⟩ := large D (by omega) U (by
    intro m hm
    obtain ⟨yes,full⟩ := mem_filter.mp hm
    exact ⟨full,(mem_filter.mp yes).2.2⟩)
  have width : 12*D/(D/L+1) ≤ 12*L := by
    have dd : D < (D/L+1)*L := by
      rw [Nat.add_mul,one_mul]
      have m := Nat.mod_add_div D L
      rw [Nat.mul_comm (D/L)]
      have := Nat.mod_lt D lp
      omega
    have e : 12*D < (12*L)*(D/L+1) := by
      rw [show 12*L*(D/L+1)=12*((D/L+1)*L) by ring]
      omega
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos (D/L))).mpr e |>.le
  have cap : #U ≤ A*v := count.trans (Nat.mul_le_mul_right _ (by unfold A;omega))
  have sub : R ⊆ E ∪ U := by
    intro m hm
    by_cases g : m ∈ U
    · exact mem_union.mpr (.inr g)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hm,g⟩))
  have w := (card_le_card sub).trans (card_union_le _ _)
  have pos := charge D S R hs (fun m l x f => mem_filter.mpr ⟨mem_range.mpr l,x,f⟩)
  have endp : #S ≤ 12*#E+12*(A*v)+12 := by omega
  have bill := Nat.mul_le_mul_left q endp
  rw [Nat.mul_add,Nat.mul_add,show q*(12*#E)=12*(q*#E) by ring,
    show q*(12*(A*v))=12*(q*(A*v)) by ring,show q*12=12*q by ring] at bill
  rw [Nat.mul_assoc] at c
  rw [show 48*q*A*v=48*(q*(A*v)) by ring] at price
  omega

theorem main : H1 → H2 → OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1.H2 := by
  intro h t q
  by_cases z : q=0
  · refine ⟨0,?_⟩
    intro D _ G
    simp [z]
  obtain ⟨N,bound⟩ := finish h t q (Nat.pos_of_ne_zero z)
  refine ⟨N,?_⟩
  intro D hd G
  apply bound D hd
  intro m hm
  obtain ⟨range_m,em,card,_⟩ := mem_filter.mp hm
  obtain ⟨y,hy⟩ := card_pos.mp card
  obtain ⟨mem,_,miss⟩ := mem_filter.mp hy
  exact ⟨(mem_Icc.mp range_m).2,em,y,List.mem_toFinset.mp mem,miss⟩


end OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H2_R1
