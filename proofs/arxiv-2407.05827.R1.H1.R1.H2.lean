import OMAReductions.R_arxiv_2407_05827_R1_H1_R1

-- Credit: @sashaMSU
-- Source: the three-color step, findRank, extendRank and addClass of @PythonProgrammer77.
open Finset OMA.R_arxiv_2407_05827_R1_H1_R1
namespace SevenLeft
open scoped Classical

variable {n : ℕ} {D : Fin n → Fin n → Prop} {U W S T : Finset (Fin n)}
variable {x y : Fin n}
abbrev Oriented (D : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)
abbrev Link (D : Fin n → Fin n → Prop) (x y : Fin n) := D x y ∨ D y x
def Complete (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Link D x y
def Ranked (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  ∃ r : Fin n → ℤ, ∀ i ∈ S, ∀ j ∈ S, D i j → r i < r j
def Free (D : Fin n → Fin n → Prop) (x : Fin n) (S : Finset (Fin n)) :=
  (∀ i ∈ S, ¬ D i x) ∨ (∀ i ∈ S, ¬ D x i)
def Has (D : Fin n → Fin n → Prop) (S : Finset (Fin n)) (k : ℕ) :=
  ∃ A ⊆ S, A.card = k ∧ Ranked D A
def Three (D : Fin n → Fin n → Prop) (U : Finset (Fin n)) :=
  ∃ (c : Fin n → Fin 3) (r : Fin n → ℤ),
    ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j
noncomputable def N (D : Fin n → Fin n → Prop) (U : Finset (Fin n)) (x : Fin n) :=
  U.filter (Link D x)

lemma restrictTo (o : Oriented D U) (s : S ⊆ U) : Oriented D S :=
  fun i hi j hj => o i (s hi) j (s hj)

lemma loop (o : Oriented D U) (xu : x ∈ U) : ¬ D x x :=
  fun e => o x xu x xu ⟨e,e⟩

lemma degree (o : Oriented D U) (xu : x ∈ U) :
    (N D U x).card = (U.filter (D x)).card + (U.filter (fun i => D i x)).card := by
  unfold N Link
  rw [filter_or,card_union_of_disjoint]
  exact disjoint_left.mpr fun i hi hj =>
    o x xu i (mem_filter.mp hi).1 ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

lemma extend {k : ℕ} (o : Oriented D U) (xu : x ∈ U) (s : S ⊆ U.erase x)
    (f : Free D x S) (h : Has D S k) : Has D U (k+1) := by
  obtain ⟨A,a,ca,r,hr⟩ := h
  have xa : x ∉ A := fun t => (mem_erase.mp (s (a t))).1 rfl
  refine ⟨insert x A,insert_subset xu (a.trans (s.trans (erase_subset _ _))),
    by rw [card_insert_of_notMem xa,ca],?_⟩
  exact extendRank (loop o xu) xa
    (f.imp (fun g i hi => g i (a hi)) (fun g i hi => g i (a hi))) r hr

-- Both one-sided sets include every nonneighbor.
lemma sides (o : Oriented D U) (xu : x ∈ U) :
    ∃ S T : Finset (Fin n), S ∪ T = U.erase x ∧ Free D x S ∧ Free D x T ∧
      S.card + T.card + (N D U x).card + 2 = 2*U.card ∧
      ∀ y ∈ U.erase x, ¬ Link D x y → y ∈ S ∧ y ∈ T := by
  let A := U.filter (D x)
  let B := U.filter (fun i => D i x)
  have a : A ⊆ U.erase x := by
    intro i hi
    obtain ⟨iu,e⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun h => loop o xu (h ▸ e),iu⟩
  have b : B ⊆ U.erase x := by
    intro i hi
    obtain ⟨iu,e⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun h => loop o xu (h ▸ e),iu⟩
  refine ⟨U.erase x \ A,U.erase x \ B,?_,.inr ?_,.inl ?_,?_,?_⟩
  · ext i
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim And.left And.left,fun h => or_iff_not_imp_left.mpr fun e =>
      ⟨h,fun ib => e ⟨h,fun ia => o x xu i (mem_erase.mp h).2
        ⟨(mem_filter.mp ia).2,(mem_filter.mp ib).2⟩⟩⟩⟩
  · intro i hi h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hi).1).2,h⟩)
  · intro i hi h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hi).1).2,h⟩)
  · rw [card_sdiff_of_subset a,card_sdiff_of_subset b,degree o xu]
    change _ + (A.card + B.card) + 2 = _
    have := card_le_card a
    have := card_le_card b
    have := card_erase_of_mem xu
    have := card_pos.mpr (show U.Nonempty from ⟨x,xu⟩)
    omega
  intro i hi e
  exact ⟨mem_sdiff.mpr ⟨hi,fun t => e (.inl (mem_filter.mp t).2)⟩,
    mem_sdiff.mpr ⟨hi,fun t => e (.inr (mem_filter.mp t).2)⟩⟩

lemma four (o : Oriented D U) (seven : U.card = 7) (bad : ¬ Complete D U) :
    Has D U 4 := by
  unfold Complete at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,ne,miss⟩ := bad
  have cap : (N D U x).card ≤ 5 := by
    have sub : N D U x ⊆ (U.erase x).erase y := by
      intro i hi
      obtain ⟨iu,e⟩ := mem_filter.mp hi
      refine mem_erase.mpr ⟨fun h => (h ▸ e : Link D x y).elim miss.1 miss.2,mem_erase.mpr ⟨?_,iu⟩⟩
      rintro rfl
      exact loop o iu (e.elim id id)
    have h := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx,seven] at h
    exact h
  obtain ⟨S,T,eq,f,g,s,_⟩ := sides o hx
  have a : S ⊆ U.erase x := by rw [← eq]; exact subset_union_left
  have b : T ⊆ U.erase x := by rw [← eq]; exact subset_union_right
  by_cases h : 4 ≤ S.card
  · exact extend o hx a f (findRank D 2 S (restrictTo o (a.trans (erase_subset _ _))) h)
  exact extend o hx b g (findRank D 2 T (restrictTo o (b.trans (erase_subset _ _))) (by norm_num; omega))

lemma five (o : Oriented D U) (size : U.card = 12)
    (bound : ∀ x ∈ U, (N D U x).card ≤ 8) : Has D U 5 := by
  by_contra no
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨S,T,eq,f,g,s,both⟩ := sides o hx
  have aux (A : Finset (Fin n)) (a : A ⊆ U.erase x) (h : Free D x A) :
      A.card ≤ 7 ∧ (A.card = 7 → Complete D A) := by
    have oa := restrictTo o (a.trans (erase_subset _ _))
    exact ⟨by
      by_contra! h8
      exact no (extend o hx a h (findRank D 3 A oa (by norm_num; omega))),
      fun sev => Classical.byContradiction fun nt => no (extend o hx a h (four oa sev nt))⟩
  have p := aux S (by rw [← eq]; exact subset_union_left) f
  have q := aux T (by rw [← eq]; exact subset_union_right) g
  have bx := bound x hx
  have cs := p.2 (by omega)
  have ct := q.2 (by omega)
  have rem : (U.erase x).card = 11 := by rw [card_erase_of_mem hx,size]
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (show (N D U x).card < (U.erase x).card by omega)
  have yu := (mem_erase.mp hy).2
  obtain ⟨ys,yt⟩ := both y hy (fun e => ny (mem_filter.mpr ⟨yu,e⟩))
  have sub : (U.erase x).erase y ⊆ N D U y := by
    intro z hz
    obtain ⟨ne,h⟩ := mem_erase.mp hz
    refine mem_filter.mpr ⟨(mem_erase.mp h).2,?_⟩
    rw [← eq] at h
    exact (mem_union.mp h).elim (fun zs => cs y ys z zs ne.symm) (fun zt => ct y yt z zt ne.symm)
  have := (card_le_card sub).trans (bound y yu)
  rw [card_erase_of_mem hy,rem] at this
  omega

lemma seed (o : Oriented D U) (lo : 11 ≤ U.card) (hi : U.card ≤ 12)
    (bound : ∀ x ∈ U, (N D U x).card ≤ 8) :
    ∃ S ⊆ U, Ranked D S ∧ (U \ S).card = 7 := by
  by_cases s : U.card = 12
  · obtain ⟨S,su,c,h⟩ := five o s bound
    exact ⟨S,su,h,by rw [card_sdiff_of_subset su,s,c]⟩
  obtain ⟨S,su,c,h⟩ := findRank D 3 U o (by norm_num; omega)
  exact ⟨S,su,h,by rw [card_sdiff_of_subset su]; omega⟩


-- On seven vertices with two missing pairs there are two cases up to
-- relabeling: 01 and 02, or 01 and 23. Bit t of a mask represents one
-- orientation of the remaining 19 pairs. Extra missing edges are harmless.
-- The j-th stripe records bit j of every t in parallel.
abbrev V := Fin 7
def fill (n : ℕ) := (1 <<< (2^n)) - 1
def stripe : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, j =>
    if j = n then fill n <<< (2^n)
    else stripe n j ||| (stripe n j <<< (2^n))

def pairId (x y : V) := y.val * (y.val-1) / 2 + x.val
def hole (d : Bool) : ℕ := if d then 5 else 1
def key (d : Bool) (x y : V) :=
  pairId x y - (if pairId x y ≤ hole d then 1 else 2)
def vacant (d : Bool) (x y : V) : Bool := pairId x y == 0 || pairId x y == hole d

def ok (d : Bool) (i j : V) : ℕ :=
  if i < j then
    if vacant d i j then fill 19 else stripe 19 (key d i j)
  else if vacant d j i then fill 19 else fill 19 ^^^ stripe 19 (key d j i)

def allOf (l : List V) (f : V → ℕ) := l.foldr (fun i s => f i &&& s) (fill 19)
def someOf (l : List V) (f : V → ℕ) := l.foldr (fun i s => f i ||| s) 0
-- Try every possible source, stopping once at most two vertices remain.
def ordered (d : Bool) : ℕ → List V → ℕ
  | 0, _ => fill 19
  | k+1, l => someOf l fun i =>
    let t := l.erase i
    allOf t (ok d i) &&& ordered d k t

def splits : List V → List (List V × List V)
  | [] => [([],[])]
  | a::l => (splits l).flatMap (fun p => [(a::p.1,p.2),(p.1,a::p.2)])
def cases7 := (splits [0,1,2,3,4,5,6]).filter fun p => p.1.length == 4
def check7 (d : Bool) := cases7.foldr (fun p s =>
  (ordered d 2 p.1 &&& ordered d 1 p.2) ||| s) 0

set_option maxHeartbeats 4000000 in
lemma verified (d : Bool) : check7 d = fill 19 := by
  cases d <;> decide +kernel

lemma test_fill (n t : ℕ) : (fill n).testBit t = decide (t < 2^n) := by
  simp [fill,Nat.shiftLeft_eq_mul_pow]

lemma outside (n j t : ℕ) (h : 2^n ≤ t) : (stripe n j).testBit t = false := by
  induction n generalizing t with
  | zero => simp [stripe]
  | succ n ih =>
    rw [pow_succ] at h
    rw [stripe]
    split <;> simp [test_fill,ih t (by omega),ih (t-2^n) (by omega),show ¬t-2^n < 2^n by omega]

lemma realize (f : ℕ → Bool) (n : ℕ) :
    ∃ t < 2^n, ∀ j < n, (stripe n j).testBit t = f j := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,e⟩ := ih
    rw [pow_succ]
    cases h : f n
    · refine ⟨t,by omega,fun j hj => ?_⟩
      rw [stripe]
      split
      · subst j; simp [h,not_le.mpr ht]
      simp [not_le.mpr ht,e j (by omega)]
    refine ⟨t+2^n,by omega,fun j hj => ?_⟩
    rw [stripe]
    split
    · subst j; simp [test_fill,ht,h]
    simp [outside n j (t+2^n) (by omega),e j (by omega)]

def edge (d : Bool) (j : ℕ) : V × V :=
  let p := (List.finRange 7).flatMap fun x => (List.finRange 7).map fun y => (x,y)
  (p.find? fun a => decide (a.1 < a.2) && !vacant d a.1 a.2 && key d a.1 a.2 == j).getD (0,0)

lemma labels (d : Bool) (x y : V) (lt : x < y) :
    if vacant d x y then
      (x = 0 ∧ y = 1) ∨ (x = (if d then 2 else 0) ∧ y = (if d then 3 else 2))
    else key d x y < 19 ∧ edge d (key d x y) = (x,y) := by
  revert d x y
  decide +kernel

def Gaps (D : Fin n → Fin n → Prop) (f : V → Fin n) (d : Bool) :=
  ¬ Link D (f 0) (f 1) ∧
  ¬ Link D (f (if d then 2 else 0)) (f (if d then 3 else 2))

lemma truth {d : Bool} {f : V → Fin n} (o : Oriented D U)
    (fu : ∀ i, f i ∈ U) (holes : Gaps D f d) :
    ∃ t < 2^19, ∀ i j, (ok d i j).testBit t = true → ¬ D (f j) (f i) := by
  obtain ⟨t,ht,h⟩ := realize (fun a =>
    decide (¬ D (f (edge d a).2) (f (edge d a).1))) 19
  have pair (i j : V) (lt : i < j) :
      ((ok d i j).testBit t = true → ¬ D (f j) (f i)) ∧
      ((ok d j i).testBit t = true → ¬ D (f i) (f j)) := by
    have test := labels d i j lt
    rw [ok,ok,if_pos lt,if_neg (not_lt.mpr lt.le)]
    split at test <;> rename_i eq
    · have a : ¬ Link D (f i) (f j) := by
        rcases test with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact holes.1
        exact holes.2
      exact ⟨fun _ e => a (.inr e),fun _ e => a (.inl e)⟩
    have he := h _ test.1
    rw [test.2] at he
    simp only [eq,Bool.false_eq_true,if_false,Nat.testBit_xor,test_fill,ht,decide_true,he]
    simp
    intro e a
    exact o _ (fu j) _ (fu i) ⟨e,a⟩
  refine ⟨t,ht,fun i j => ?_⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact (pair i j l).1
  · exact fun _ => loop o (fu i)
  exact (pair j i l).2

lemma hit {α : Type} (l : List α) (f : α → ℕ) (t : ℕ)
    (h : (l.foldr (fun i s => f i ||| s) 0).testBit t = true) :
    ∃ i ∈ l, (f i).testBit t = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,by simp,h⟩
    obtain ⟨i,hi,e⟩ := ih h
    exact ⟨i,List.mem_cons_of_mem _ hi,e⟩

lemma allHit (l : List V) (f : V → ℕ) (t : ℕ) (h : (allOf l f).testBit t = true) :
    ∀ i ∈ l, (f i).testBit t = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (f a &&& allOf l f).testBit t = true at h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact h.1
    exact ih h.2 i e

lemma tiny (o : Oriented D W) (small : W.card ≤ 2) : Ranked D W := by
  refine ⟨fun i => if ∃ j ∈ W, D j i then 1 else 0,?_⟩
  intro i hi j hj e
  have none : ¬ ∃ t ∈ W, D t i := by
    rintro ⟨t,ht,ti⟩
    have ne : t ≠ i := fun h => loop o hi (h ▸ ti)
    have nj : j ≠ i := fun h => loop o hi (h ▸ e)
    have s : (W.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
    have eq := card_le_one.mp s t (mem_erase.mpr ⟨ne,ht⟩) j (mem_erase.mpr ⟨nj,hj⟩)
    exact o i hi j hj ⟨e,eq ▸ ti⟩
  simp only [if_neg none,if_pos (show ∃ t ∈ W, D t j from ⟨i,hi,e⟩)]
  exact zero_lt_one

lemma sound {d : Bool} {f : V → Fin n} {t : ℕ} (o : Oriented D U)
    (safe : ∀ i j, (ok d i j).testBit t = true → ¬ D (f j) (f i))
    (k : ℕ) (l : List V) (len : l.length ≤ k+2) (pass : (ordered d k l).testBit t = true)
    (w : W ⊆ U) (covers : ∀ x ∈ W, ∃ i ∈ l, f i = x) : Ranked D W := by
  induction k generalizing W l with
  | zero =>
    have sub : W ⊆ l.toFinset.image f := by
      intro x hx
      obtain ⟨i,hi,e⟩ := covers x hx
      exact mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,e⟩
    exact tiny (restrictTo o w) ((card_le_card sub).trans
      (card_image_le.trans (l.toFinset_card_le.trans len)))
  | succ k ih =>
    rw [ordered] at pass
    obtain ⟨i,hi,a⟩ := hit l _ t pass
    rw [Nat.testBit_and,Bool.and_eq_true] at a
    have get (x) (hx : x ∈ W.erase (f i)) : ∃ j ∈ l.erase i, f j = x := by
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      obtain ⟨j,hj,rfl⟩ := covers x hx
      exact ⟨j,(List.mem_erase_of_ne (ne ∘ congrArg f)).mpr hj,rfl⟩
    obtain ⟨r,hr⟩ := ih (l.erase i) (by rw [List.length_erase_of_mem hi]; omega)
      a.2 ((erase_subset _ _).trans w) get
    by_cases iw : f i ∈ W
    · have h : ∀ x ∈ W.erase (f i), ¬ D x (f i) := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := get x hx
        exact safe i j (allHit _ _ _ a.1 j hj)
      have e := extendRank (loop o (w iw)) (notMem_erase _ _) (.inl h) r hr
      rw [insert_erase iw] at e
      exact e
    rw [erase_eq_of_notMem iw] at hr
    exact ⟨r,hr⟩

lemma covers7 : ∀ p ∈ cases7, p.1.length = 4 ∧ p.2.length = 3 ∧
    ∀ i : V, i ∈ p.1 ∨ i ∈ p.2 := by decide +kernel

lemma paintPair {d : Bool} {f : V → Fin n} (o : Oriented D T)
    (hf : ∀ x, x ∈ T ↔ ∃ i, f i = x) (g : Gaps D f d) :
    ∃ A : Finset (Fin n), Ranked D A ∧ Ranked D (T \ A) := by
  have ft (i) := (hf _).mpr ⟨i,rfl⟩
  obtain ⟨t,lt,safe⟩ := truth o ft g
  have yes : (check7 d).testBit t = true := by rw [verified,test_fill,decide_eq_true lt]
  obtain ⟨p,hp,a⟩ := hit cases7 _ t yes
  rw [Nat.testBit_and,Bool.and_eq_true] at a
  obtain ⟨l,r,h⟩ := covers7 _ hp
  let A := p.1.toFinset.image f
  refine ⟨A,sound o safe 2 p.1 l.le a.1 ?_ ?_,sound o safe 1 p.2 r.le a.2 sdiff_subset ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ft i
  · intro x hx
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    exact ⟨i,List.mem_toFinset.mp hi,e⟩
  intro x hx
  obtain ⟨xt,xa⟩ := mem_sdiff.mp hx
  obtain ⟨i,rfl⟩ := (hf x).mp xt
  exact ⟨i,(h i).resolve_left (fun l => xa (mem_image.mpr ⟨i,List.mem_toFinset.mpr l,rfl⟩)),rfl⟩

lemma label (sz : T.card = 7) {a b c d : Fin n} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) :
    ∃ f : V → Fin n, (∀ x, x ∈ T ↔ ∃ i, f i = x) ∧ f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
  let R := (((T.erase a).erase b).erase c).erase d
  have size : R.card = 3 := by
    unfold R
    rw [card_erase_of_mem (by simp [da,db,dc,hd]),card_erase_of_mem (by simp [ca,cb,hc]),
      card_erase_of_mem (by simp [ba,hb]),card_erase_of_mem ha,sz]
  let l := a::b::c::d::R.toList
  have len : l.length = 7 := by simp [l,size]
  refine ⟨fun i => l.get ⟨i.val,by omega⟩,?_,rfl,rfl,rfl,rfl⟩
  intro x
  have h : x ∈ T ↔ x ∈ l := by simp [l,R]; grind
  rw [h,List.mem_iff_get]
  exact ⟨fun ⟨i,e⟩ => ⟨⟨i.val,by omega⟩,e⟩,fun ⟨i,e⟩ => ⟨⟨i.val,by omega⟩,e⟩⟩

def Full (D : Fin n → Fin n → Prop) (T : Finset (Fin n)) (x : Fin n) :=
  ∀ z ∈ T, x ≠ z → Link D x z

def Side (D : Fin n → Fin n → Prop) (U S : Finset (Fin n)) :=
  S ⊆ U ∧ Ranked D S ∧ (U \ S).card = 7

lemma force (o : Oriented D U) (no : ¬ Three D U) (s : Side D U S)
    {p q : Fin n} (pt : p ∈ U \ S) (qt : q ∈ U \ S) (pq : p ≠ q) (gap : ¬ Link D p q)
    (xt : x ∈ U \ S) (xp : x ≠ p) (xq : x ≠ q) : Full D (U \ S) x := by
  intro y yt xy
  by_contra miss
  have forbid {f : V → Fin n} {d : Bool} (hf : ∀ i, i ∈ U \ S ↔ ∃ j, f j = i)
      (g : Gaps D f d) : False := by
    obtain ⟨A,⟨t,ht⟩,u,hu⟩ := paintPair (restrictTo o sdiff_subset) hf g
    obtain ⟨r,hr⟩ := s.2.1
    exact no (addClass (b:=2) r hr (addClass (b:=1) t ht
      ⟨fun _ => 0,u,fun i hi j hj e _ => hu i hi j hj e⟩))
  have small : ({p,q,x} : Finset (Fin n)).card < (U \ S).card := by
    have := card_insert_le p ({q,x} : Finset (Fin n))
    have : ({q,x} : Finset (Fin n)).card ≤ 2 := card_le_two
    have := s.2.2
    omega
  obtain ⟨z,zt,hz⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at hz
  by_cases yp : y = p
  · subst y
    obtain ⟨f,hf,a,b,c,_⟩ := label s.2.2 pt qt xt zt pq.symm xp xq hz.1 hz.2.1 hz.2.2
    apply forbid (d:=false) hf
    simp only [Gaps,Bool.false_eq_true,↓reduceIte,a,b,c]
    exact ⟨gap,fun e => miss e.symm⟩
  by_cases yq : y = q
  · subst y
    obtain ⟨f,hf,a,b,c,_⟩ := label s.2.2 qt pt xt zt pq xq xp hz.2.1 hz.1 hz.2.2
    apply forbid (d:=false) hf
    simp only [Gaps,Bool.false_eq_true,↓reduceIte,a,b,c]
    exact ⟨fun e => gap e.symm,fun e => miss e.symm⟩
  obtain ⟨f,hf,a,b,c,d⟩ := label s.2.2 pt qt xt yt pq.symm xp xq yp yq xy.symm
  apply forbid (d:=true) hf
  simp only [Gaps,↓reduceIte,a,b,c,d]
  exact ⟨gap,miss⟩

-- Fix a missing pair if possible. It remains missing throughout any exchange
-- that keeps its endpoints outside the ranked set.
lemma frame (o : Oriented D U) (no : ¬ Three D U) (start : ∃ S, Side D U S) :
    ∃ S, Side D U S ∧ ∃ p ∈ U \ S, ∃ q ∈ U \ S,
      ∀ A, Side D U A → p ∈ U \ A → q ∈ U \ A →
        ∀ x ∈ U \ A, x ≠ p → x ≠ q → Full D (U \ A) x := by
  by_cases h : ∀ A, Side D U A → Complete D (U \ A)
  · obtain ⟨S,s⟩ := start
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (U \ S).card by rw [s.2.2]; decide)
    exact ⟨S,s,p,hp,p,hp,fun A a _ _ x hx _ _ => h A a x hx⟩
  unfold Complete at h
  push Not at h
  obtain ⟨S,s,p,hp,q,hq,pq,gap⟩ := h
  exact ⟨S,s,p,hp,q,hq,fun A a pa qa _ => force o no a pa qa pq (fun e => e.elim gap.1 gap.2)⟩

lemma swapRank (o : Oriented D U) (s : Side D U S) (ys : y ∈ S)
    (xt : x ∈ U \ S) (xy : Link D x y) (full : Full D (U \ S) x)
    (bd : (N D U x).card ≤ 8) : Side D U (insert x (S.erase y)) := by
  obtain ⟨xu,xs⟩ := mem_sdiff.mp xt
  have sub : ((U \ S).erase x) ∪ S.filter (Link D x) ⊆ N D U x := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨ne,it⟩ := mem_erase.mp h
      exact mem_filter.mpr ⟨(mem_sdiff.mp it).1,full i it ne.symm⟩
    obtain ⟨is,xi⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨s.1 is,xi⟩
  have dis : Disjoint ((U \ S).erase x) (S.filter (Link D x)) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_filter.mp k).1
  have cap := (card_le_card sub).trans bd
  rw [card_union_of_disjoint dis,card_erase_of_mem xt,s.2.2] at cap
  have one : ((S.erase y).filter (Link D x)).card ≤ 1 := by
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨ys,xy⟩)]
    omega
  have free : Free D x (S.erase y) := by
    unfold Free
    apply or_iff_not_imp_left.mpr
    intro h
    push Not at h
    obtain ⟨i,hi,e⟩ := h
    intro j hj f
    have eq := card_le_one.mp one i (mem_filter.mpr ⟨hi,.inr e⟩) j (mem_filter.mpr ⟨hj,.inl f⟩)
    exact o x xu j (s.1 (mem_erase.mp hj).2) ⟨f,eq ▸ e⟩
  have incl := insert_subset xu ((erase_subset y S).trans s.1)
  have out : x ∉ S.erase y := fun h => xs (mem_erase.mp h).2
  obtain ⟨r,hr⟩ := s.2.1
  refine ⟨incl,extendRank (loop o xu) out free r
    (fun i hi j hj => hr i (mem_erase.mp hi).2 j (mem_erase.mp hj).2),?_⟩
  rw [card_sdiff_of_subset incl,card_insert_of_notMem out,card_erase_of_mem ys]
  have size := s.2.2
  rw [card_sdiff_of_subset s.1] at size
  have := card_pos.mpr (show S.Nonempty from ⟨y,ys⟩)
  omega

lemma color (o : Oriented D U) (lo : 11 ≤ U.card) (hi : U.card ≤ 12)
    (low : ∀ i ∈ U, 6 ≤ (N D U i).card) (high : ∀ i ∈ U, (N D U i).card ≤ 8) :
    Three D U := by
  by_contra no
  obtain ⟨S,s,p,pt,q,qt,all⟩ := frame o no (seed o lo hi high)
  obtain ⟨pu,ps⟩ := mem_sdiff.mp pt
  obtain ⟨qu,qs⟩ := mem_sdiff.mp qt
  have large : (N D U p).card < ((U.erase p).erase q).card := by
    have := high p pu
    have e : (U.erase p).card - 1 ≤ ((U.erase p).erase q).card := pred_card_le_card_erase
    rw [card_erase_of_mem pu] at e
    omega
  obtain ⟨y,hy,miss⟩ := exists_mem_notMem_of_card_lt_card large
  obtain ⟨yq,h⟩ := mem_erase.mp hy
  obtain ⟨yp,yu⟩ := mem_erase.mp h
  have gap : ¬ Link D y p := fun e => miss (mem_filter.mpr ⟨yu,e.symm⟩)
  have ys : y ∈ S := by
    by_contra out
    exact gap (all S s pt qt y (mem_sdiff.mpr ⟨yu,out⟩) yp yq p pt yp)
  -- y has at least six neighbours. At most four lie in S, so we can
  -- exchange y with a neighbour outside S while avoiding both endpoints.
  have room : (insert q (S.erase y)).card < (N D U y).card := by
    have sz := s.2.2
    rw [card_sdiff_of_subset s.1] at sz
    have := low y yu
    have c := card_insert_le q (S.erase y)
    rw [card_erase_of_mem ys] at c
    omega
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨xu,yx⟩ := mem_filter.mp hx
  have xp : x ≠ p := fun e => gap (e ▸ yx)
  have xq : x ≠ q := fun e => hout (mem_insert.mpr (.inl e))
  have xy : x ≠ y := by
    rintro rfl
    exact yx.elim (loop o xu) (loop o xu)
  have xt : x ∈ U \ S := mem_sdiff.mpr ⟨xu,fun h =>
    hout (mem_insert.mpr (.inr (mem_erase.mpr ⟨xy,h⟩)))⟩
  have a := swapRank o s ys xt yx.symm (all S s pt qt x xt xp xq) (high x xu)
  have pa : p ∈ U \ insert x (S.erase y) := by simp [pu,xp.symm,ps]
  have qa : q ∈ U \ insert x (S.erase y) := by simp [qu,xq.symm,qs]
  have ya : y ∈ U \ insert x (S.erase y) := by simp [yu,xy.symm]
  exact gap (all _ a pa qa y ya yp yq p pa yp)

end SevenLeft

open SevenLeft in
theorem OMA.solution : OMA.R_arxiv_2407_05827_R1_H1_R1.H2 := by
  intro n D U o lo hi deg _
  apply color o lo hi
  · intro i hi
    rw [degree o hi]
    exact Nat.add_le_add (deg i hi).1 (deg i hi).2.1
  intro i hi
  rw [degree o hi]
  exact (deg i hi).2.2

