import OMAStatements.S_mo_340100_c2

open OMA.S_mo_340100_c2 Finset Filter Topology

namespace Interleaving

def legal : ℕ → List Move → Prop
  | s, [] => s = 0
  | s, m :: w => m.1 < s ∧ legal (width s m) w

def below (r : ℕ) : Frame → List Move → Prop
  | q, [] => q.ends < r
  | q, m :: w => ∀ p, Next q m p → below r p w

def codes (wrap : Bool) (n r : ℕ) : Set (List Move) :=
  {w | w.length = n ∧ legal (if n = 0 then 0 else 1) w ∧
       ∀ b, below r (start wrap n b) w}

theorem finiteState (r : ℕ) : Finite (State r) := by
  let base := Set.univ (α := Bool) ×ˢ Set.Iic (2 : ℕ) ×ˢ Set.Iio r ×ˢ
    {l : List Gap | l.length ≤ r}
  let make : Bool × ℕ × ℕ × List Gap → Frame :=
    fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  have hb : base.Finite := Set.finite_univ.prod ((Set.finite_Iic _).prod
    ((Set.finite_Iio _).prod (List.finite_length_le Gap r)))
  have hv : {v | small r v}.Finite := by
    apply ((Set.finite_Iic r).prod (hb.image make).powerset).subset
    intro v h
    refine ⟨h.1, ?_⟩
    intro q hq
    obtain ⟨a,b,c⟩ := h.2 q hq
    exact ⟨(q.last,q.flips,q.ends,q.holes),⟨Set.mem_univ _, a,b,c.le.trans h.1⟩,rfl⟩
  exact hv

variable {q p : Frame} {m : Move} {v : Config} {r n : ℕ} {w : List Move}

lemma splitGap {l : List Gap} {i : ℕ} (h : i < l.length) :
    ∃ a x u, l = a ++ x :: u ∧ a.length = i := by
  refine ⟨l.take i,l[i],l.drop (i+1),?_,by simp [min_eq_left h.le]⟩
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

@[simp] lemma pieceLen (b : Bool) (x : Gap) : (piece b x).length = b.toNat := by
  cases b <;> rfl

lemma lenPut (b : Bool) {l u : List Gap} {x : Gap} (e : q.holes = l ++ x :: u) :
    (put q m b l x u).holes.length = width q.holes.length m := by
  simp [put,width,e]
  omega

def marks (l : List Gap) : ℕ := (l.map (fun x => x.1.toNat)).sum

@[simp] lemma marks_append (a b : List Gap) : marks (a ++ b) = marks a + marks b := by
  simp [marks]

@[simp] lemma marks_cons (x : Gap) (a : List Gap) :
    marks (x :: a) = x.1.toNat + marks a := by simp [marks]

@[simp] lemma marks_piece (b : Bool) (x : Gap) :
    marks (piece b x) = if b then x.1.toNat else 0 := by
  cases b <;> simp [piece,marks]

lemma marks_le (a : List Gap) : marks a ≤ a.length := by
  induction a with
  | nil => simp [marks]
  | cons x a ih =>
    simp only [marks_cons,List.length_cons]
    have : x.1.toNat ≤ 1 := by cases x.1 <;> decide
    omega

def regular (v : Config) : Prop :=
  (∀ q ∈ v.2, q.flips ≤ 2 ∧ q.holes.length = v.1) ∧
  ∃ q ∈ v.2, q.last = true ∧ q.flips = 0 ∧ marks q.holes = v.1

lemma regInit (wrap : Bool) (n : ℕ) : regular (initial wrap n) := by
  constructor
  · rintro _ ⟨b,rfl⟩
    cases n <;> simp [initial,start]
  · refine ⟨start wrap n true, ⟨true,rfl⟩, ?_⟩
    cases n <;> simp [initial,start,marks]

lemma regStep (hv : regular v) (hi : m.1 < v.1) : regular (step v m) := by
  constructor
  · rintro p ⟨q,hq,l,x,u,b,e,_,rfl,hf⟩
    exact ⟨hf, (lenPut b e).trans (by rw [(hv.1 q hq).2]; rfl)⟩
  · obtain ⟨q,hq,ht,hf,hm⟩ := hv.2
    have hl := (hv.1 q hq).2
    obtain ⟨l,x,u,e,he⟩ := splitGap (hi.trans_le hl.ge)
    refine ⟨put q m true l x u, ⟨q,hq,l,x,u,true,e,he,rfl,by simp [put,ht,hf]⟩,
      rfl,by simp [put,ht,hf],?_⟩
    rw [e,marks_append,marks_cons] at hm
    rw [e,List.length_append,List.length_cons] at hl
    have hx : x.1 = true := by
      have := marks_le u
      have hL := marks_le l
      cases h : x.1
      · simp [h] at hm
        omega
      · rfl
    simp [put,step,width,hx]
    simp [hx] at hm
    cases m.2.1 <;> cases m.2.2 <;> simp <;> omega

lemma cost_lt (h : below r q w) (hl : legal q.holes.length w)
    (hf : q.flips ≤ 2) : q.ends < r := by
  induction w generalizing q with
  | nil => exact h
  | cons m w ih =>
    obtain ⟨hi,hw⟩ := (show m.1 < q.holes.length ∧ legal (width q.holes.length m) w from hl)
    obtain ⟨l,x,u,e,he⟩ := splitGap hi
    have hn : Next q m (put q m q.last l x u) :=
      ⟨l,x,u,q.last,e,he,rfl,by simpa [put]⟩
    have hb := ih (h _ hn) (by rw [lenPut _ e]; exact hw) (by simpa [put])
    simp only [put] at hb
    omega

/-- 其余位置全染假。每个左邻为真的空段至少再贡献一个游程终点。 -/
lemma prefix_lt (h : below r q w) (hl : legal q.holes.length w)
    (hf : q.flips + (if q.last then 1 else 0) ≤ 2) :
    q.ends + marks q.holes < r := by
  induction w generalizing q with
  | nil =>
    have he : q.holes.length = 0 := hl
    simpa [List.length_eq_zero_iff.mp he,marks] using (show q.ends < r from h)
  | cons m w ih =>
    obtain ⟨hi,hw⟩ := (show m.1 < q.holes.length ∧ legal (width q.holes.length m) w from hl)
    obtain ⟨l,x,u,e,he⟩ := splitGap hi
    have hp : (put q m false l x u).flips ≤ 2 := by
      cases g : q.last <;> simpa [put,g] using hf
    have hn : Next q m (put q m false l x u) := ⟨l,x,u,false,e,he,rfl,hp⟩
    have hb := ih (h _ hn) (by rw [lenPut _ e]; exact hw) (by simpa [put] using hp)
    rw [e,marks_append,marks_cons]
    cases a : m.2.1 <;> cases b : m.2.2 <;> cases c : x.1 <;>
      simp [put,edge,a,b,c] at hb ⊢ <;> omega

def good (r : ℕ) (v : Config) (w : List Move) : Prop :=
  legal v.1 w ∧ ∀ q ∈ v.2, below r q w

lemma bounded (hv : regular v) (h : good r v w) : small r v := by
  constructor
  · obtain ⟨q,hq,ht,hf,hm⟩ := hv.2
    have hb := prefix_lt (h.2 q hq) (by rw [(hv.1 q hq).2]; exact h.1) (by simp [ht,hf])
    omega
  · intro q hq
    obtain ⟨a,b⟩ := hv.1 q hq
    exact ⟨a,cost_lt (h.2 q hq) (by rw [b]; exact h.1) a,b⟩

lemma good_cons : good r v (m :: w) ↔ m.1 < v.1 ∧ good r (step v m) w := by
  simp only [good,legal,below,step,Set.mem_ofPred_eq]
  grind

noncomputable def vec (r n : ℕ) : State r → ℕ :=
  (transfer r)^[n] (fun v => if v.val.1 = 0 then 1 else 0)

lemma vec_succ (r n : ℕ) : vec r (n+1) = transfer r (vec r n) :=
  Function.iterate_succ_apply' _ _ _

@[simp] lemma memMoves {s : ℕ} : m ∈ moves s ↔ m.1 < s := by simp [moves]

lemma enumerate (r n : ℕ) (v : Config) (hv : regular v) :
    ∃ A : Finset (List Move), (∀ w, w ∈ A ↔ w.length = n ∧ good r v w) ∧
      A.card = readAt (vec r n) v := by
  classical
  induction n generalizing v with
  | zero =>
    by_cases hs : small r v
    · refine ⟨if v.1 = 0 then {[]} else ∅,?_,?_⟩
      · intro w
        cases w with
        | nil =>
          have hh : ∀ q ∈ v.2, q.ends < r := fun q hq => (hs.2 q hq).2.1
          by_cases h : v.1 = 0 <;> simp [h,good,legal,below]
          exact hh
        | cons m w => split <;> simp
      · by_cases h : v.1 = 0 <;> simp [readAt,hs,vec,h]
    · refine ⟨∅,fun w => ?_,by simp [readAt,hs]⟩
      exact iff_of_false (notMem_empty _) (fun h => hs (bounded hv h.2))
  | succ n ih =>
    by_cases hs : small r v
    · choose! A hA hc using fun (m : Move) (hi : m.1 < v.1) =>
        ih (step v m) (regStep hv hi)
      let B := fun m => (A m).image (List.cons m)
      refine ⟨(moves v.1).biUnion B,?_,?_⟩
      · intro w
        cases w with
        | nil => simp [B]
        | cons m w =>
          simp only [mem_biUnion,B,mem_image,memMoves,List.cons.injEq,
            List.length_cons,Nat.succ.injEq,good_cons]
          constructor
          · rintro ⟨a,hi,u,hu,rfl,rfl⟩
            exact ⟨((hA a hi u).mp hu).1,hi,((hA a hi u).mp hu).2⟩
          · rintro ⟨hl,hi,hw⟩
            exact ⟨m,hi,w,(hA m hi w).mpr ⟨hl,hw⟩,rfl,rfl⟩
      · have hd : (↑(moves v.1) : Set Move).PairwiseDisjoint B := by
          intro i _ j _ hij
          apply Finset.disjoint_left.mpr
          intro w hi hj
          obtain ⟨a,_,rfl⟩ := mem_image.mp hi
          obtain ⟨b,_,h⟩ := mem_image.mp hj
          exact hij (List.cons.inj h.symm).1
        rw [card_biUnion hd,vec_succ,readAt,dif_pos hs]
        unfold transfer
        apply sum_congr rfl
        intro m hm
        exact (card_image_of_injective _ List.cons_injective).trans (hc m (memMoves.mp hm))
    · refine ⟨∅,fun w => ?_,by simp [readAt,hs]⟩
      exact iff_of_false (notMem_empty _) (fun h => hs (bounded hv h.2))

lemma codeCount (wrap : Bool) (n r : ℕ) :
    (codes wrap n r).Finite ∧ (codes wrap n r).ncard = total wrap n r := by
  obtain ⟨A,hA,hc⟩ := enumerate r n _ (regInit wrap n)
  have h : codes wrap n r = ↑A := by
    ext w
    rw [Finset.mem_coe,hA]
    simp [codes,good,initial]
  rw [h,Set.ncard_coe_finset]
  exact ⟨A.finite_toSet,hc⟩

/- 逆向还原插入。每块按标签顺序保存一个空段内尚未访问的非空时刻列表。 -/
abbrev Blocks := List (List ℕ)
def flag (a : List ℕ) : Bool := !a.isEmpty
def pack (a : List ℕ) : Blocks := if flag a then [a] else []

@[simp] lemma flatPack (a : List ℕ) : (pack a).flatten = a := by
  cases a <;> simp [pack,flag]

@[simp] lemma packLen (a : List ℕ) : (pack a).length = (flag a).toNat := by
  cases a <;> rfl

@[simp] lemma packProper (a : List ℕ) : [] ∉ pack a := by
  cases a <;> simp [pack,flag]

def instr (l : Blocks) (a b : List ℕ) : Move := (l.length,flag a,flag b)

inductive Layout : ℕ → List Move → Blocks → Prop
  | nil (t : ℕ) : Layout t [] []
  | ins {t : ℕ} {w : List Move} (l : Blocks) (a b : List ℕ) (u : Blocks)
      (tail : Layout (t+1) w (l ++ (pack a ++ (pack b ++ u)))) :
      Layout t (instr l a b :: w) (l ++ (a ++ t :: b) :: u)

variable {t : ℕ} {B D : Blocks} {y : List Move}

lemma midPerm (t : ℕ) (l : Blocks) (a b : List ℕ) (u : Blocks) :
    (l ++ (a ++ t :: b) :: u).flatten.Perm
      (t :: (l ++ (pack a ++ (pack b ++ u))).flatten) := by
  simpa using (List.perm_middle (a := t) (l₁ := l.flatten ++ a) (l₂ := b ++ u.flatten))

lemma Layout.perm (h : Layout t w B) : B.flatten.Perm (List.range' t w.length) := by
  induction h with
  | nil => exact .refl _
  | @ins t w l a b u _ ih =>
    rw [List.length_cons,List.range'_succ]
    exact (midPerm t l a b u).trans (ih.cons _)

lemma Layout.proper (h : Layout t w B) : [] ∉ B := by
  induction h with
  | nil => simp
  | ins l a b u _ ih => simp at ih ⊢; exact ih

lemma Layout.leg (h : Layout t w B) : legal B.length w := by
  induction h with
  | nil => rfl
  | ins l a b u _ ih =>
    simp only [List.length_append, List.length_cons, packLen] at ih ⊢
    rw [legal]
    refine ⟨by simp [instr],?_⟩
    convert ih using 1
    simp [width,instr]
    omega

lemma recoverPack (B : Blocks) (b : Bool) (h : b.toNat ≤ B.length) (hp : [] ∉ B) :
    ∃ a u, flag a = b ∧ B = pack a ++ u := by
  cases b with
  | false => exact ⟨[],B,rfl,rfl⟩
  | true =>
    cases B with
    | nil => simp at h
    | cons a u =>
      cases a with
      | nil => simp at hp
      | cons i a => exact ⟨i :: a,u,rfl,rfl⟩

lemma recover (h : legal n w) (t : ℕ) : ∃ B, B.length = n ∧ Layout t w B := by
  induction w generalizing t n with
  | nil => exact ⟨[],(show n = 0 from h).symm,.nil _⟩
  | cons m w ih =>
    rw [legal] at h
    obtain ⟨D,hd,hy⟩ := ih h.2 (t+1)
    obtain ⟨hi,_⟩ := h
    unfold width at hd
    have he : m.1 ≤ D.length := by omega
    let l := D.take m.1
    let u := D.drop m.1
    have hl : l.length = m.1 := by simp [l,min_eq_left he]
    have hh : D = l ++ u := (List.take_append_drop ..).symm
    have hp := hy.proper
    rw [hh,List.length_append] at hd
    rw [hh,List.mem_append,not_or] at hp
    obtain ⟨a,v,ha,hu⟩ := recoverPack u m.2.1 (by omega) hp.2
    rw [hu,List.length_append,packLen,ha] at hd
    obtain ⟨b,z,hb,hv⟩ := recoverPack v m.2.2 (by omega)
      (fun he => hp.2 (hu ▸ List.mem_append_right _ he))
    rw [hv,List.length_append,packLen,hb] at hd
    rw [hh,hu,hv] at hy
    refine ⟨l ++ (a ++ t :: b) :: z, by simp only [List.length_append,List.length_cons]; omega, ?_⟩
    have eq : instr l a b = m := by simp [instr,hl,ha,hb]
    exact eq ▸ Layout.ins l a b z hy

lemma decode_unique (h : Layout t w B) (g : Layout t w D) : B = D := by
  induction h generalizing D with
  | nil => cases g; rfl
  | @ins t w l a b u h ih =>
    generalize hm : instr l a b = m at g
    cases g with
    | ins L A C U g =>
      simp only [instr,Prod.mk.injEq] at hm
      have h0 := List.append_inj (ih g) hm.1
      have h1 := List.append_inj h0.2 (by simp [hm.2.1])
      have h2 := List.append_inj h1.2 (by simp [hm.2.2])
      have ea : a = A := by simpa using congrArg List.flatten h1.1
      have eb : b = C := by simpa using congrArg List.flatten h2.1
      rw [h0.1,ea,eb,h2.2]

lemma encode (hp : [] ∉ B) (h : B.flatten.Perm (List.range' t n)) :
    ∃ w, w.length = n ∧ Layout t w B := by
  induction n generalizing t B with
  | zero =>
    have he := h.eq_nil
    cases B with
    | nil => exact ⟨[],rfl,.nil _⟩
    | cons x xs => simp at he; exact (hp (by simp [he.1])).elim
  | succ n ih =>
    rw [List.range'_succ] at h
    have ht := h.mem_iff.mpr (List.mem_cons_self (a := t))
    obtain ⟨x,hx,hi⟩ := List.mem_flatten.mp ht
    obtain ⟨l,u,rfl⟩ := List.append_of_mem hx
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
    have hg := ((midPerm t l a b u).symm.trans h).cons_inv
    obtain ⟨w,hw,hL⟩ := ih (by simpa using hp) hg
    exact ⟨_,by simp [hw],Layout.ins l a b u hL⟩

lemma firstHit {α : Type} {P : α → Prop} {a b u v : List α} {x y : α}
    (e : a ++ x :: u = b ++ y :: v) (hx : P x) (hy : P y)
    (ha : ∀ i ∈ a, ¬ P i) (hb : ∀ i ∈ b, ¬ P i) :
    a = b ∧ x = y ∧ u = v := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using e
    | cons j b =>
      have h : x = j := (List.cons.inj e).1
      exact (hb j (by simp) (h ▸ hx)).elim
  | cons i a ih =>
    cases b with
    | nil =>
      have h : i = y := (List.cons.inj e).1
      exact (ha i (by simp) (h.symm ▸ hy)).elim
    | cons j b =>
      obtain ⟨rfl,he⟩ := List.cons.inj e
      obtain ⟨rfl,rfl,rfl⟩ := ih he (fun k hk => ha k (by simp [hk]))
        (fun k hk => hb k (by simp [hk]))
      exact ⟨rfl,rfl,rfl⟩

lemma Layout.future (h : Layout (t+1) w B) : t ∉ B.flatten := by
  intro ht
  obtain ⟨i,_,he⟩ := List.mem_range'.mp (h.perm.mem_iff.mp ht)
  omega

lemma encode_unique (h : Layout t w B) (g : Layout t y B) : w = y := by
  induction h generalizing y with
  | nil =>
    have he := g.perm.length_eq
    simp at he
    exact (List.eq_nil_of_length_eq_zero he.symm).symm
  | @ins t w l a b u h ih =>
    generalize he : l ++ (a ++ t :: b) :: u = D at g
    cases g with
    | nil => simp at he
    | ins L A C U g =>
      have h1 := h.future
      have h2 := g.future
      simp only [List.flatten_append,flatPack,List.mem_append,not_or] at h1 h2
      obtain ⟨hl,hx,hu⟩ := firstHit (P := fun x => t ∈ x) he (by simp) (by simp)
        (fun i hi ht => h1.1 (List.mem_flatten.mpr ⟨i,hi,ht⟩))
        (fun i hi ht => h2.1 (List.mem_flatten.mpr ⟨i,hi,ht⟩))
      obtain ⟨ha,_,hb⟩ := firstHit (P := fun i => t = i) hx rfl rfl
        (fun i hi ht => h1.2.1 (ht.symm ▸ hi)) (fun i hi ht => h2.2.1 (ht.symm ▸ hi))
      subst L A C U
      rw [ih g]

/- 已经确定的边与剩余空段内待定的边恰好划分所有相邻标签对。 -/
def pending (f : ℕ → Bool) (B : Blocks) (H : List Gap) : ℕ :=
  (List.zipWith (fun a x => delta f x.2 x.1 a) B H).sum

variable {f g : ℕ → Bool} {H : List Gap}

@[simp] lemma pend_cons (x : Gap) (a : List ℕ) :
    pending f (a :: B) (x :: H) = delta f x.2 x.1 a + pending f B H := by
  simp [pending]

lemma pend_app (f : ℕ → Bool) (D : Blocks) (G : List Gap) (h : B.length = H.length) :
    pending f (B ++ D) (H ++ G) = pending f B H + pending f D G := by
  induction B generalizing H with
  | nil =>
    have he : H = [] := by simpa using h.symm
    simp [he,pending]
  | cons a B ih =>
    cases H with
    | nil => simp at h
    | cons x H =>
      simp only [List.cons_append,pend_cons,ih (by simpa using h : B.length = H.length)]
      omega

lemma delta_split (f : ℕ → Bool) (x y : Bool) (a b : List ℕ) (t : ℕ) :
    delta f y x (a ++ t :: b) = delta f (f t) x a + delta f y (f t) b := by
  induction a generalizing x with
  | nil => simp [delta]
  | cons i a ih => simp [delta,ih,Nat.add_assoc]

lemma pend_piece (f : ℕ → Bool) (x y : Bool) (a : List ℕ) :
    pending f (pack a) (piece (flag a) (x,y)) + (if flag a then 0 else edge x y) =
    delta f y x a := by
  cases a <;> simp [pending,pack,flag,piece,delta]

lemma cost_put {l u : Blocks} {L U : List Gap} {x : Gap} (a b : List ℕ)
    (hl : l.length = L.length) (he : q.holes = L ++ x :: U) (f : ℕ → Bool) (t : ℕ) :
    let p := put q (instr l a b) (f t) L x U
    q.ends + pending f (l ++ (a ++ t :: b) :: u) q.holes =
    p.ends + pending f (l ++ (pack a ++ (pack b ++ u))) p.holes := by
  simp only [put,instr,he,List.append_assoc]
  rw [pend_app _ _ _ hl,pend_cons,delta_split,pend_app _ _ _ hl,
    pend_app _ _ _ (show (pack a).length = (piece (flag a) (x.1,f t)).length by simp),
    pend_app _ _ _ (show (pack b).length = (piece (flag b) (f t,x.2)).length by simp)]
  have ha := pend_piece f x.1 (f t) a
  have hb := pend_piece f (f t) x.2 b
  rw [← ha,← hb]
  ac_rfl

lemma delta_congr {a : List ℕ} (h : ∀ i ∈ a, f i = g i) (x y : Bool) :
    delta f y x a = delta g y x a := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih =>
    rw [delta,delta,h i (by simp),ih (fun j hj => h j (by simp [hj]))]

lemma pend_congr (h : ∀ i ∈ B.flatten, f i = g i) (H : List Gap) :
    pending f B H = pending g B H := by
  induction B generalizing H with
  | nil => simp [pending]
  | cons a B ih =>
    cases H with
    | nil => simp [pending]
    | cons x H =>
      rw [pend_cons,pend_cons,delta_congr (fun i hi => h i
        (List.mem_flatten.mpr ⟨a,by simp,hi⟩)),ih (fun i hi => h i (by simp [hi]))]

lemma changes_congr (h : ∀ i, t ≤ i → f i = g i) (b : Bool) (n : ℕ) :
    changes f b t n = changes g b t n := by
  induction n generalizing b t with
  | zero => rfl
  | succ n ih =>
    rw [changes,changes,h t le_rfl,ih (fun i hi => h i (by omega))]

lemma color_iff (h : Layout t w B) (hl : B.length = q.holes.length) (hfl : q.flips ≤ 2) :
    below r q w ↔ ∀ f : ℕ → Bool, q.flips + changes f q.last t w.length ≤ 2 →
      q.ends + pending f B q.holes < r := by
  induction h generalizing q with
  | nil =>
    simp [below,changes,pending,hfl]
  | @ins t w l a b u h ih =>
    have hi : l.length < q.holes.length := by rw [← hl]; simp
    obtain ⟨L,x,U,he,hL⟩ := splitGap hi
    let p := fun c => put q (instr l a b) c L x U
    have hlen (c : Bool) :
        (l ++ (pack a ++ (pack b ++ u))).length = (p c).holes.length := by
      unfold p
      rw [lenPut c he,← hl]
      simp [width,instr]
      omega
    constructor
    · intro hb f hf
      simp only [List.length_cons,changes,← Nat.add_assoc] at hf
      have hn : Next q (instr l a b) (p (f t)) :=
        ⟨L,x,U,f t,he,hL,rfl,by simp only [p,put]; omega⟩
      rw [cost_put a b hL.symm he]
      exact (ih (hlen (f t)) (by simp only [p,put]; omega)).mp (hb _ hn) f hf
    · intro hc
      rw [below]
      rintro z ⟨J,y,V,c,ej,hj,rfl,hh⟩
      obtain ⟨eL,ee⟩ := List.append_inj (ej.symm.trans he) (hj.trans hL.symm)
      obtain ⟨ex,eu⟩ := List.cons.inj ee
      subst J y V
      apply (ih (hlen c) hh).mpr
      intro f hf
      let g := fun i => if i = t then c else f i
      have hg : g t = c := by simp [g]
      have hs : ∀ i, t+1 ≤ i → g i = f i := fun i hi => if_neg (by omega)
      have hw := hc g (by
        rw [List.length_cons,changes,hg,changes_congr hs,← Nat.add_assoc]
        exact hf)
      have hp : ∀ i ∈ (l ++ (pack a ++ (pack b ++ u))).flatten, g i = f i := by
        intro i hi
        obtain ⟨j,_,e⟩ := List.mem_range'.mp (h.perm.mem_iff.mp hi)
        apply hs
        omega
      rw [cost_put a b hL.symm he,hg,pend_congr hp] at hw
      exact hw

variable {xs : List ℕ} {wrap : Bool}

lemma initialSize (h : xs.Perm (List.range' 1 n)) :
    (pack xs).length = if n = 0 then 0 else 1 := by
  have hl := h.length_eq
  cases xs <;> cases n <;> simp [pack,flag] at hl ⊢

lemma decode (h : w.length = n) (hl : legal (if n = 0 then 0 else 1) w) :
    ∃ xs, xs.Perm (List.range' 1 n) ∧ Layout 1 w (pack xs) := by
  obtain ⟨B,hB,hL⟩ := recover hl 1
  have hp := hL.perm
  rw [h] at hp
  refine ⟨B.flatten,hp,?_⟩
  have he : pack B.flatten = B := by
    have hb := hL.proper
    split at hB
    · rw [List.eq_nil_of_length_eq_zero hB]
      rfl
    · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hB
      cases x with
      | nil => simp at hb
      | cons i x => simp [pack,flag]
  rw [he]
  exact hL

lemma initCost (hp : xs.Perm (List.range' 1 n)) (wrap b : Bool) (f : ℕ → Bool) :
    (start wrap n b).ends + pending f (pack xs) (start wrap n b).holes =
    delta f (wrap && b) b xs := by
  have hl := hp.length_eq
  cases xs <;> cases n <;> simp [start,pack,flag,pending,delta] at hl ⊢

lemma correspondence (hp : xs.Perm (List.range' 1 n)) (hw : w.length = n)
    (h : Layout 1 w (pack xs)) :
    xs ∈ cycles wrap n r ↔ w ∈ codes wrap n r := by
  have hc (b : Bool) := color_iff (r := r) (q := start wrap n b) h
    (by rw [initialSize hp]; cases n <;> simp [start]) (by cases n <;> simp [start])
  constructor
  · intro hs
    refine ⟨hw,by rw [← initialSize hp]; exact h.leg,fun b => (hc b).mpr ?_⟩
    intro f hf
    let g : ℕ → Bool := fun i => if i = 0 then b else f i
    have hg : g 0 = b := rfl
    have hsuf : ∀ i, 1 ≤ i → g i = f i := fun _ hi => if_neg (by omega)
    have he : (start wrap n b).last = b ∧ (start wrap n b).flips = 0 := by
      cases n <;> simp [start]
    rw [he.1,he.2,zero_add,hw] at hf
    have hy := hs.2 g (by rw [hg,changes_congr hsuf]; exact hf)
    have heq : ∀ i ∈ xs, g i = f i := by
      intro i hi
      obtain ⟨k,_,hki⟩ := List.mem_range'.mp (hp.mem_iff.mp hi)
      apply hsuf
      omega
    rw [hg,delta_congr heq] at hy
    rw [initCost hp]
    exact hy
  · intro hs
    refine ⟨hp,fun f hf => ?_⟩
    have he : (start wrap n (f 0)).last = f 0 ∧ (start wrap n (f 0)).flips = 0 := by
      cases n <;> simp [start]
    have hy := (hc (f 0)).mp (hs.2.2 (f 0)) f (by rwa [he.1,he.2,zero_add,hw])
    rwa [initCost hp] at hy

lemma count (wrap : Bool) (n r : ℕ) :
    (cycles wrap n r).Finite ∧ (cycles wrap n r).ncard = total wrap n r := by
  constructor
  · apply (List.finite_toSet (List.range' 1 n).permutations).subset
    intro xs hx
    exact List.mem_permutations.mpr hx.1
  rw [← (codeCount wrap n r).2]
  choose enc hlen henc using fun xs (h : xs ∈ cycles wrap n r) =>
    encode (B := pack xs) (packProper xs) (by rw [flatPack]; exact h.1 :
      (pack xs).flatten.Perm (List.range' 1 n))
  apply Set.ncard_congr enc
  · exact fun xs h => (correspondence h.1 (hlen xs h) (henc xs h)).mp h
  · intro xs ys hx hy e
    have h := henc xs hx
    rw [e] at h
    simpa using congrArg List.flatten (decode_unique h (henc ys hy))
  · intro w hw
    obtain ⟨xs,hp,hL⟩ := decode hw.1 hw.2.1
    have hx := (correspondence hp hw.1 hL).mpr hw
    exact ⟨xs,hx,encode_unique (henc xs hx) hL⟩

lemma exactFormula (wrap : Bool) (n d : ℕ) :
    exactCount wrap n d = total wrap n (d+1) - total wrap n d := by
  have h : cycles wrap n d ⊆ cycles wrap n (d+1) :=
    fun _ hw => ⟨hw.1,fun f h => Nat.lt_succ_of_lt (hw.2 f h)⟩
  rw [exactCount, Set.ncard_sdiff h (count wrap n d).1,
    (count wrap n (d+1)).2,(count wrap n d).2]

noncomputable section
open Classical

lemma view_cast (r : ℕ) (v : Config) (f : State r → ℕ) :
    view r v (fun x => (f x : ℂ)) = (readAt f v : ℂ) := by
  by_cases h : small r v <;> simp [view,readAt,h]

lemma power_cast (r n : ℕ) :
    (op r ^ n) (fun x => (vec r 1 x : ℂ)) = fun x => (vec r (n+1) x : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,vec_succ r (n+1)]
    ext x : 1
    simp [op,LinearMap.sum_apply,view_cast,transfer]

lemma convertCount (wrap : Bool) (r n : ℕ) :
    ((cycles wrap (n+1) r).ncard : ℂ) =
    view r (initial wrap 1) ((op r ^ n) (fun x => (vec r 1 x : ℂ))) := by
  rw [power_cast,view_cast,(count wrap (n+1) r).2]
  have h : initial wrap (n+1) = initial wrap 1 := by simp [initial,start]
  rw [total,h]
  rfl

section Spectrum
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (T : Module.End ℂ V) (L : V →ₗ[ℂ] ℂ) (x : V)

lemma binomial (z : ℂ) (n : ℕ) :
    L ((T^n) x) =
      ∑ k ∈ range (n+1), L (((T - z • 1)^k) x) * term z k n := by
  have hc : Commute (T - z • 1) (z • 1) := (Commute.one_right _).smul_right _
  have he := hc.add_pow n
  rw [sub_add_cancel] at he
  rw [he,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro k _
  simp only [Module.End.mul_apply, Module.End.natCast_apply,smul_pow,one_pow,
    LinearMap.smul_apply,Module.End.one_apply,map_nsmul,map_smul,smul_eq_mul,term,nsmul_eq_mul]
  ring

lemma truncateSum (z : ℂ) {K : ℕ} (h : ((T - z • 1)^K) x = 0) (n : ℕ) :
    L ((T^n) x) = ∑ k ∈ range K, L (((T - z • 1)^k) x) * term z k n := by
  rw [binomial T L x z]
  rcases le_total (n+1) K with hle | hle
  · apply sum_subset (range_mono hle)
    intro i _ hi
    simp only [mem_range] at hi
    simp [term,Nat.choose_eq_zero_of_lt (show n < i by omega)]
  · symm
    apply sum_subset (range_mono hle)
    intro i _ hi
    have hki : K ≤ i := le_of_not_gt (mt mem_range.mpr hi)
    rw [← Nat.sub_add_cancel hki,pow_add,Module.End.mul_apply,h,map_zero,map_zero,zero_mul]

lemma expand [FiniteDimensional ℂ V] :
    ∃ (s : Finset ℂ) (K : ℕ) (v : ℂ → V),
      (∑ z ∈ s, v z) = x ∧
      (∀ z ∈ s, v z ≠ 0 ∧ ((T - z • 1)^K) (v z) = 0) ∧
      ∀ n : ℕ, L ((T^n) x) =
        ∑ z ∈ s, ∑ k ∈ range K, L (((T - z • 1)^k) (v z)) * term z k n := by
  have hx : x ∈ ⨆ z, T.maxGenEigenspace z := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  obtain ⟨f,hf,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  choose j hj using fun z => (Module.End.mem_maxGenEigenspace T z _).mp (hf z)
  let K := f.support.sup j
  have hK (z : ℂ) (hz : z ∈ f.support) : ((T - z • 1)^K) (f z) = 0 := by
    have hle : j z ≤ K := Finset.le_sup hz
    rw [← Nat.sub_add_cancel hle,pow_add,Module.End.mul_apply,hj,map_zero]
  refine ⟨f.support,K,f,he,fun z hz => ⟨Finsupp.mem_support_iff.mp hz,hK z hz⟩,?_⟩
  intro n
  rw [← he,Finsupp.sum,map_sum,map_sum]
  exact sum_congr rfl (fun z hz => truncateSum T L (f z) z (hK z hz) n)

end Spectrum

lemma decay (z c : ℂ) (k : ℕ) (a : ℝ) (ha : 0 < a) (hz : ‖z‖ < a) :
    Tendsto (fun n : ℕ => c * term z k n / (a : ℂ)^n) atTop (𝓝 0) := by
  by_cases h : z = 0
  · subst z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [term,zero_pow (Nat.sub_ne_zero_of_lt hn)]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hp.le ha.le) ((div_lt_one ha).mpr hz)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    _ (show Tendsto (fun n : ℕ => (‖c‖ / ‖z‖^k) * ((n : ℝ)^k * (‖z‖ / a)^n))
      atTop (𝓝 0) by simpa using ht.const_mul (‖c‖ / ‖z‖^k))
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [term,norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  calc
    _ ≤ ‖c‖ * ((n : ℝ)^k * ‖z‖^(n-k)) / a^n := by
      have hnk : (n.choose k : ℝ) ≤ (n : ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
      gcongr
    _ = _ := by rw [pow_sub₀ _ hp.ne' hn,div_pow]; ring

lemma asymptotic (f : ℕ → ℂ) (s : Finset ℂ) (K : ℕ) (c : ℂ → ℕ → ℂ)
    (hf : ∀ n, f n = ∑ z ∈ s, ∑ k ∈ range K, c z k * term z k n)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (f n -
      ∑ z ∈ s with a ≤ ‖z‖, ∑ k ∈ range K, c z k * term z k n) / (a : ℂ)^n)
      atTop (𝓝 0) := by
  let low := s.filter fun z => ¬ a ≤ ‖z‖
  have h : Tendsto (fun n : ℕ => ∑ z ∈ low, ∑ k ∈ range K,
      c z k * term z k n / (a : ℂ)^n) atTop (𝓝 0) := by
    have aux (z : ℂ) (hz : z ∈ low) :
        Tendsto (fun n : ℕ => ∑ k ∈ range K, c z k * term z k n / (a : ℂ)^n)
          atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range K) (fun k _ =>
        decay z (c z k) k a ha (lt_of_not_ge (mem_filter.mp hz).2))
    simpa using tendsto_finsetSum low aux
  apply h.congr
  intro n
  have he := sum_filter_add_sum_filter_not s (fun z => a ≤ ‖z‖)
    (fun z => ∑ k ∈ range K, c z k * term z k n)
  rw [hf,← he,add_sub_cancel_left]
  simp only [sum_div,low]

lemma vec_bound (r n : ℕ) (v : State r) : vec r n v ≤ (4*r)^n := by
  induction n generalizing v with
  | zero => simp [vec]; split <;> omega
  | succ n ih =>
    rw [vec_succ,transfer]
    have hm : (moves v.val.1).card = 4 * v.val.1 := by
      simp [moves,Nat.mul_comm]
    calc
      _ ≤ ∑ _m ∈ moves v.val.1, (4*r)^n := by
        apply sum_le_sum
        intro m _
        rw [readAt]
        split
        · exact ih _
        · exact Nat.zero_le _
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,hm,pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v.property.1)

lemma bound (wrap : Bool) (n r : ℕ) : (cycles wrap n r).ncard ≤ (4*r)^n := by
  rw [(count wrap n r).2,total,readAt]
  split
  · exact vec_bound r n _
  · exact Nat.zero_le _

lemma frequency (wrap : Bool) (r : ℕ) (C : ℝ) (h : 0 ≤ C) :
    Tendsto (fun n : ℕ => C^n * ((cycles wrap n r).ncard : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by positivity) _ (FloorSemiring.tendsto_pow_div_factorial_atTop
    (C * (4 * (r : ℝ))))
  intro n
  rw [mul_pow]
  have hb : ((cycles wrap n r).ncard : ℝ) ≤ (4 * (r : ℝ))^n := by
    exact_mod_cast bound wrap n r
  gcongr

end
end Interleaving

open Interleaving in
theorem OMA.solution : type_of% @OMA.S_mo_340100_c2.main := by
  refine ⟨finiteState,fun wrap n d =>
    ⟨(count wrap n d).2,exactFormula wrap n d,bound wrap n d⟩,?_,frequency⟩
  intro wrap r
  let _ := finiteState r
  obtain ⟨s,K,v,hv,hK,h⟩ := expand (op r) (view r (initial wrap 1)) (afterOne r)
  have he := fun n => (convertCount wrap r n).trans (h n)
  exact ⟨s,K,v,hv,hK,he,asymptotic _ s K (coeff wrap r v) he⟩
