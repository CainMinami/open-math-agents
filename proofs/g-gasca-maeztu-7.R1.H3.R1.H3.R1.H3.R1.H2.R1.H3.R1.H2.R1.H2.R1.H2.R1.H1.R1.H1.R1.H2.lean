import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# H2_SceneToCanonical: Self-contained proof of `R1_NoScene.H2`

Inlines the exact 19-module transitive closure `W30RepeatFast..W30RepeatBasis`
plus `W30RepeatTransfer_NoSceneSlice` (zero `W30RepeatTiny`/`Test*`/`MinorJob*`/cross-pack deps).
Pulls back `(D0, G0)` from `align (scene_raw s)` along the bijection `Seed.frame g m`
returned by `Seed.two`, reindexing rows 0 and 1 so `enc (D 0) = diagCode` and
`enc (D 1) ∈ RepeatSeeds.seedCodes`.
-/

-- === BEGIN W30RepeatFast.lean ===
section
namespace RepeatFast

abbrev Item := Nat × Nat
abbrev Row := Nat × List Item
abbrev Board := List Row

/-- A slot is encoded by a single bit, paired with the mask for itself and all
other slots agreeing with it on an axis. Rows are ordered cover requests.
A zero row mask allows skipping the request. -/
def add (forbid : Nat) (xs : List Item) (f : Nat → List Nat) (x : Nat) : List Nat :=
  xs.flatMap fun t => if x &&& t.2 == 0 && forbid &&& t.1 == 0 then f (x ||| t.1) else []

def covers (forbid : Nat) : Board → Nat → List Nat
  | [], x => [x]
  | r :: rs, x =>
    if r.1 == 0 then
      covers forbid rs x ++ add forbid r.2 (covers forbid rs) x
    else if r.1 != forbid && r.1 &&& x == 0 then
      add forbid r.2 (covers forbid rs) x
    else covers forbid rs x

def close (x y : Nat) : Bool :=
  let v := x &&& y
  v &&& (v-1) == 0

def chooseTail (f : Nat → List Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: r => f x r || chooseTail f r

def clique : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, ys => decide (n < ys.length) && chooseTail (fun x r => clique n (r.filter (close x))) ys

def extend (need : Nat) : Nat → List Nat → List (List Nat) → Bool
  | blocked, ys, [] => blocked &&& need == need && clique 6 ys
  | blocked, ys, a :: r =>
    a.any fun x => x &&& blocked == 0 &&
      let zs := ys.filter (close x)
      clique 6 zs && extend need (blocked ||| x) zs r

def compatible (rs : Board) (spares : List Item) : Bool :=
  let ys := (covers 0 rs 0).eraseDups
  clique 6 ys &&
    let need := spares.foldr (fun t v => t.1 ||| v) 0
    let options := rs.map (fun r => (covers r.1 (rs ++ (spares.map fun t => (0,[t]))) 0).eraseDups)
    extend need 0 ys options
end RepeatFast
end

-- === END W30RepeatFast.lean ===

-- === BEGIN W30RepeatSound.lean ===
section
namespace RepeatFast
/-- Bitset inclusion. -/
def le (x y : Nat) := ∀ i, x.testBit i → y.testBit i

theorem ll (x : Nat) : le x x := fun _ h => h

theorem lzero (x : Nat) : le 0 x := by simp [le]

theorem lt' {x y z : Nat} (a : le x y) (b : le y z) : le x z :=
  fun i h => b i (a i h)

theorem left (x y : Nat) : le x (x ||| y) := by
  intro i h
  simp [h]

theorem right (x y : Nat) : le y (x ||| y) := by
  intro i h
  simp [h]

theorem both {x y z : Nat} (a : le x z) (b : le y z) : le (x ||| y) z := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (a i) (b i)

theorem landed {x y : Nat} (a : le x y) : y &&& x = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : x.testBit i with
  | false => simp
  | true => simp [a i e]

theorem zero_of_le {x y z : Nat} (a : le x y) (b : y &&& z = 0) : x &&& z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases e : x.testBit i with
  | false => simp
  | true =>
    have q := congrArg (fun n : Nat => n.testBit i) b
    simp [a i e] at q
    simp [q]

theorem incompatible {x y z : Nat} (a : x &&& z = 0) (b : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have u := congrArg (fun n : Nat => n.testBit i) a
  have v := congrArg (fun n : Nat => n.testBit i) b
  cases e : z.testBit i <;> simp [e] at u v ⊢
  simp [u,v]

def good (mask ban : Nat) (t : Item) :=
  le t.1 mask ∧ (∀ y, t.1 &&& y ≠ 0 → le t.1 y) ∧ ban &&& t.1 = 0 ∧
    (∀ x, le x mask → t.1 &&& x = 0 → x &&& t.2 = 0)

/-- An active row must supply an allowed hit whenever it is still uncovered.
The optional list consists of all shared slots for the private marks. -/
def enough (rs : Board) (mask ban : Nat) :=
  ∀ r ∈ rs, r.1 ≠ 0 → r.1 ≠ ban →
    ∃ t ∈ r.2, le t.1 r.1 ∧ good mask ban t

def extra (ps : List Item) (mask ban : Nat) :=
  ∀ t ∈ ps, t.1 &&& mask ≠ 0 → good mask ban t

def optionalRows (ps : List Item) := ps.map fun t => ((0:Nat),[t])

theorem add_mem {xs : List Item} {f : Nat → List Nat} {x z ban : Nat} {t : Item}
    (mem : t ∈ xs) (zero : x &&& t.2 = 0) (ok : ban &&& t.1 = 0)
    (hit : z ∈ f (x ||| t.1)) : z ∈ add ban xs f x := by
  apply List.mem_flatMap.mpr
  exact ⟨t,mem,by simp [zero,ok,hit]⟩

theorem optional (ps : List Item) (mask ban : Nat) (ex : extra ps mask ban)
    (x) (sub : le x mask) :
    ∃ w ∈ covers ban (optionalRows ps) x, le w mask ∧ le x w ∧
      ∀ t ∈ ps, t.1 &&& mask ≠ 0 → le t.1 w := by
  induction ps generalizing x with
  | nil => exact ⟨x,by simp [optionalRows,covers],sub,ll _,by simp⟩
  | cons t ps ih =>
    have follow : extra ps mask ban := fun u mem => ex u (List.mem_cons_of_mem _ mem)
    by_cases h : t.1 &&& mask = 0
    · obtain ⟨w,hw,wm,xw,good⟩ := ih follow x sub
      refine ⟨w,?_,wm,xw,?_⟩
      · change w ∈ covers ban ((0,[t])::optionalRows ps) x
        rw [covers,if_pos (by decide : ((0:Nat) == 0) = true)]
        exact List.mem_append_left _ hw
      intro u m nz
      rcases List.mem_cons.mp m with rfl|e
      · exact (nz h).elim
      exact good u e nz
    obtain ⟨tm,mono,tb,alone⟩ := ex _ List.mem_cons_self h
    by_cases tx : t.1 &&& x = 0
    · obtain ⟨w,hw,wm,xw,good⟩ := ih follow _ (both sub tm)
      refine ⟨w,?_,wm,lt' (left _ _) xw,?_⟩
      · change w ∈ covers ban ((0,[t])::optionalRows ps) x
        rw [covers,if_pos (by decide : ((0:Nat) == 0) = true)]
        exact List.mem_append_right _ (add_mem List.mem_cons_self (alone _ sub tx) tb hw)
      intro u m nz
      rcases List.mem_cons.mp m with rfl|e
      · exact lt' (right _ _) xw
      exact good u e nz
    obtain ⟨w,hw,wm,xw,good⟩ := ih follow x sub
    refine ⟨w,?_,wm,xw,?_⟩
    · change w ∈ covers ban ((0,[t])::optionalRows ps) x
      rw [covers,if_pos (by decide : ((0:Nat) == 0) = true)]
      exact List.mem_append_left _ hw
    intro u m nz
    rcases List.mem_cons.mp m with rfl|e
    · exact lt' (mono x tx) xw
    exact good u e nz

theorem generate (rs : Board) (ps : List Item) (mask ban : Nat)
    (ok : enough rs mask ban) (ex : extra ps mask ban)
    (x) (sub : le x mask) :
    ∃ w ∈ covers ban (rs ++ optionalRows ps) x, le w mask ∧ le x w ∧
      ∀ t ∈ ps, t.1 &&& mask ≠ 0 → le t.1 w := by
  induction rs generalizing x with
  | nil => exact optional ps mask ban ex x sub
  | cons r rs ih =>
    have follow : enough rs mask ban := fun u mem => ok u (List.mem_cons_of_mem _ mem)
    rw [List.cons_append,covers]
    split
    · obtain ⟨w,hw,wm,xw,q⟩ := ih follow x sub
      exact ⟨w,List.mem_append_left _ hw,wm,xw,q⟩
    next hn =>
      split
      next hit =>
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hit
        obtain ⟨t,tr,inside,tm,_,tb,alone⟩ :=
          ok r List.mem_cons_self (by simpa using hn) hit.1
        obtain ⟨w,hw,wm,xw,q⟩ := ih follow _ (both sub tm)
        exact ⟨w,add_mem tr (alone _ sub (zero_of_le inside hit.2)) tb hw,
          wm,lt' (left _ _) xw,q⟩
      exact ih follow x sub

theorem close_rev {a b : Nat} (h : close a b) : close b a := by
  unfold close at *
  rw [Nat.and_comm b a]
  exact h

def Together (L : List Nat) :=
  L.Nodup ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → close x y

theorem pack (w : List Nat) (h : Together w) (r : List Nat) (sub : w ⊆ r) :
    clique w.length r := by
  suffices ∀ n, ∀ zs z : List Nat, Together z → z ⊆ zs → z.length = n → clique n zs from
    this _ r w h sub rfl
  intro n
  induction n with
  | zero => intro _ _ _ _ _;rfl
  | succ n ih =>
    intro zs z hz incl size
    have len := hz.1.length_le_of_subset incl
    rw [clique,Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega),?_⟩
    clear len
    induction zs with
    | nil =>
      have bad := hz.1.length_le_of_subset incl
      simp [size] at bad
    | cons x xs rec =>
      rw [chooseTail,Bool.or_eq_true]
      by_cases mem : x ∈ z
      · apply Or.inl
        have er : z.erase x ⊆ z := List.erase_subset
        refine ih _ (z.erase x) ⟨hz.1.sublist List.erase_sublist,?_⟩ ?_ ?_
        · exact fun a ha b hb => hz.2 _ (er ha) _ (er hb)
        · intro a ha
          have ne : x ≠ a := fun e => hz.1.not_mem_erase (e.symm ▸ ha)
          exact List.mem_filter.mpr ⟨(List.mem_cons.mp (incl (er ha))).resolve_left
            (fun e => ne e.symm),hz.2 _ mem a (er ha) ne⟩
        rw [List.length_erase_of_mem mem,size,Nat.succ_sub_one]
      exact Or.inr (rec (fun _ hm => (List.mem_cons.mp (incl hm)).resolve_left
        (fun e => mem (e ▸ hm))))

end RepeatFast
end

-- === END W30RepeatSound.lean ===

-- === BEGIN W30RepeatWitness.lean ===
section
namespace RepeatFast

/-- Two marks cannot share two slots. It suffices to check their intersection
has at most one bit. -/
def Near (x y : Nat) := ∀ u v, le u x → le v y → close u v

def demand (rs : Board) (ps : List Item) (r : Row) (m : Nat) :=
  enough rs m r.1 ∧ extra ps m r.1

def options (rs : Board) (ps : List Item) (r : Row) :=
  (covers r.1 (rs ++ optionalRows ps) 0).eraseDups

def YCand (rs : Board) := (covers 0 rs 0).eraseDups

theorem makeY (rs : Board) (mask : Nat) (ok : enough rs mask 0) :
    ∃ w ∈ YCand rs, le w mask := by
  obtain ⟨w,hw,wm,_⟩ := generate rs [] mask 0 ok (by simp [extra]) 0 (lzero mask)
  exact ⟨w,by simpa [YCand,optionalRows] using hw,wm⟩

def Separate (rs : Board) (x y : Nat) :=
  Near x y ∧ ∀ z ∈ YCand rs, le z x → ¬le z y

/-- A pair of residual marks cannot shrink to the same generated support,
since every residual cover needs two different slots. -/
theorem extractY (rs : Board) (L : List Nat) (ok : ∀ x ∈ L, enough rs x 0)
    (pair : L.Pairwise (Separate rs)) :
    ∃ w, w ⊆ YCand rs ∧ w.length = L.length ∧ Together w ∧
      ∀ y ∈ w, ∃ x ∈ L, le y x := by
  induction L with
  | nil => exact ⟨[],by simp,rfl,by simp [Together],by simp⟩
  | cons x xs ih =>
    obtain ⟨hl,rest⟩ := List.pairwise_cons.mp pair
    obtain ⟨w,sub,len,both,prior⟩ := ih (fun _ hx => ok _ (List.mem_cons_of_mem _ hx)) rest
    obtain ⟨y,hy,yx⟩ := makeY _ _ (ok x List.mem_cons_self)
    have notin : y ∉ w := by
      intro e
      obtain ⟨z,hz,yz⟩ := prior _ e
      exact (hl z hz).2 _ hy yx yz
    have link (z) (hz : z ∈ w) : close y z := by
      obtain ⟨u,hu,zu⟩ := prior _ hz
      exact (hl u hu).1 y z yx zu
    refine ⟨y::w,?_,by simp [len],⟨List.nodup_cons.mpr ⟨notin,both.1⟩,?_⟩,?_⟩
    · intro z hz
      exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hy) (fun t => sub t)
    · intro a ha b hb ab
      rcases List.mem_cons.mp ha with rfl|h
      · rcases List.mem_cons.mp hb with rfl|h'
        · exact (ab rfl).elim
        exact link _ h'
      rcases List.mem_cons.mp hb with rfl|h'
      · exact close_rev (link _ h)
      exact both.2 a h b h' ab
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨x,List.mem_cons_self,yx⟩
    obtain ⟨u,hu,zu⟩ := prior _ h
    exact ⟨u,List.mem_cons_of_mem x hu,zu⟩

def target (ps : List Item) : Nat := ps.foldr (fun t v => t.1 ||| v) 0

theorem target_inc (ps : List Item) {x : Nat} (h : ∀ p ∈ ps, le p.1 x) :
    le (target ps) x := by
  induction ps with
  | nil => exact lzero x
  | cons t ts ih =>
    exact both (h t List.mem_cons_self) (ih (fun p hp => h p (List.mem_cons_of_mem t hp)))

def dis (x y : Nat) : Prop := x &&& y = 0

inductive Joint (r : Row → Nat → Prop) : Board → List Nat → Prop where
  | nil : Joint r [] []
  | cons {t : Row} {a : Nat} {ts : Board} {as : List Nat} (ok : r t a) (more : Joint r ts as) : Joint r (t::ts) (a::as)

theorem matching (rs : Board) (ps : List Item) (jobs : Board)
    (masks : List Nat) (ys : List Nat) (bus : Nat) (w : List Nat)
    (hw : w ⊆ ys) (pw : Together w) (six : w.length = 6)
    (ok : Joint (demand rs ps) jobs masks)
    (away : ∀ a ∈ masks, ∀ y ∈ w, ∀ v, le v a → close v y)
    (apart : masks.Pairwise dis)
    (off : ∀ a ∈ masks, dis bus a)
    (full : ∀ p ∈ ps, le p.1 bus ∨ ∃ a ∈ masks, p.1 &&& a ≠ 0) :
    extend (target ps) bus ys (jobs.map (options rs ps)) := by
  induction ok generalizing ys bus with
  | nil =>
    have sub := target_inc (x:=bus) ps (fun p hp => (full p hp).resolve_right (by simp))
    have cp := pack _ pw _ hw
    rw [six] at cp
    simp [extend,landed sub,cp]
  | @cons t a rows rest ha _ ih =>
    obtain ⟨x,xm,xa,_,reach⟩ := generate rs ps a t.1 ha.1 ha.2 0 (lzero a)
    have xb := zero_of_le xa (show a &&& bus = 0 by
      rw [Nat.and_comm];exact off a List.mem_cons_self)
    have inW : w ⊆ ys.filter (close x) := by
      intro y hy
      exact List.mem_filter.mpr ⟨hw hy,away _ List.mem_cons_self y hy x xa⟩
    have cp := pack _ pw _ inW
    rw [six] at cp
    have iso := List.pairwise_cons.mp apart
    rw [List.map_cons,extend,List.any_eq_true]
    refine ⟨x,by simpa [options] using xm,?_⟩
    simp only [xb,beq_self_eq_true,Bool.true_and,cp]
    refine ih _ _ inW (fun u hu => away u (List.mem_cons_of_mem _ hu)) iso.2 ?_ ?_
    · intro b hb
      exact incompatible (off _ (List.mem_cons_of_mem a hb)) (zero_of_le xa (iso.1 b hb))
    intro p hp
    rcases full p hp with h|⟨v,hv,seen⟩
    · exact Or.inl (lt' h (left _ _))
    rcases List.mem_cons.mp hv with rfl|m
    · exact Or.inl (lt' (reach p hp seen) (right _ _))
    exact Or.inr ⟨v,m,seen⟩

structure Model (rs : Board) (ps : List Item) (A Y : List Nat) : Prop where
  size : Y.length = 6
  req : ∀ y ∈ Y, enough rs y 0
  separate : Y.Pairwise (Separate rs)
  privateHit : Joint (demand rs ps) rs A
  cross : ∀ a ∈ A, ∀ y ∈ Y, Near a y
  simple : A.Pairwise dis
  shared : ∀ p ∈ ps, ∃ a ∈ A, p.1 &&& a ≠ 0

theorem sound {rs : Board} {ps : List Item} {A Y : List Nat} (h : Model rs ps A Y) :
    compatible rs ps := by
  obtain ⟨w,hw,len,pw,cover⟩ := extractY rs Y h.req h.separate
  have six := len.trans h.size
  have cp := pack _ pw _ hw
  rw [six] at cp
  unfold compatible
  rw [Bool.and_eq_true]
  refine ⟨cp,?_⟩
  refine matching rs ps rs A _ 0 w hw pw six h.privateHit ?_ h.simple
    (fun _ _ => by simp [dis]) (fun p hp => Or.inr (h.shared p hp))
  intro a ha y hy v va
  obtain ⟨z,hz,yz⟩ := cover _ hy
  exact h.cross a ha z hz v y va yz

end RepeatFast
end

-- === END W30RepeatWitness.lean ===

-- === BEGIN W30RepeatSemantic.lean ===
section
namespace RepeatFast

theorem same {a b : Nat} (m : a &&& b ≠ 0) :
    ∃ i, a.testBit i ∧ b.testBit i := by
  obtain ⟨i,e⟩ := Nat.exists_testBit_of_ne_zero m
  exact ⟨i,by simpa using e⟩

theorem no {a b : Nat} (h : ∀ i, a.testBit i → b.testBit i → False) : a &&& b = 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,x,y⟩ := same bad
  exact h i x y

theorem twoLe {i y : Nat} (hy : y.testBit i) : le (2^i) y := by
  intro q h
  have e : i = q := by simpa [Nat.testBit_two_pow] using h
  exact e ▸ hy

theorem share {a b i : Nat} (ha : a.testBit i) (hb : b.testBit i) : a &&& b ≠ 0 := by
  intro e
  have p : (a &&& b).testBit i := by simp [ha,hb]
  simp [e] at p

theorem touching {a b : Nat}
    (isolated : ∀ i j, a.testBit i → b.testBit i → a.testBit j → b.testBit j → i = j) :
    Near a b := by
  intro u v ua vb
  by_cases zero : u &&& v = 0
  · simp [close,zero]
  obtain ⟨i,ui,vi⟩ := same zero
  have eq : u &&& v = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases h : i = j
    · subst j;simp [ui,vi]
    have none : u.testBit j → v.testBit j → False :=
      fun uj vj => h (isolated _ _ (ua i ui) (vb i vi) (ua j uj) (vb j vj))
    cases p : u.testBit j with
    | false => simp [h]
    | true =>
      have nv : v.testBit j = false := by
        cases q : v.testBit j
        · rfl
        exact (none p q).elim
      simp [nv,h]
  unfold close
  rw [eq]
  apply beq_iff_eq.mpr
  apply no
  intro j a b
  have e : i = j := by simpa [Nat.testBit_two_pow] using a
  subst j
  simp at b

def well (r : Row) := r.1 ≠ 0 ∧ ∀ t ∈ r.2, t.1 ≠ 0 ∧ le t.1 r.1

theorem from_add {ban x w : Nat} {rows : Board} {r : Row}
    (ok : well r) (h : w ∈ add ban r.2 (covers ban rows) x) :
    ∃ t ∈ r.2, w ∈ covers ban rows (x ||| t.1) ∧ r.1 &&& (x ||| t.1) ≠ 0 := by
  obtain ⟨t,ht,hit⟩ := List.mem_flatMap.mp h
  have z : w ∈ covers ban rows (x ||| t.1) := by
    split at hit
    · exact hit
    simp at hit
  obtain ⟨nz,sub⟩ := ok.2 _ ht
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero nz
  exact ⟨t,ht,z,share (sub _ hi) (by simp [hi])⟩

theorem covered (rs : Board) (x z : Nat) (ok : ∀ r ∈ rs, well r)
    (w : z ∈ covers 0 rs x) :
    le x z ∧ ∀ r ∈ rs, r.1 &&& z ≠ 0 := by
  induction rs generalizing x with
  | nil =>
    have eq : z = x := by simpa [covers] using w
    exact ⟨eq.symm ▸ ll _,by simp⟩
  | cons r rs ih =>
    have kr := ok _ List.mem_cons_self
    have go := fun x => ih x (fun u h => ok u (List.mem_cons_of_mem _ h))
    have next (x' : Nat) (ww : z ∈ covers 0 rs x') (xx : le x x') (m : r.1 &&& x' ≠ 0) :
        le x z ∧ ∀ t ∈ r::rs, t.1 &&& z ≠ 0 := by
      obtain ⟨xz,tail⟩ := go _ ww
      refine ⟨lt' xx xz,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · obtain ⟨i,ri,xi⟩ := same m
        exact share ri (xz i xi)
      exact tail t h
    rw [covers,if_neg (by simpa using kr.1 : ¬(r.1 == 0) = true)] at w
    split at w
    · obtain ⟨t,_,hit,c⟩ := from_add kr w
      exact next _ hit (left _ _) c
    next h =>
      exact next _ w (ll x) (fun e => h (by simp [e,kr.1]))

theorem separate_of_common {rs : Board} {a b : Nat} (live : rs ≠ [])
    (valid : ∀ r ∈ rs, well r) (hole : ∀ i, ∃ r ∈ rs, r.1.testBit i = false)
    (isolated : ∀ i j, a.testBit i → b.testBit i → a.testBit j → b.testBit j → i = j) :
    Separate rs a b := by
  refine ⟨touching isolated,?_⟩
  intro z hz za zb
  have mem : z ∈ covers 0 rs 0 := by simpa [YCand] using hz
  have cov := (covered rs 0 z valid mem).2
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil rs live
  obtain ⟨i,_,zi⟩ := same (cov _ hr)
  obtain ⟨t,ht,off⟩ := hole i
  obtain ⟨j,tj,zj⟩ := same (cov _ ht)
  have eq := isolated i j (za i zi) (zb i zi) (za j zj) (zb j zj)
  rw [← eq,off] at tj
  contradiction

noncomputable def mark (keys : List Nat) (F : Nat → Prop) : Nat := by
  classical
  exact keys.foldr (fun i z => if F i then z ||| 2^i else z) 0

theorem readMark {keys : List Nat} {F : Nat → Prop} {i} :
    (mark keys F).testBit i ↔ i ∈ keys ∧ F i := by
  classical
  unfold mark
  induction keys with
  | nil => simp
  | cons j ks ih =>
    rw [List.foldr_cons,List.mem_cons]
    by_cases fj : F j
    · rw [if_pos fj,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow]
      by_cases ij : i = j
      · subst j;simp [fj]
      simp [ij,Ne.symm ij]
    rw [if_neg fj,ih]
    by_cases ij : i = j
    · subst j;simp [fj]
    simp [ij]

theorem singleGood {ban : Nat} {t : Item} {keys : List Nat} {F : Nat → Prop} {i}
    (sym : t.1 = 2^i) (active : i ∈ keys) (hit : F i)
    (off : ban.testBit i = false)
    (one : ∀ j ∈ keys, F j → t.2.testBit j → i = j) :
    good (mark keys F) ban t := by
  unfold good
  rw [sym]
  refine ⟨twoLe (readMark.mpr ⟨active,hit⟩),?_,?_,?_⟩
  · intro y e
    obtain ⟨j,hj,yj⟩ := same e
    have eq : i = j := by simpa [Nat.testBit_two_pow] using hj
    subst j
    exact twoLe yj
  · apply no
    intro j bj hj
    have eq : i = j := by simpa [Nat.testBit_two_pow] using hj
    subst j
    simp [off] at bj
  intro x sub missing
  apply no
  intro j xj tj
  obtain ⟨jm,hj⟩ := readMark.mp (sub _ xj)
  have eq := one j jm hj tj
  subst j
  exact share (Nat.testBit_two_pow_self) xj missing

end RepeatFast
end

-- === END W30RepeatSemantic.lean ===

-- === BEGIN W30RepeatIncidence.lean ===
section
namespace RepeatFast

def access (keys : List Nat) (rs : Board) (F : Nat → Prop) (ban : Nat) : Prop :=
  ∀ r ∈ rs, r.1 ≠ ban → ∃ t ∈ r.2, ∃ i ∈ keys,
    t.1 = 2^i ∧ F i ∧ ban.testBit i = false ∧
    ∀ j ∈ keys, F j → t.2.testBit j → i = j

def rare (keys : List Nat) (F G : Nat → Prop) : Prop :=
  ∀ i ∈ keys, ∀ j ∈ keys, F i → G i → F j → G j → i = j

/-- The row r requests a slot, listed in r.2. The private mark of this row
is excluded from every such slot. A residual mark must meet every row.
The second part of each token records which slots clash on an axis. -/
structure Incidence (rs : Board) (ps : List Item) (keys : List Nat)
    (A : Row → Nat → Prop) (Y : Nat → Nat → Prop) : Prop where
  live : rs ≠ []
  valid : ∀ r ∈ rs, well r
  hole : ∀ i, ∃ r ∈ rs, r.1.testBit i = false
  row : ∀ r ∈ rs, access keys rs (A r) r.1
  other : ∀ n < 6, access keys rs (Y n) 0
  once : rs.Pairwise (fun r s => ∀ i ∈ keys, A r i → A s i → False)
  one : ∀ n m, n ≠ m → rare keys (Y n) (Y m)
  different : ∀ r ∈ rs, ∀ n < 6, rare keys (A r) (Y n)
  shared : ∀ p ∈ ps, ∃ i ∈ keys, p.1 = 2^i ∧ (∃ r ∈ rs, A r i) ∧
    ∀ r ∈ rs, A r i → r.1.testBit i = false ∧
      ∀ j ∈ keys, A r j → p.2.testBit j → i = j

variable {rs : Board} {ps : List Item} {keys : List Nat}
variable {A : Row → Nat → Prop} {Y : Nat → Nat → Prop}

theorem access.sufficient {F : Nat → Prop} {ban : Nat}
    (h : access keys rs F ban) (valid : ∀ r ∈ rs, well r) :
    enough rs (mark keys F) ban := by
  intro r hr _ ne
  obtain ⟨t,ht,i,ik,ti,hit,off,one⟩ := h _ hr ne
  exact ⟨t,ht,((valid _ hr).2 _ ht).2,singleGood ti ik hit off one⟩

theorem rare.atMostOne {F G : Nat → Prop} (h : rare keys F G) :
    ∀ i j, (mark keys F).testBit i → (mark keys G).testBit i →
      (mark keys F).testBit j → (mark keys G).testBit j → i = j := by
  intro i j fi gi fj gj
  obtain ⟨ik,fi⟩ := readMark.mp fi
  obtain ⟨jk,fj⟩ := readMark.mp fj
  exact h i ik j jk fi (readMark.mp gi).2 fj (readMark.mp gj).2

theorem incidence_model (s : Incidence rs ps keys A Y) :
    Model rs ps (rs.map (fun r => mark keys (A r)))
      ((List.range 6).map fun i => mark keys (Y i)) := by
  refine ⟨by simp,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (s.other _ (List.mem_range.mp hi)).sufficient s.valid
  · rw [List.pairwise_map]
    have nd : (List.range 6).Pairwise (· ≠ ·) := List.nodup_range
    exact nd.imp (fun {i j} ne => separate_of_common s.live s.valid s.hole
      (s.one i j ne).atMostOne)
  · suffices ∀ rows : Board, rows ⊆ rs → Joint (demand rs ps) rows
        (rows.map fun r => mark keys (A r)) from this rs (fun _ h => h)
    intro rows
    induction rows with
    | nil => intro _; exact Joint.nil
    | cons r rows ih =>
      intro sub
      have hr : r ∈ rs := sub List.mem_cons_self
      apply Joint.cons
      · refine ⟨(s.row r hr).sufficient s.valid,?_⟩
        intro t ht nz
        obtain ⟨i,ik,ti,_,uniq⟩ := s.shared t ht
        obtain ⟨j,jt,jm⟩ := same nz
        rw [ti,Nat.testBit_two_pow] at jt
        have e : i = j := of_decide_eq_true jt
        subst j
        have seen := (readMark.mp jm).2
        exact singleGood ti ik seen (uniq r hr seen).1 (uniq r hr seen).2
      exact ih fun _ h => sub (List.mem_cons_of_mem _ h)
  · intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact touching (s.different _ hr _ (List.mem_range.mp hi)).atMostOne
  · rw [List.pairwise_map]
    apply s.once.imp
    intro r t away
    apply no
    intro i ri ti
    exact away i (readMark.mp ri).1 (readMark.mp ri).2 (readMark.mp ti).2
  intro p hp
  obtain ⟨i,ik,pi,⟨r,hr,hit⟩,_⟩ := s.shared p hp
  refine ⟨mark keys (A r),List.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
  rw [pi]
  exact share Nat.testBit_two_pow_self (readMark.mpr ⟨ik,hit⟩)

def Rejected (x : Board × List Item) :=
  ∀ keys A Y, Incidence x.1 x.2 keys A Y → False

theorem reject {xs : List (Board × List Item)}
    (h : xs.all (fun z => !(compatible z.1 z.2)) = true) :
    ∀ t ∈ xs, Rejected t := by
  intro t ht keys A Y s
  have pass := sound (incidence_model s)
  have fail := List.all_eq_true.mp h t ht
  simp [pass] at fail

end RepeatFast
end

-- === END W30RepeatIncidence.lean ===

-- === BEGIN W30RepeatFrame.lean ===
section
namespace RepeatFast
namespace Chart

abbrev U := Fin 5
abbrev I := Fin 6
abbrev C := I × I × I
abbrev M := U ⊕ I
abbrev Grid := U → I → C

def shareAxis (c d : C) : Prop :=
  c.1 = d.1 ∨ c.2.1 = d.2.1 ∨ c.2.2 = d.2.2
def uses (B : Grid) (k : U) (d : C) : Prop := ∃ v, B k v = d
def twice (B : Grid) (d : C) : Prop := ∃ i k, i ≠ k ∧ uses B i d ∧ uses B k d

/-- This part of the geometric hypothesis is independent of the additive labels. -/
structure Facts (B : Grid) (H : M → C → Prop) : Prop where
  cover : ∀ i w, w ≠ .inl i → ∃ j, H w (B i j)
  miss : ∀ i j, ¬ H (.inl i) (B i j)
  shared : ∀ i j k l, i ≠ k → B i j = B k l → ∃ a, H (.inl a) (B i j)
  simple : ∀ i j d, H (.inl i) d → H (.inl j) d → i = j
  clash : ∀ w d e, H w d → H w e → shareAxis d e → d = e
  pair : ∀ w z d e, w ≠ z → H w d → H w e → H z d → H z e → d = e

def describes (keys : List Nat) (cell : Nat → C) (t : Item) (i : Nat) :=
  i ∈ keys ∧ t.1 = 2^i ∧ ∀ j ∈ keys, t.2.testBit j → shareAxis (cell i) (cell j)

/-- A certificate of embedding into a tabulated board. Decoding maps integers
to the original coordinates, so any permutations of users, axes or indices can
be absorbed by the embedding. No recourse to mark assignments is needed. -/
structure Encoding (B : Grid) (rs : Board) (ps : List Item) where
  keys : List Nat
  cell : Nat → C
  who : Row → U
  onto : ∀ i, ∃ r ∈ rs, who r = i
  unique : rs.Pairwise (fun r s => who r ≠ who s)
  consistent : ∀ r ∈ rs, ∀ s ∈ rs, who r = who s → r.1 = s.1
  wellformed : ∀ r ∈ rs, well r
  one : ∀ i ∈ keys, ∀ j ∈ keys, cell i = cell j → i = j
  domain : ∀ r ∈ rs, ∀ i, r.1.testBit i → i ∈ keys ∧ uses B (who r) (cell i)
  menu : ∀ r ∈ rs, ∀ j, ∃ t ∈ r.2, ∃ i, describes keys cell t i ∧ cell i = B (who r) j
  extra : ∀ p ∈ ps, ∃ i, describes keys cell p i ∧ twice B (cell i)

variable {B : Grid} {H : M → C → Prop} {rs : Board} {ps : List Item}

theorem Facts.sharedHit (s : Facts B H) {d : C} (two : twice B d) :
    ∃ a, H (.inl a) d := by
  obtain ⟨i,k,ne,⟨j,rfl⟩,⟨l,hl⟩⟩ := two
  exact s.shared i j k l ne hl.symm

theorem Facts.absent (s : Facts B H) (d : C) : ∃ a, ¬uses B a d := by
  apply Classical.byContradiction
  intro bad
  have all (a) : uses B a d := Classical.byContradiction (fun h => bad ⟨a,h⟩)
  obtain ⟨a,ha⟩ := s.sharedHit (d:=d) ⟨0,1,by decide,all _,all _⟩
  obtain ⟨j,rfl⟩ := all a
  exact s.miss _ _ ha

def residual (n : Nat) : M := .inr ⟨n%6,Nat.mod_lt n (by decide)⟩

theorem make (s : Facts B H) (e : Encoding B rs ps) :
    Incidence rs ps e.keys
      (fun r i => H (.inl (e.who r)) (e.cell i))
      (fun n i => n < 6 ∧ H (residual n) (e.cell i)) := by
  have avoid (r) (hr : r ∈ rs) (i) (hit : H (.inl (e.who r)) (e.cell i)) :
      r.1.testBit i = false := by
    cases p : r.1.testBit i with
    | false => rfl
    | true =>
      obtain ⟨j,hj⟩ := (e.domain r hr i p).2
      rw [← hj] at hit
      exact (s.miss _ _ hit).elim
  have isolated (w) (t i) (h : describes e.keys e.cell t i) (ht : H w (e.cell i))
      (j) (jk : j ∈ e.keys) (hj : H w (e.cell j)) (bit : t.2.testBit j) : i = j :=
    e.one i h.1 j jk (s.clash w _ _ ht hj (h.2.2 j jk bit))
  have meet (w : M) (ban : Nat)
      (off : ∀ r ∈ rs, r.1 ≠ ban → w ≠ .inl (e.who r))
      (skip : ∀ i, H w (e.cell i) → ban.testBit i = false) :
      access e.keys rs (fun i => H w (e.cell i)) ban := by
    intro r hr ne
    obtain ⟨j,hj⟩ := s.cover _ w (off r hr ne)
    obtain ⟨t,ht,i,desc,cell⟩ := e.menu r hr j
    rw [← cell] at hj
    exact ⟨t,ht,i,desc.1,desc.2.1,hj,skip i hj,isolated w t i desc hj⟩
  have bound (w z : M) (ne : w ≠ z) :
      rare e.keys (fun i => H w (e.cell i)) (fun i => H z (e.cell i)) := by
    intro i hi j hj a b c d
    exact e.one i hi j hj (s.pair w z _ _ ne a c b d)
  refine ⟨?_,e.wellformed,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨r,hr,_⟩ := e.onto 0
    intro eq
    simp [eq] at hr
  · intro i
    obtain ⟨u,miss⟩ := s.absent (e.cell i)
    obtain ⟨r,hr,hu⟩ := e.onto u
    refine ⟨r,hr,?_⟩
    cases bit : r.1.testBit i with
    | false => rfl
    | true => exact (miss (hu ▸ (e.domain r hr i bit).2)).elim
  · intro a ha
    refine meet _ _ ?_ (avoid a ha)
    intro r hr ne eq
    exact ne (e.consistent r hr a ha (Sum.inl.inj eq).symm)
  · intro n hn
    have sub := meet (residual n) 0 (fun _ _ _ e => by cases e) (fun _ _ => Nat.zero_testBit _)
    simpa [hn] using sub
  · apply e.unique.imp
    intro r t ne i _ x y
    exact ne (s.simple _ _ _ x y)
  · intro n m ne
    intro i ik j jk a b c d
    have hn := a.1
    have hm₀ := b.1
    refine bound _ _ ?_ i ik j jk a.2 b.2 c.2 d.2
    intro h
    have hm := congrArg Fin.val (Sum.inr.inj h)
    change n%6 = m%6 at hm
    omega
  · intro r _ n hn
    have zz := bound (.inl (e.who r)) (residual n) (fun h => by cases h)
    simpa [hn] using zz
  intro p hp
  obtain ⟨i,desc,two⟩ := e.extra p hp
  obtain ⟨a,ha⟩ := s.sharedHit two
  obtain ⟨r,hr,eq⟩ := e.onto a
  refine ⟨i,desc.1,desc.2.1,⟨r,hr,?_⟩,?_⟩
  · exact eq.symm ▸ ha
  intro r' h' hit
  exact ⟨avoid _ h' i hit,isolated _ _ _ desc hit⟩

theorem exclude {x : Board × List Item} (h : Rejected x)
    (e : Encoding B x.1 x.2) (s : Facts B H) : False :=
  h _ _ _ (make s e)

end Chart
end RepeatFast
end

-- === END W30RepeatFrame.lean ===

-- === BEGIN W30RepeatRanker.lean ===
section
namespace RepeatFast.Chart

abbrev Key := I ⊕ I ⊕ I
abbrev Expr := Key → Int

def a (i : I) : Key := .inl i
def b (i : I) : Key := .inr (.inl i)
def c (i : I) : Key := .inr (.inr i)

def elimVars := (List.finRange 6).map a ++ (List.finRange 6).map b ++ (List.finRange 6).map c

def unit (x : Key) : Expr := fun y => if y = x then 1 else 0
def diff (x y : Key) : Expr := fun i => unit x i - unit y i
def relation (z : C) : Expr := fun i => unit (a z.1) i + unit (b z.2.1) i + unit (c z.2.2) i

def rows (B : Grid) : List Expr :=
  (List.finRange 5).flatMap fun u => (List.finRange 6).map fun i => relation (B u i)

def kill (i : Key) (p r : Expr) : Expr := fun k => p i * r k - r i * p k

def clearAll : List Key → List Expr → Expr → Expr
  | [], _, r => r
  | i::is, ps, r =>
    match ps.find? (fun p => p i != 0) with
    | none => clearAll is ps r
    | some p => clearAll is (ps.map (kill i p)) (kill i p r)

def nonzero (B : Grid) (x y : Key) :=
  ∃ k, clearAll elimVars (rows B) (diff x y) k ≠ 0

/-- An abstract vanishing predicate separates the exact-integer calculation
from the real arithmetic used to justify the initial constraints. -/
structure Evaluator (B : Grid) (P : Expr → Prop) : Prop where
  null : P (fun _ => 0)
  item : ∀ u i, P (relation (B u i))
  clear : ∀ i p r, p i ≠ 0 → P p → (P (kill i p r) ↔ P r)

variable {B : Grid} {P : Expr → Prop}

theorem transport (ev : Evaluator B P) (ks : List Key) (ps : List Expr) (r : Expr)
    (ok : ∀ p ∈ ps, P p) : P (clearAll ks ps r) ↔ P r := by
  induction ks generalizing ps r with
  | nil => rfl
  | cons i is ih =>
    rw [clearAll]
    cases eq : ps.find? (fun p => p i != 0) with
    | none => exact ih _ _ ok
    | some p =>
      have mem := List.mem_of_find?_eq_some eq
      have nz : p i ≠ 0 := by simpa using List.find?_some eq
      have pass := ev.clear i p r nz (ok p mem)
      refine Iff.trans (ih _ _ ?_) pass
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact (ev.clear _ _ _ nz (ok p mem)).mpr (ok v hv)

theorem detectable (ev : Evaluator B P) (x y : Key) (ne : ¬P (diff x y)) :
    nonzero B x y := by
  apply Classical.byContradiction
  intro no
  have zero : clearAll elimVars (rows B) (diff x y) = (fun _ => 0) := by
    funext k
    exact Classical.byContradiction (fun h => no ⟨k,h⟩)
  have ok : ∀ r ∈ rows B, P r := by
    intro r hr
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact ev.item u i
  apply ne
  apply (transport ev _ _ _ ok).mp
  rw [zero]
  exact ev.null

def phaseOK {α : Type} [Add α] [Zero α] (B : Grid) (phase : Key → α) :=
  ∀ u i, phase (a (B u i).1) + phase (b (B u i).2.1) + phase (c (B u i).2.2) = 0

def untied {α : Type} (B : Grid) (phase : Key → α) (s : I → Key) :=
  ∀ i j, i ≠ j → phase (s i) = phase (s j) → nonzero B (s i) (s j)

def viable (B : Grid) (α : Type) [Add α] [Zero α] :=
  ∃ phase : Key → α, phaseOK B phase ∧ untied B phase a ∧ untied B phase b ∧ untied B phase c

def axisSep {α : Type} (P : Expr → Prop) (phase : Key → α) (s : I → Key) :=
  ∀ i j, phase (s i) = phase (s j) → P (diff (s i) (s j)) → i = j

theorem reduce_phase {α : Type} [Add α] [Zero α] (ev : Evaluator B P) (phase : Key → α)
    (ok : phaseOK B phase)
    (h₁ : axisSep P phase a) (h₂ : axisSep P phase b) (h₃ : axisSep P phase c) :
    viable B α := by
  have pass (s) (hs : axisSep P phase s) : untied B phase s :=
    fun i j ne eq => detectable ev _ _ (fun kd => ne (hs i j eq kd))
  exact ⟨phase,ok,pass _ h₁,pass _ h₂,pass _ h₃⟩

end RepeatFast.Chart
end

-- === END W30RepeatRanker.lean ===

-- === BEGIN W30RepeatRule.lean ===
section
namespace RepeatFast.Chart

def popular (B : Grid) (d : C) := ∃ i, ∀ k, k ≠ i → uses B k d

/-- The only remaining obligation involves ordered finite index sets and
integer reduction of fixed 18-column arrays. There are no projective coordinates. -/
structure Candidate (B : Grid) (α : Type) [Add α] [Zero α] : Prop where
  balanced : viable B α
  axes : ∀ i, (∀ z, ∃ j, (B i j).1 = z) ∧
    (∀ z, ∃ j, (B i j).2.1 = z) ∧ (∀ z, ∃ j, (B i j).2.2 = z)
  different : ∀ i k, i ≠ k → ∃ d, uses B i d ∧ ¬uses B k d
  missing : ∀ d, ∃ a, ¬uses B a d
  single : ∀ d e, popular B d → popular B e → d = e
  start : ∃ i j k l, i ≠ k ∧ B i j = B k l

abbrev Catalogue := List (Board × List Item)

/-- A certificate need only exhibit a permutation of the occupied cells, with
slot masks matching the recovered users and axis intersections. -/
def Exhaustive (L : Catalogue) (α : Type) [Add α] [Zero α] :=
  ∀ B, Candidate B α → ∃ x ∈ L, Nonempty (Encoding B x.1 x.2)

theorem from_tests {L : Catalogue} {α : Type} [Add α] [Zero α]
    (cover : Exhaustive L α) (done : ∀ x ∈ L, Rejected x)
    {B : Grid} (c : Candidate B α) {H : M → C → Prop} (f : Facts B H) : False := by
  obtain ⟨x,hx,⟨e⟩⟩ := cover B c
  exact exclude (done _ hx) e f

abbrev Verified := { xs : Catalogue // xs.all (fun z => !(compatible z.1 z.2)) = true }

def merge (groups : List Verified) : Catalogue := groups.flatMap (fun z => z.val)

theorem batch (groups : List Verified) : ∀ x ∈ merge groups, Rejected x := by
  intro x hx
  obtain ⟨group,_,inGroup⟩ := List.mem_flatMap.mp hx
  exact reject group.property _ inGroup

end RepeatFast.Chart
end

-- === END W30RepeatRule.lean ===

-- === BEGIN W30RepeatTemplate.lean ===
section
namespace RepeatFast.Chart

/-- A catalogue entry before masks and positions have been computed. -/
structure Template where
  cells : List C
  deck : U → List C
  extras : List C

/-- Send old coordinates back to an arbitrary grid. The order inside a row
is immaterial. No condition on unused cells or unused marks is needed. -/
structure Placement (B : Grid) (t : Template) where
  cell : C → C
  one : ∀ x y, cell x = cell y → x = y
  clash : ∀ x y, shareAxis x y → shareAxis (cell x) (cell y)
  order : U → U
  inj : ∀ i j, order i = order j → i = j
  onto : ∀ u, ∃ i, order i = u
  domain : ∀ i x, x ∈ t.deck i → x ∈ t.cells ∧ uses B (order i) (cell x)
  menu : ∀ i j, ∃ x ∈ t.deck i, cell x = B (order i) j
  extra : ∀ x ∈ t.extras, x ∈ t.cells ∧ twice B (cell x)

namespace Template

variable (t : Template)
def key (x : C) := t.cells.idxOf x
def read (n : Nat) : C := (t.cells[n]?).getD (0,0,0)
def codes := t.cells.map t.key
def mask (xs : List C) : Nat := xs.foldr (fun x z => 2 ^ t.key x ||| z) 0
def near (x : C) : List C :=
  t.cells.filter (fun y => x.1 == y.1 || x.2.1 == y.2.1 || x.2.2 == y.2.2)
def token (x : C) : Item := (2 ^ t.key x, t.mask (t.near x))
def row (i : U) : Row := (t.mask (t.deck i), (t.deck i).map t.token)
def board : Board := (List.finRange 5).map t.row
def entry : Board × List Item := (t.board,t.extras.map t.token)

theorem bit (n : Nat) (xs : List C) :
    (t.mask xs).testBit n ↔ ∃ x ∈ xs, t.key x = n := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    change (2^t.key x ||| t.mask xs).testBit n ↔ _
    simp [Nat.testBit_two_pow,ih]

theorem inverse (x : C) (hx : x ∈ t.cells) : t.read (t.key x) = x := by
  have lt := List.idxOf_lt_length_iff.mpr hx
  unfold key read
  rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

theorem recover (n : Nat) (hn : n ∈ t.codes) : t.key (t.read n) = n := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
  rw [t.inverse x hx]

theorem member (x : C) (hx : x ∈ t.cells) : t.key x ∈ t.codes :=
  List.mem_map.mpr ⟨x,hx,rfl⟩

theorem soundBit (x : C) (n : Nat) (h : (t.token x).2.testBit n) :
    shareAxis x (t.read n) := by
  obtain ⟨y,hy,rfl⟩ := (t.bit n _).mp h
  obtain ⟨hm,eq⟩ := List.mem_filter.mp hy
  rw [t.inverse y hm]
  simpa [shareAxis,or_assoc] using eq

theorem marked (i : U) (x : C) (hx : x ∈ t.deck i) :
    (t.row i).1.testBit (t.key x) :=
  (t.bit _ _).mpr ⟨x,hx,rfl⟩

theorem listed (i : U) : t.row i ∈ t.board :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

variable {B : Grid} (p : Placement B t)
include p

theorem coversBit (i : U) (n : Nat) (h : (t.row i).1.testBit n) :
    n ∈ t.codes ∧ uses B (p.order i) (p.cell (t.read n)) := by
  obtain ⟨x,hx,rfl⟩ := (t.bit n _).mp h
  obtain ⟨hc,hu⟩ := p.domain i x hx
  rw [t.inverse x hc]
  exact ⟨t.member x hc,hu⟩

theorem describesToken (x : C) (hx : x ∈ t.cells) :
    describes t.codes (fun n => p.cell (t.read n)) (t.token x) (t.key x) := by
  refine ⟨t.member x hx,rfl,?_⟩
  intro n _ bit
  dsimp only
  rw [t.inverse x hx]
  exact p.clash _ _ (t.soundBit x n bit)

theorem properRow (i : U) : well (t.row i) := by
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx,_⟩ := p.menu i 0
    have bit := t.marked i x hx
    intro z
    rw [z] at bit
    exact Bool.false_ne_true ((Nat.zero_testBit _).symm.trans bit)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ⟨Nat.ne_of_gt (Nat.pow_pos (by decide)),twoLe (t.marked i x hx)⟩

theorem decode (differs : ∀ i j, i ≠ j → ∃ d, uses B i d ∧ ¬uses B j d) :
    Nonempty (Encoding B t.entry.1 t.entry.2) := by
  have inj (i j) (e : t.row i = t.row j) : i = j := by
    apply p.inj
    apply Classical.byContradiction
    intro ne
    obtain ⟨d,⟨a,rfl⟩,no⟩ := differs _ _ ne
    obtain ⟨x,hx,ex⟩ := p.menu i a
    have bit := t.marked i x hx
    rw [e] at bit
    have h := (t.coversBit p j _ bit).2
    rw [t.inverse _ (p.domain _ _ hx).1,ex] at h
    exact no h
  have inv (r : Row) : ∃ u, ∀ i, r = t.row i → u = p.order i := by
    by_cases e : ∃ i, r = t.row i
    · obtain ⟨i,hi⟩ := e
      exact ⟨p.order i,fun j hj => congrArg p.order (inj i j (hi.symm.trans hj))⟩
    exact ⟨0,fun i hi => (e ⟨i,hi⟩).elim⟩
  let who (r : Row) := Classical.choose (inv r)
  have eq (i) : who (t.row i) = p.order i := Classical.choose_spec (inv _) i rfl
  refine ⟨⟨t.codes,fun n => p.cell (t.read n),who,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro u
    obtain ⟨i,hi⟩ := p.onto u
    exact ⟨_,t.listed i,(eq i).trans hi⟩
  · apply List.pairwise_map.mpr
    apply (List.nodup_finRange 5).imp
    intro i j h ne
    exact h (p.inj i j ((eq i).symm.trans (ne.trans (eq j))))
  · intro r hr s hs same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    rw [eq i,eq j] at same
    rw [p.inj i j same]
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact t.properRow p i
  · intro i hi j hj e
    exact (t.recover i hi).symm.trans ((congrArg t.key (p.one _ _ e)).trans (t.recover j hj))
  · intro r hr n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rw [eq i]
    exact t.coversBit p i n hn
  · intro r hr j
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,xe⟩ := p.menu i j
    have inC := (p.domain i x hx).1
    refine ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,_,t.describesToken p x inC,?_⟩
    rw [eq i,t.inverse x inC]
    exact xe
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  obtain ⟨inC,twice⟩ := p.extra x hx
  refine ⟨_,t.describesToken p x inC,?_⟩
  rw [t.inverse x inC]
  exact twice

end Template

def Reached (L : Catalogue) (B : Grid) :=
  ∃ t : Template, t.entry ∈ L ∧ Nonempty (Placement B t)

theorem enough {L : Catalogue} {α : Type} [Add α] [Zero α]
    (h : ∀ B, Candidate B α → Reached L B) : Exhaustive L α := by
  intro B c
  obtain ⟨t,ht,⟨p⟩⟩ := h B c
  exact ⟨_,ht,t.decode p c.different⟩

end RepeatFast.Chart
end

-- === END W30RepeatTemplate.lean ===

-- === BEGIN W30RepeatPack.lean ===
section
namespace RepeatFast.Chart

/-- A diagram is represented by five blocks of six entries. Each entry is a
six-bit octal pair, giving two coordinates, with the first coordinate implicit. -/
def oct (n : Nat) : I := ⟨(n % 8) % 6,Nat.mod_lt _ (by decide)⟩
def unpack (n : Nat) (u : U) (i : I) : C :=
  let x := n >>> (36 * u.val + 6 * i.val)
  (i, oct x, oct (x >>> 3))

def deckOf (B : Grid) (u : U) := (List.finRange 6).map (B u)

def many (B : Grid) (x : C) : Bool :=
  ((List.finRange 5).filter fun i => (deckOf B i).contains x).length > 1

def index (x : C) : Nat := x.1.val * 36 + x.2.1.val * 6 + x.2.2.val

def insert (x : C) : List C → List C
  | [] => [x]
  | y::ys => if index x ≤ index y then x::y::ys else y :: insert x ys

def ordered (xs : List C) := xs.foldr insert []

def table (B : Grid) : Template :=
  let cells := ordered (((List.finRange 5).flatMap (deckOf B)).eraseDups)
  ⟨cells,deckOf B,cells.filter (many B)⟩

def showEntry (n : Nat) := (table (unpack n)).entry
end RepeatFast.Chart
end

-- === END W30RepeatPack.lean ===

-- === BEGIN W30RepeatSimilar.lean ===
section
namespace RepeatFast.Chart

structure Similar (B D : Grid) where
  cell : C → C
  one : ∀ x y, cell x = cell y → x = y
  clash : ∀ x y, shareAxis x y → shareAxis (cell x) (cell y)
  order : U → U
  inj : ∀ i j, order i = order j → i = j
  onto : ∀ u, ∃ i, order i = u
  forward : ∀ i j, uses B (order i) (cell (D i j))
  backward : ∀ i j, ∃ k, cell (D i k) = B (order i) j

theorem mem_insert (x y : C) (xs : List C) :
    y ∈ insert x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons a as ih =>
    rw [insert]
    split
    · simp
    · simp only [List.mem_cons,ih]
      exact or_left_comm

theorem mem_ordered (x : C) (xs : List C) :
    x ∈ ordered xs ↔ x ∈ xs := by
  unfold ordered
  induction xs with
  | nil => rfl
  | cons a as ih => simp [mem_insert,ih]

theorem stored (D : Grid) (i : U) (x : C) (hx : x ∈ deckOf D i) :
    x ∈ (table D).cells := by
  unfold table
  dsimp only
  rw [mem_ordered,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hx⟩

theorem doubled (D : Grid) (x : C) (h : many D x) :
    ∃ i j, i ≠ j ∧ x ∈ deckOf D i ∧ x ∈ deckOf D j := by
  let f (u : U) := (deckOf D u).contains x
  let xs := (List.finRange 5).filter f
  have length : 1 < xs.length := of_decide_eq_true h
  have unique : xs.Nodup := List.Pairwise.sublist (List.filter_sublist) (List.nodup_finRange 5)
  have hit (u : U) (hu : u ∈ xs) : x ∈ deckOf D u :=
    List.contains_iff_mem.mp (List.mem_filter.mp hu).2
  cases eq : xs with
  | nil => simp [eq] at length
  | cons a as =>
    cases as with
    | nil => simp [eq] at length
    | cons b bs =>
      rw [eq] at unique
      refine ⟨a,b,?_,hit _ (by rw [eq]; simp),hit _ (by rw [eq]; simp)⟩
      intro e
      exact (List.nodup_cons.mp unique).1 (by simp [e])

theorem Similar.place {B D : Grid} (s : Similar B D) :
    Nonempty (Placement B (table D)) := by
  have member (i) (x) (h : x ∈ deckOf D i) : uses B (s.order i) (s.cell x) := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact s.forward i j
  refine ⟨⟨s.cell,s.one,s.clash,s.order,s.inj,s.onto,?_,?_,?_⟩⟩
  · intro i x h
    exact ⟨stored D i x h,member i x h⟩
  · intro i j
    obtain ⟨k,e⟩ := s.backward i j
    exact ⟨_,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩,e⟩
  intro x h
  obtain ⟨mem,hx⟩ := List.mem_filter.mp h
  obtain ⟨i,j,ne,hi,hj⟩ := doubled D x hx
  exact ⟨mem,s.order i,s.order j,fun e => ne (s.inj _ _ e),member i x hi,member j x hj⟩

def Covered (codes : List Nat) (α : Type) [Add α] [Zero α] :=
  ∀ B, Candidate B α → ∃ n ∈ codes, Nonempty (Similar B (unpack n))

theorem via {L : Catalogue} {α : Type} [Add α] [Zero α] {codes : List Nat}
    (cover : Covered codes α) (eq : codes.map showEntry = L) : Exhaustive L α := by
  apply enough
  intro B c
  obtain ⟨n,hn,⟨s⟩⟩ := cover _ c
  refine ⟨table (unpack n),?_,s.place⟩
  rw [← eq]
  exact List.mem_map.mpr ⟨n,hn,rfl⟩

end RepeatFast.Chart
end

-- === END W30RepeatSimilar.lean ===

-- === BEGIN W30RepeatSym.lean ===
section
namespace RepeatFast.Chart

structure Raw (B : Grid) (H : M → C → Prop) (A : Type) [Add A] [Zero A]
    : Prop extends Facts B H where
  labels : ∃ x y z : I → A, Function.Injective x ∧ Function.Injective y ∧
    Function.Injective z ∧ ∀ i j, x (B i j).1 + y (B i j).2.1 + z (B i j).2.2 = 0
  axes : ∀ i, (∀ z, ∃ j, (B i j).1 = z) ∧
    (∀ z, ∃ j, (B i j).2.1 = z) ∧ (∀ z, ∃ j, (B i j).2.2 = z)
  single : ∀ d e, popular B d → popular B e → d = e
  start : ∃ i j k l, i ≠ k ∧ B i j = B k l

theorem perm {n : Nat} (f : Fin n → Fin n) (onto : ∀ i, ∃ j, f j = i) :
    Function.Injective f := by
  intro x y eq
  apply Classical.byContradiction
  intro ne
  let is := List.finRange n
  have h : is ⊆ (is.erase x).map f := by
    intro i _
    obtain ⟨j,hj⟩ := onto i
    by_cases z : j = x
    · subst j
      exact List.mem_map.mpr ⟨y,(List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange y),
        eq.symm.trans hj⟩
    exact List.mem_map.mpr ⟨j,(List.mem_erase_of_ne z).mpr (List.mem_finRange j),hj⟩
  have len := (List.nodup_finRange n).length_le_of_subset h
  unfold is at len
  rw [List.length_map,List.length_erase_of_mem (List.mem_finRange _),List.length_finRange] at len
  omega

def flip (x y z : U) := if z = x then y else if z = y then x else z

theorem flip_flip (x y z : U) : flip x y (flip x y z) = z := by
  by_cases e : z = x
  · subst z
    by_cases h : y = x
    · subst y; simp [flip]
    simp [flip,h]
  by_cases h : z = y
  · subst z; simp [flip,e]
  simp [flip,e,h]

theorem arrange (a b : U) (ne : a ≠ b) :
    ∃ p : U → U, p 0 = a ∧ p 1 = b ∧ ∀ y, ∃ x, p x = y := by
  let c := flip 0 a b
  have nc : c ≠ 0 := by
    intro h
    have e := flip_flip 0 a b
    change flip 0 a c = b at e
    rw [h] at e
    exact ne (by simpa [flip] using e)
  refine ⟨fun i => flip 0 a (flip 1 c i),?_,?_,?_⟩
  · simp [flip,Ne.symm nc]
  · have e : flip 1 c 1 = c := by simp [flip]
    dsimp only
    rw [e]
    exact flip_flip _ _ _
  intro i
  exact ⟨flip 1 c (flip 0 a i),by simp only [flip_flip]⟩

def score (B : Grid) (u v : U) :=
  ((List.finRange 6).filter fun j => (deckOf B v).contains (B u j)).length

theorem deck_uses {B : Grid} {i : U} {d : C} :
    d ∈ deckOf B i ↔ uses B i d := by
  simp [deckOf,uses]

theorem peak {B : Grid} (start : ∃ i j k l, i ≠ k ∧ B i j = B k l) :
    ∃ a b, a ≠ b ∧ 0 < score B a b ∧ ∀ i j, i ≠ j → score B i j ≤ score B a b := by
  obtain ⟨i,j,k,l,ne,eq⟩ := start
  have pos : 0 < score B i k := by
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j,List.contains_iff_mem.mpr
      (deck_uses.mpr ⟨l,eq.symm⟩)⟩)
  let r := (List.finRange 5).flatMap (fun u => (List.finRange 5).map (fun v => (u,v)))
  have bound (xs : List (U × U)) : ∃ a b, a ≠ b ∧ 0 < score B a b ∧
      ∀ c ∈ xs, c.1 ≠ c.2 → score B c.1 c.2 ≤ score B a b := by
    induction xs with
    | nil => exact ⟨i,k,ne,pos,by simp⟩
    | cons x xs ih =>
      obtain ⟨a,b,ab,p,h⟩ := ih
      by_cases good : x.1 ≠ x.2 ∧ score B a b < score B x.1 x.2
      · refine ⟨x.1,x.2,good.1,Nat.lt_trans p good.2,?_⟩
        intro y hy yn
        rcases List.mem_cons.mp hy with rfl|mem
        · exact Nat.le_refl _
        exact Nat.le_trans (h _ mem yn) (Nat.le_of_lt good.2)
      refine ⟨a,b,ab,p,?_⟩
      intro y hy yn
      rcases List.mem_cons.mp hy with rfl|mem
      · exact Nat.le_of_not_lt (fun z => good ⟨yn,z⟩)
      exact h _ mem yn
  obtain ⟨a,b,ab,p,h⟩ := bound r
  exact ⟨a,b,ab,p,fun u v uv => h (u,v) (List.mem_flatMap.mpr
    ⟨u,List.mem_finRange u,List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩⟩) uv⟩

structure Anchored (B : Grid) : Prop where
  diagonal : ∀ i, B 0 i = (i,i,i)
  pair : 0 < score B 0 1
  maximal : ∀ i j, i ≠ j → score B i j ≤ score B 0 1

end RepeatFast.Chart
end

-- === END W30RepeatSym.lean ===

-- === BEGIN W30RepeatAlign.lean ===
section
namespace RepeatFast.Chart

theorem rename {p : U → U} (ip : Function.Injective p) :
    Function.Injective (Sum.elim (fun i => (Sum.inl (p i) : M)) (fun t : I => Sum.inr t)) := by
  intro v w e
  cases v <;> cases w <;> simp at e ⊢
  · exact ip e
  · exact e

def along (f g h : I → I) (d : C) : C := (f d.1,g d.2.1,h d.2.2)

theorem cart {f g h : I → I} (i : Function.Injective f) (j : Function.Injective g)
    (k : Function.Injective h) : Function.Injective (along f g h) := by
  intro d e eq
  exact Prod.ext (i (congrArg Prod.fst eq)) (Prod.ext
    (j (congrArg (fun t : C => t.2.1) eq)) (k (congrArg (fun t : C => t.2.2) eq)))

theorem align {A : Type} [Add A] [Zero A] {B : Grid} {H : M → C → Prop}
    (s : Raw B H A) : ∃ D G, Raw D G A ∧ Anchored D := by
  obtain ⟨a,b,ne,pos,mx⟩ := peak s.start
  obtain ⟨p,pa,pb,sp⟩ := arrange _ _ ne
  have ip := perm p sp
  let f (j : I) := (B a j).1
  let g (j : I) := (B a j).2.1
  let h (j : I) := (B a j).2.2
  have fi : Function.Injective f := perm f (s.axes a).1
  have gi : Function.Injective g := perm g (s.axes a).2.1
  have hi : Function.Injective h := perm h (s.axes a).2.2
  let c := along f g h
  have ic : Function.Injective c := cart fi gi hi
  have pull (i : U) (j : I) : ∃ d, c d = B (p i) j := by
    obtain ⟨x,hx⟩ := (s.axes a).1 (B (p i) j).1
    obtain ⟨y,hy⟩ := (s.axes a).2.1 (B (p i) j).2.1
    obtain ⟨z,hz⟩ := (s.axes a).2.2 (B (p i) j).2.2
    exact ⟨(x,y,z),Prod.ext hx (Prod.ext hy hz)⟩
  let D : Grid := fun i j => Classical.choose (pull i j)
  have link (i j) : c (D i j) = B (p i) j := Classical.choose_spec (pull i j)
  have same (i j k l) : D i j = D k l ↔ B (p i) j = B (p k) l := by
    rw [← link,← link]
    exact ⟨congrArg c,fun h => ic h⟩
  have cost (i k) : score D i k = score B (p i) (p k) := by
    have e : (fun j => (deckOf D k).contains (D i j)) =
        (fun j => (deckOf B (p k)).contains (B (p i) j)) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,deck_uses,uses,same]
    unfold score
    rw [e]
  let m : M → M := Sum.elim (fun i => Sum.inl (p i)) Sum.inr
  have im : Function.Injective m := rename ip
  let G (v : M) (d : C) := H (m v) (c d)
  have facts : Facts D G := by
    constructor
    · intro i w ne
      obtain ⟨j,hj⟩ := s.cover (p i) (m w) (fun e => ne (im e))
      exact ⟨j,by unfold G; rw [link]; exact hj⟩
    · intro i j e
      unfold G at e
      rw [link] at e
      exact s.miss _ _ e
    · intro i j k l n e
      obtain ⟨u,hu⟩ := s.shared _ _ _ _ (fun eq => n (ip eq)) ((same _ _ _ _).mp e)
      obtain ⟨v,hv⟩ := sp u
      refine ⟨v,?_⟩
      change H (.inl (p v)) (c (D i j))
      rw [hv,link]
      exact hu
    · intro i j d x y
      exact ip (s.simple _ _ _ x y)
    · intro w d e y z sh
      apply ic
      apply s.clash _ _ _ y z
      rcases sh with u|u|u
      · exact Or.inl (congrArg f u)
      · exact Or.inr (Or.inl (congrArg g u))
      exact Or.inr (Or.inr (congrArg h u))
    intro w z d e n x y t u
    exact ic (s.pair _ _ _ _ (fun eq => n (im eq)) x y t u)
  have pop (d) (hd : popular D d) : popular B (c d) := by
    obtain ⟨i,hi⟩ := hd
    refine ⟨p i,?_⟩
    intro k ne
    obtain ⟨u,rfl⟩ := sp k
    obtain ⟨j,rfl⟩ := hi u (fun e => ne (congrArg p e))
    exact ⟨j,(link _ _).symm⟩
  have pos' : 0 < score D 0 1 := by rw [cost,pa,pb]; exact pos
  refine ⟨D,G,⟨facts,?_,?_,?_,?_⟩,⟨?_,pos',?_⟩⟩
  · obtain ⟨x,y,z,hx,hy,hz,law⟩ := s.labels
    refine ⟨x ∘ f,y ∘ g,z ∘ h,fun _ _ e => fi (hx e),fun _ _ e => gi (hy e),
      fun _ _ e => hi (hz e),?_⟩
    intro i j
    change x (c (D i j)).1 + y (c (D i j)).2.1 + z (c (D i j)).2.2 = 0
    rw [link]
    exact law _ _
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro v
      obtain ⟨j,hj⟩ := (s.axes (p i)).1 (f v)
      exact ⟨j,fi ((congrArg Prod.fst (link i j)).trans hj)⟩
    · intro v
      obtain ⟨j,hj⟩ := (s.axes (p i)).2.1 (g v)
      exact ⟨j,gi ((congrArg (fun z : C => z.2.1) (link i j)).trans hj)⟩
    intro v
    obtain ⟨j,hj⟩ := (s.axes (p i)).2.2 (h v)
    exact ⟨j,hi ((congrArg (fun z : C => z.2.2) (link i j)).trans hj)⟩
  · intro d e u v
    exact ic (s.single _ _ (pop _ u) (pop _ v))
  · obtain ⟨i,j,k,l,ne,eq⟩ := s.start
    obtain ⟨v,rfl⟩ := sp i
    obtain ⟨w,rfl⟩ := sp k
    exact ⟨v,j,w,l,fun e => ne (congrArg p e),(same _ _ _ _).mpr eq⟩
  · intro i
    apply ic
    rw [link,pa]
    rfl
  intro i j n
  rw [cost,cost,pa,pb]
  exact mx _ _ (fun e => n (ip e))

end RepeatFast.Chart
end

-- === END W30RepeatAlign.lean ===

-- === BEGIN W30RepeatLatin.lean ===
section
namespace RepeatFast.Chart

structure Latin (B : Grid) : Prop where
  ab : ∀ i j k l, (B i j).1 = (B k l).1 → (B i j).2.1 = (B k l).2.1 → B i j = B k l
  ac : ∀ i j k l, (B i j).1 = (B k l).1 → (B i j).2.2 = (B k l).2.2 → B i j = B k l
  bc : ∀ i j k l, (B i j).2.1 = (B k l).2.1 → (B i j).2.2 = (B k l).2.2 → B i j = B k l

variable {A : Type} [Add A] [Zero A] {B : Grid} {H : M → C → Prop}

theorem labelLatin (s : Raw B H A)
    (left : ∀ a b c : A, a + b = a + c → b = c)
    (right : ∀ a b c : A, b + a = c + a → b = c) : Latin B := by
  obtain ⟨x,y,z,ix,iy,iz,law⟩ := s.labels
  constructor
  · intro i j k l e f
    have h := (law i j).trans (law k l).symm
    rw [e,f] at h
    exact Prod.ext e (Prod.ext f (iz (left _ _ _ h)))
  · intro i j k l e f
    have h := (law i j).trans (law k l).symm
    rw [e,f] at h
    exact Prod.ext e (Prod.ext (iy (left _ _ _ (right _ _ _ h))) f)
  intro i j k l e f
  have h := (law i j).trans (law k l).symm
  rw [e,f] at h
  exact Prod.ext (ix (right _ _ _ (right _ _ _ h))) (Prod.ext e f)

theorem absent3 (f : I → Bool) (x y z : I)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : ¬f x) (hy : ¬f y) (hz : ¬f z) :
    ((List.finRange 6).filter f).length ≤ 3 := by
  let r := List.finRange 6
  have h : (r.filter f) ⊆ (((r.erase x).erase y).erase z) := by
    intro i hi
    obtain ⟨mem,p⟩ := List.mem_filter.mp hi
    exact (List.mem_erase_of_ne (show i ≠ z from fun e => hz (e ▸ p))).mpr
      ((List.mem_erase_of_ne (show i ≠ y from fun e => hy (e ▸ p))).mpr
       ((List.mem_erase_of_ne (show i ≠ x from fun e => hx (e ▸ p))).mpr mem))
  have ny : y ∈ r.erase x := (List.mem_erase_of_ne (Ne.symm xy)).mpr (List.mem_finRange y)
  have nz : z ∈ (r.erase x).erase y := (List.mem_erase_of_ne (Ne.symm yz)).mpr
      ((List.mem_erase_of_ne (Ne.symm xz)).mpr (List.mem_finRange z))
  have nodup : (r.filter f).Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange 6)
  have le := nodup.length_le_of_subset h
  rw [List.length_erase_of_mem nz,List.length_erase_of_mem ny,
    List.length_erase_of_mem (List.mem_finRange x),List.length_finRange] at le
  exact le

theorem ceiling (cand : Candidate B A) (anc : Anchored B) (lat : Latin B) :
    score B 0 1 ≤ 3 := by
  obtain ⟨d,⟨j,rfl⟩,n⟩ := cand.different 1 0 (by decide)
  let x := (B 1 j).1
  let y := (B 1 j).2.1
  let z := (B 1 j).2.2
  have xy : x ≠ y := by
    intro e
    exact n ⟨x, (lat.ab 1 j 0 x (by rw [anc.diagonal])
      (by rw [anc.diagonal];exact e.symm)).symm⟩
  have xz : x ≠ z := by
    intro e
    exact n ⟨x,(lat.ac 1 j 0 x (by rw [anc.diagonal])
      (by rw [anc.diagonal];exact e.symm)).symm⟩
  have yz : y ≠ z := by
    intro e
    exact n ⟨y,(lat.bc 1 j 0 y (by rw [anc.diagonal])
      (by rw [anc.diagonal];exact e.symm)).symm⟩
  have miss (p : C → I) (on : ∀ u, p (B 0 u) = u) (full : ∀ t, ∃ i, p (B 1 i) = t) :
      ¬ (deckOf B 1).contains (B 0 (p (B 1 j))) := by
    intro h
    obtain ⟨l,hl⟩ := deck_uses.mp (List.contains_iff_mem.mp h)
    have e : l = j := perm (fun i => p (B 1 i)) full
      ((congrArg p hl).trans (on _))
    subst l
    exact n ⟨_,hl.symm⟩
  exact absent3 _ x y z xy xz yz
    (miss Prod.fst (by intro u; rw [anc.diagonal]) (cand.axes 1).1)
    (miss (fun t => t.2.1) (by intro u; rw [anc.diagonal]) (cand.axes 1).2.1)
    (miss (fun t => t.2.2) (by intro u; rw [anc.diagonal]) (cand.axes 1).2.2)

def prefixes (B : Grid) (A : Type) [Add A] [Zero A] :=
  ∀ D : Grid, (∀ i j, ∃ k l, D i j = B k l) → viable D A

structure Starting (B : Grid) (A : Type) [Add A] [Zero A] : Prop
    extends Candidate B A, Anchored B, Latin B where
  bound : score B 0 1 ≤ 3
  prefixOK : prefixes B A

def Lookup (L : Catalogue) (A : Type) [Add A] [Zero A] :=
  ∀ B, Starting B A → ∃ n, showEntry n ∈ L ∧ Nonempty (Similar B (unpack n))

theorem excludes {L : Catalogue} (h : Lookup L A) (cert : ∀ t ∈ L, Rejected t)
    (s : Starting B A) (f : Facts B H) : False := by
  obtain ⟨n,hn,⟨e⟩⟩ := h B s
  obtain ⟨p⟩ := e.place
  obtain ⟨decoded⟩ := (table (unpack n)).decode p s.different
  exact exclude (cert _ hn) decoded f

end RepeatFast.Chart
end

-- === END W30RepeatLatin.lean ===

-- === BEGIN W30RepeatSeed.lean ===
section
namespace RepeatFast.Chart.Seed

def legal (x y z : I) : Bool :=
  (x == y && y == z) || (x != y && y != z && x != z)

def tails : List I → List I → List I → List (List C)
  | [], _, _ => [[]]
  | x::xs, ys, zs => ys.flatMap fun y => zs.flatMap fun z =>
    if legal x y z then (tails xs (ys.erase y) (zs.erase z)).map ((x,y,z) :: ·) else []

def seeds : List (List C) :=
  (tails [2,3,4,5] [1,3,4,5] [1,2,4,5]).map fun t => (0,0,0)::(1,2,3)::t

theorem count : seeds.length = 55 := by decide +kernel

theorem complete (y z : I → I) (iy : Function.Injective y) (iz : Function.Injective z)
    (h : ∀ x, legal x (y x) (z x)) (xs ys zs : List I) (nd : xs.Nodup)
    (ys' : ∀ x ∈ xs, y x ∈ ys) (zs' : ∀ x ∈ xs, z x ∈ zs) :
    xs.map (fun x => (x,y x,z x)) ∈ tails xs ys zs := by
  induction xs generalizing ys zs with
  | nil => simp [tails]
  | cons x xs ih =>
    obtain ⟨n,ok⟩ := List.nodup_cons.mp nd
    rw [tails,List.map_cons]
    refine List.mem_flatMap.mpr ⟨y x,ys' _ (by simp),List.mem_flatMap.mpr
      ⟨z x,zs' _ (by simp),?_⟩⟩
    rw [if_pos (h x)]
    refine List.mem_map.mpr ⟨_,ih _ _ ok ?_ ?_,rfl⟩
    · intro u hu
      exact (List.mem_erase_of_ne (show y u ≠ y x from fun e => n (iy e ▸ hu))).mpr
        (ys' _ (List.mem_cons_of_mem _ hu))
    intro u hu
    exact (List.mem_erase_of_ne (show z u ≠ z x from fun e => n (iz e ▸ hu))).mpr
      (zs' _ (List.mem_cons_of_mem _ hu))

theorem generated (y z : I → I) (iy : Function.Injective y) (iz : Function.Injective z)
    (h : ∀ x, legal x (y x) (z x)) (a : y 0 = 0) (b : z 0 = 0) (c : y 1 = 2) (d : z 1 = 3) :
    (List.finRange 6).map (fun x => (x,y x,z x)) ∈ seeds := by
  have r : List.finRange 6 = [0,1,2,3,4,5] := by decide
  have outside (x : I) (hx : x ∈ [2,3,4,5]) : x ≠ 0 ∧ x ≠ 1 := by
    have e : ∀ v : I, v ∈ [2,3,4,5] → v ≠ 0 ∧ v ≠ 1 := by decide
    exact e _ hx
  rw [r,List.map_cons,List.map_cons,a,b,c,d]
  refine List.mem_map.mpr ⟨_,complete y z iy iz h _ _ _ (by decide) ?_ ?_,rfl⟩
  · intro x hx
    have e : ∀ v : I, v ≠ 0 → v ≠ 2 → v ∈ [1,3,4,5] := by decide
    exact e _ (fun q => (outside _ hx).1 (iy (q.trans a.symm)))
      (fun q => (outside _ hx).2 (iy (q.trans c.symm)))
  intro x hx
  have e : ∀ v : I, v ≠ 0 → v ≠ 3 → v ∈ [1,2,4,5] := by decide
  exact e _ (fun q => (outside _ hx).1 (iz (q.trans b.symm)))
    (fun q => (outside _ hx).2 (iz (q.trans d.symm)))

def exchange (x y z : I) := if z = x then y else if z = y then x else z

theorem reverse (x y z : I) : exchange x y (exchange x y z) = z := by
  by_cases e : z = x
  · subst z
    by_cases h : y = x
    · subst y; simp [exchange]
    simp [exchange,h]
  by_cases h : z = y
  · subst z; simp [exchange,e]
  simp [exchange,e,h]

theorem fixed (a b c d : I) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ f : I → I, (∀ j, ∃ i, f i = j) ∧ f a = 0 ∧ f b = 1 ∧ f c = 2 ∧ f d = 3 := by
  let x := exchange a 0
  have xlive (j) : ∃ i, x i = j := ⟨x j,reverse _ _ _⟩
  have xa : x a = 0 := by simp [x,exchange]
  let y := fun i => exchange (x b) 1 (x i)
  have ylive (j) : ∃ i, y i = j := by
    obtain ⟨i,e⟩ := xlive (exchange (x b) 1 j)
    exact ⟨i,by unfold y;rw [e,reverse]⟩
  have ya : y a = 0 := by
    have ne : x a ≠ x b := fun e => ab (perm x xlive e)
    unfold y exchange
    rw [if_neg ne,xa]
    rfl
  have yb : y b = 1 := by simp [y,exchange]
  let z := fun i => exchange (y c) 2 (y i)
  have zlive (j) : ∃ i, z i = j := by
    obtain ⟨i,e⟩ := ylive (exchange (y c) 2 j)
    exact ⟨i,by unfold z;rw [e,reverse]⟩
  have za : z a = 0 := by
    unfold z exchange
    rw [if_neg (fun e => ac (perm y ylive e)),ya]
    rfl
  have zb : z b = 1 := by
    unfold z exchange
    rw [if_neg (fun e => bc (perm y ylive e)),yb]
    rfl
  have zc : z c = 2 := by simp [z,exchange]
  let f := fun i => exchange (z d) 3 (z i)
  refine ⟨f,?_,?_,?_,?_,by simp [f,exchange]⟩
  · intro j
    obtain ⟨i,e⟩ := zlive (exchange (z d) 3 j)
    exact ⟨i,by unfold f;rw [e,reverse]⟩
  · unfold f exchange
    rw [if_neg (fun e => ad (perm z zlive e)),za]
    rfl
  · unfold f exchange
    rw [if_neg (fun e => bd (perm z zlive e)),zb]
    rfl
  unfold f exchange
  rw [if_neg (fun e => cd (perm z zlive e)),zc]
  rfl

end RepeatFast.Chart.Seed
end

-- === END W30RepeatSeed.lean ===

-- === BEGIN W30RepeatExtract.lean ===
section
namespace RepeatFast.Chart.Seed
variable {A : Type} [Add A] [Zero A] {B : Grid}
theorem common (s : Starting B A) : ∃ j, B 1 j = ((B 1 j).1,(B 1 j).1,(B 1 j).1) := by
  have h := s.pair
  unfold score at h
  have ne : ((List.finRange 6).filter fun j => (deckOf B 1).contains (B 0 j)) ≠ [] :=
    fun e => by rw [e] at h; exact Nat.lt_irrefl 0 h
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨j,hj⟩ := deck_uses.mp (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
  refine ⟨j,?_⟩
  rw [hj,s.diagonal]

theorem off (s : Starting B A) (j : I) : legal (B 1 j).1 (B 1 j).2.1 (B 1 j).2.2 := by
  by_cases e : (B 1 j).1 = (B 1 j).2.1
  · have w := s.ab 1 j 0 (B 1 j).1 (by rw [s.diagonal])
      (by rw [s.diagonal];exact e.symm)
    rw [s.diagonal] at w
    rw [w]
    simp [legal]
  by_cases h : (B 1 j).1 = (B 1 j).2.2
  · have w := s.ac 1 j 0 (B 1 j).1 (by rw [s.diagonal])
      (by rw [s.diagonal];exact h.symm)
    rw [s.diagonal] at w
    exact (e (congrArg (fun t : C => t.2.1) w).symm).elim
  by_cases f : (B 1 j).2.1 = (B 1 j).2.2
  · have w := s.bc 1 j 0 (B 1 j).2.1 (by rw [s.diagonal])
      (by rw [s.diagonal];exact f.symm)
    rw [s.diagonal] at w
    exact (e (congrArg Prod.fst w)).elim
  simp [legal,e,h,f]

def Pattern (B : Grid) (xs : List C) :=
  ∃ f : I → I, (∀ i, ∃ j, f j = i) ∧ ∀ d, d ∈ xs ↔ ∃ j, along f f f (B 1 j) = d

theorem extract (s : Starting B A) : ∃ t ∈ seeds, Pattern B t := by
  obtain ⟨d,diag⟩ := common s
  obtain ⟨_,⟨k,rfl⟩,n⟩ := s.different 1 0 (by decide)
  have dk : d ≠ k := by
    intro e
    subst k
    exact n ⟨_,(s.diagonal _).trans diag.symm⟩
  let x := fun j => (B 1 j).1
  let y := fun j => (B 1 j).2.1
  let z := fun j => (B 1 j).2.2
  have ix : Function.Injective x := perm x (s.axes 1).1
  have iy : Function.Injective y := perm y (s.axes 1).2.1
  have iz : Function.Injective z := perm z (s.axes 1).2.2
  have yd : y d = x d := congrArg (fun u : C => u.2.1) diag
  have zd : z d = x d := congrArg (fun u : C => u.2.2) diag
  have neq : x k ≠ y k ∧ y k ≠ z k ∧ x k ≠ z k := by
    have h : legal (x k) (y k) (z k) := off s k
    simp [legal] at h
    rcases h with ⟨e,t⟩|⟨⟨u,v⟩,w⟩
    · exact (n ⟨x k,(s.diagonal _).trans
        (Prod.ext rfl (Prod.ext e (e.trans t)))⟩).elim
    exact ⟨u,v,w⟩
  obtain ⟨f,full,fd,fx,fy,fz⟩ := fixed (x d) (x k) (y k) (z k)
    (fun e => dk (ix e)) (fun e => dk (iy (yd.trans e))) (fun e => dk (iz (zd.trans e)))
    neq.1 neq.2.2 neq.2.1
  have fi := perm f full
  have on (i : I) : ∃ j, f (x j) = i := by
    obtain ⟨v,hv⟩ := full i
    obtain ⟨j,hj⟩ := (s.axes 1).1 v
    exact ⟨j,(congrArg f hj).trans hv⟩
  let pick := fun i => Classical.choose (on i)
  have p (i) : f (x (pick i)) = i := Classical.choose_spec (on i)
  have recover (j) : pick (f (x j)) = j := ix (fi (p _))
  have inj : Function.Injective pick := fun i j e =>
    (p i).symm.trans ((congrArg (fun t => f (x t)) e).trans (p j))
  let g := fun i => f (y (pick i))
  let h := fun i => f (z (pick i))
  have ok (i) : legal i (g i) (h i) := by
    have src : legal (x (pick i)) (y (pick i)) (z (pick i)) := off s (pick i)
    have eq (a b) : f a = f b ↔ a = b := ⟨fun z => fi z,congrArg f⟩
    have lifted : legal (f (x (pick i))) (f (y (pick i))) (f (z (pick i))) := by
      simpa [legal,eq] using src
    rw [p] at lifted
    exact lifted
  have at0 : pick 0 = d := ix (fi ((p _).trans fd.symm))
  have at1 : pick 1 = k := ix (fi ((p _).trans fx.symm))
  have gen := generated g h (fun _ _ e => inj (iy (fi e))) (fun _ _ e => inj (iz (fi e))) ok
    (by unfold g;rw [at0,yd,fd]) (by unfold h;rw [at0,zd,fd])
    (by unfold g;rw [at1,fy]) (by unfold h;rw [at1,fz])
  refine ⟨_,gen,f,full,?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨pick i,Prod.ext (p i) rfl⟩
  rintro ⟨j,rfl⟩
  refine List.mem_map.mpr ⟨f (x j),List.mem_finRange _,?_⟩
  dsimp only [g,h]
  rw [recover]
  rfl

end RepeatFast.Chart.Seed
end

-- === END W30RepeatExtract.lean ===

-- === BEGIN W30RepeatOrbits.lean ===
section
namespace RepeatFast.Chart.Seed

inductive Move where
  | abc | acb | bac | bca | cab | cba

def axis : Move → C → C
  | .abc, x => x
  | .acb, (i,j,k) => (i,k,j)
  | .bac, (i,j,k) => (j,i,k)
  | .bca, (i,j,k) => (j,k,i)
  | .cab, (i,j,k) => (k,i,j)
  | .cba, (i,j,k) => (k,j,i)

theorem direct (m : Move) : Function.Injective (axis m) := by
  rintro ⟨a,b,c⟩ ⟨i,j,k⟩ h
  cases m <;> simp [axis] at h ⊢ <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> simp

theorem related (m : Move) (d e : C) (h : shareAxis d e) :
    shareAxis (axis m d) (axis m e) := by
  cases m <;> simp [shareAxis,axis] at h ⊢ <;> grind

structure Witness where
  base : List C
  shift : Move
  names : List I

def name (w : Witness) (x : I) : I := w.names[x.val]?.getD 0

def send (w : Witness) (x : C) :=
  along (name w) (name w) (name w) (axis w.shift x)

def valid (bases : List (List C)) (xs : List C) (w : Witness) : Bool :=
  bases.contains w.base &&
  ((List.finRange 6).all fun i => ((List.finRange 6).map (name w)).contains i) &&
  (ordered (w.base.map (send w)) == xs)

theorem faithful {bases xs w} (h : valid bases xs w) :
    w.base ∈ bases ∧ Function.Injective (name w) ∧
    ∀ d, d ∈ w.base ↔ send w d ∈ xs := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨base,onto⟩,eq⟩ := h
  have inj : Function.Injective (name w) := by
    apply perm
    intro i
    obtain ⟨j,_,ej⟩ := List.mem_map.mp (List.contains_iff_mem.mp
      (List.all_eq_true.mp onto i (List.mem_finRange i)))
    exact ⟨j,ej⟩
  refine ⟨List.contains_iff_mem.mp base,inj,?_⟩
  intro d
  rw [← eq_of_beq eq, mem_ordered]
  constructor
  · exact fun hd => List.mem_map.mpr ⟨d,hd,rfl⟩
  intro mem
  obtain ⟨u,hu,e⟩ := List.mem_map.mp mem
  have same : u = d := direct w.shift (cart inj inj inj e)
  exact same ▸ hu

def Represents (B : Grid) (ys : List C) :=
  ∃ g : I → I, ∃ m : Move, Function.Injective g ∧
    ∀ d, d ∈ ys ↔ uses B 1 (along g g g (axis m d))

theorem mapped {B xs bases w} (occ : Pattern B xs) (h : valid bases xs w) :
    ∃ ys ∈ bases, Represents B ys := by
  obtain ⟨f,on,eq⟩ := occ
  obtain ⟨base,inj,showing⟩ := faithful h
  let g := fun i => Classical.choose (on (name w i))
  have repr (i) : f (g i) = name w i := Classical.choose_spec (on _)
  have fi := perm f on
  refine ⟨_,base,g,w.shift,?_,?_⟩
  · intro i j e
    exact inj ((repr i).symm.trans ((congrArg f e).trans (repr j)))
  intro d
  have link : along f f f (along g g g (axis w.shift d)) = send w d :=
    Prod.ext (repr _) (Prod.ext (repr _) (repr _))
  rw [showing,eq,← link]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,cart fi fi fi hi⟩
  rintro ⟨i,hi⟩
  exact ⟨i,congrArg (along f f f) hi⟩

def checks (bases : List (List C)) : List (List C) → List Witness → Bool
  | [], [] => true
  | x::xs, w::ws => valid bases x w && checks bases xs ws
  | _, _ => false

theorem thorough {bases xs ws} (h : checks bases xs ws) :
    ∀ t ∈ xs, ∃ w, valid bases t w := by
  induction xs generalizing ws with
  | nil => simp
  | cons a as ih =>
    cases ws with
    | nil => contradiction
    | cons b bs =>
      simp only [checks,Bool.and_eq_true] at h
      obtain ⟨good,rest⟩ := h
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact ⟨_,good⟩
      exact ih rest _ mem

end RepeatFast.Chart.Seed
end

-- === END W30RepeatOrbits.lean ===

-- === BEGIN W30RepeatTwo.lean ===
section
namespace RepeatFast.Chart.Seed
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def bases : List (List C) := [
[(0,0,0),(1,1,1),(2,2,2),(3,4,5),(4,5,3),(5,3,4)],
[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,2),(5,4,3)],
[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],
[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],
[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],
[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def witness : List Witness := [
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,2),(5,4,3)],.abc,[5,0,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bac,[5,0,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,3,2,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,4,2,1,5,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,3,1,2,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,4,1,2,5,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,3,1,2,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,5,1,2,4,3]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,2),(5,4,3)],.abc,[4,0,5,3,2,1]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bac,[4,0,5,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,5,2,1,4,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,3,2,1,4,5]⟩,
  ⟨[(0,0,0),(1,1,1),(2,2,2),(3,4,5),(4,5,3),(5,3,4)],.cba,[5,4,0,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bac,[0,3,2,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bac,[0,3,2,1,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,4,5,1,2,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,5,4,2,1,3]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bca,[5,0,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.cba,[0,5,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,5,1,3,4,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.abc,[0,5,4,1,2,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,4,5,2,1,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,5,4,1,2,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,4,1,3,5,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.acb,[0,5,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.bca,[4,0,5,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.abc,[0,5,4,1,2,3]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.cba,[5,0,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.bac,[0,5,4,2,1,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,4,5,3,1,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,5,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,5,3,2,4,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bca,[0,5,4,3,1,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cba,[0,3,2,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,5,2,3,4,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.bac,[0,5,4,2,1,3]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,5,3,1,4,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,2,3,1,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.acb,[0,5,4,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,4,5,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,4,5,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.bca,[0,5,4,3,1,2]⟩,
  ⟨[(0,0,0),(1,1,1),(2,3,4),(3,2,5),(4,5,3),(5,4,2)],.cba,[4,0,5,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,4,5,1,3,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bca,[0,5,4,3,1,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cba,[0,5,4,3,2,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.abc,[0,4,3,2,5,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cba,[0,3,2,1,4,5]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,1),(3,4,5),(4,5,2),(5,1,4)],.cab,[0,5,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.acb,[0,4,2,3,5,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,2,3,1,5,4]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.bac,[0,4,3,1,5,2]⟩,
  ⟨[(0,0,0),(1,2,3),(2,3,4),(3,4,5),(4,5,1),(5,1,2)],.cab,[0,5,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cab,[0,5,4,2,3,1]⟩,
  ⟨[(0,0,0),(1,2,3),(2,1,4),(3,4,5),(4,5,1),(5,3,2)],.cba,[0,5,4,3,2,1]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem confirmed : checks bases seeds witness = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem two {A : Type} [Add A] [Zero A] {B : Grid} (s : Starting B A) :
    ∃ p ∈ bases, Represents B p := by
  obtain ⟨t,h,pat⟩ := extract s
  obtain ⟨w,ok⟩ := thorough confirmed t h
  exact mapped pat ok

end RepeatFast.Chart.Seed
end

-- === END W30RepeatTwo.lean ===

-- === BEGIN W30RepeatBasis.lean ===
section
namespace RepeatFast.Chart.Seed

def frame (g : I → I) (m : Move) (x : C) := along g g g (axis m x)

def undo : Move → Move
  | .bca => .cab
  | .cab => .bca
  | m => m

theorem back (m : Move) (d : C) : axis m (axis (undo m) d) = d := by
  cases m <;> rfl

theorem samePoint (g : I → I) (m : Move) (j : I) :
    frame g m (j,j,j) = (g j,g j,g j) := by
  cases m <;> rfl

theorem trans (g : I → I) (m : Move) (x y : C) (h : shareAxis x y) :
    shareAxis (frame g m x) (frame g m y) := by
  rcases related m _ _ h with h|h|h
  · exact Or.inl (congrArg g h)
  · exact Or.inr (Or.inl (congrArg g h))
  exact Or.inr (Or.inr (congrArg g h))

theorem onto {g : I → I} (inj : Function.Injective g) (i : I) : ∃ j, g j = i := by
  apply Classical.byContradiction
  intro bad
  have bound : ((List.finRange 6).map g) ⊆ (List.finRange 6).erase i := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact (List.mem_erase_of_ne (show g j ≠ i from fun e => bad ⟨j,e⟩)).mpr (List.mem_finRange _)
  have nd : ((List.finRange 6).map g).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange 6).imp
    exact fun ne eq => ne (inj eq)
  have len := nd.length_le_of_subset bound
  rw [List.length_map,List.length_erase_of_mem (List.mem_finRange i),List.length_finRange] at len
  exact Nat.not_succ_le_self 5 len

theorem frame_onto {g : I → I} (inj : Function.Injective g) (m : Move) (d : C) :
    ∃ x, frame g m x = d := by
  obtain ⟨i,hi⟩ := onto inj d.1
  obtain ⟨j,hj⟩ := onto inj d.2.1
  obtain ⟨k,hk⟩ := onto inj d.2.2
  refine ⟨axis (undo m) (i,j,k),?_⟩
  rw [frame,back]
  exact Prod.ext hi (Prod.ext hj hk)

theorem frame_inj {g : I → I} (inj : Function.Injective g) (m : Move) :
    Function.Injective (frame g m) :=
  fun _ _ e => direct m (cart inj inj inj e)

def Clash (d e : C) := (d.1 = e.1 ∧ d.2.1 = e.2.1) ∨
    (d.1 = e.1 ∧ d.2.2 = e.2.2) ∨ (d.2.1 = e.2.1 ∧ d.2.2 = e.2.2)

theorem lift_clash (g : I → I) (m : Move) (d e : C) (h : Clash d e) :
    Clash (frame g m d) (frame g m e) := by
  cases m <;> simp [Clash,frame,axis,along] at h ⊢ <;> grind

variable {A : Type} [Add A] [Zero A] {B : Grid} {g : I → I} {m : Move}

theorem no_clash (s : Starting B A) (inj : Function.Injective g)
    {i j : U} {d e : C} (di : uses B i (frame g m d))
    (ej : uses B j (frame g m e)) (h : Clash d e) : d = e := by
  obtain ⟨k,hk⟩ := di
  obtain ⟨l,hl⟩ := ej
  have p := lift_clash g m d e h
  rw [← hk,← hl] at p
  apply frame_inj inj m
  rw [← hk,← hl]
  rcases p with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact s.ab _ _ _ _ x y
  · exact s.ac _ _ _ _ x y
  exact s.bc _ _ _ _ x y

def Mapped (B : Grid) (i : U) (g : I → I) (m : Move) (ds : List C) :=
  ∀ d, d ∈ ds ↔ uses B i (frame g m d)

def diag : List C := (List.finRange 6).map fun x => (x,x,x)

theorem first (s : Starting B A) (ig : Function.Injective g) (v : Move) :
    Mapped B 0 g v diag := by
  intro d
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨g i,(s.diagonal _).trans (samePoint g v _).symm⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,rfl⟩ := onto ig i
  have e := frame_inj ig v ((samePoint g v j).trans ((s.diagonal _).symm.trans hi))
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,e⟩

theorem mapped_row (s : Starting B A) (ig : Function.Injective g) (v : Move) (i : U) :
    ∃ y z : I → I, Function.Injective y ∧ Function.Injective z ∧
      (∀ x, legal x (y x) (z x)) ∧
      Mapped B i g v ((List.finRange 6).map (fun x => (x,y x,z x))) := by
  let D : I → C := fun j => Classical.choose (frame_onto ig v (B i j))
  have link (j) : frame g v (D j) = B i j := Classical.choose_spec (frame_onto ig v (B i j))
  have sep (j k) (h : shareAxis (D j) (D k)) : j = k := by
    have e := trans g v _ _ h
    rw [link,link] at e
    rcases e with e|e|e
    · exact perm (fun l => (B i l).1) (s.axes i).1 e
    · exact perm (fun l => (B i l).2.1) (s.axes i).2.1 e
    exact perm (fun l => (B i l).2.2) (s.axes i).2.2 e
  have fi : Function.Injective (fun j => (D j).1) := fun _ _ e => sep _ _ (Or.inl e)
  let j := fun x => Classical.choose (onto fi x)
  have xx (x) : (D (j x)).1 = x := Classical.choose_spec (onto fi x)
  have ji : Function.Injective j := fun a b e =>
    (xx a).symm.trans ((congrArg (fun z => (D z).1) e).trans (xx b))
  let y := fun x => (D (j x)).2.1
  let z := fun x => (D (j x)).2.2
  have key (x) : D (j x) = (x,y x,z x) := Prod.ext (xx x) rfl
  have h (x) : B i (j x) = frame g v (x,y x,z x) := by rw [← link, key]
  refine ⟨y,z,fun _ _ e => ji (sep _ _ (Or.inr (Or.inl e))),
    fun _ _ e => ji (sep _ _ (Or.inr (Or.inr e))),?_,?_⟩
  · intro x
    have hit : uses B i (frame g v (x,y x,z x)) := ⟨j x,h x⟩
    have triangle (u) : uses B 0 (frame g v (u,u,u)) :=
      (first s ig v _).mp (List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩)
    have ab := no_clash s ig hit (triangle x)
    have bc := no_clash s ig hit (triangle (y x))
    simp [Clash,legal] at ab bc ⊢
    grind
  intro d
  constructor
  · intro hd
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨j _,h _⟩
  rintro ⟨l,hl⟩
  obtain ⟨x,rfl⟩ := onto ji l
  exact List.mem_map.mpr ⟨x,List.mem_finRange x,frame_inj ig v ((h x).symm.trans hl)⟩

end RepeatFast.Chart.Seed
end

-- === END W30RepeatBasis.lean ===

-- === BEGIN W30RepeatTransfer_NoSceneSlice.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Label
abbrev H := ℝ × ZMod 2
end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Label

namespace OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Picture
open Finset
open scoped Classical
abbrev U := Fin 5
abbrev I := Fin 6
abbrev C := I × I × I
abbrev M := U ⊕ I
abbrev Grid := U → I → C

def agree (c d : C) : Prop := c.1 = d.1 ∨ c.2.1 = d.2.1 ∨ c.2.2 = d.2.2

def occurs (B : Grid) (i : U) (c : C) : Prop := ∃ j, B i j = c

def heavy (B : Grid) (c : C) : Prop := ∃ i, ∀ k, k ≠ i → occurs B k c

/-- Only the additive equation in this assertion still quantifies over the reals. -/
structure Scene (B : Grid) (H : M → C → Prop) : Prop where
  perms : ∀ i, (∀ z, ∃ j, (B i j).1 = z) ∧
    (∀ z, ∃ j, (B i j).2.1 = z) ∧ (∀ z, ∃ j, (B i j).2.2 = z)
  labels : ∃ a b c : I → Label.H, Function.Injective a ∧ Function.Injective b ∧
    Function.Injective c ∧ ∀ i j, a (B i j).1 + b (B i j).2.1 + c (B i j).2.2 = 0
  cover : ∀ i w, w ≠ .inl i → ∃ j, H w (B i j)
  miss : ∀ i j, ¬ H (.inl i) (B i j)
  shared : ∀ i j k l, i ≠ k → B i j = B k l → ∃ a, H (.inl a) (B i j)
  simple : ∀ i j d, H (.inl i) d → H (.inl j) d → i = j
  clash : ∀ w d e, H w d → H w e → agree d e → d = e
  pair : ∀ w z d e, w ≠ z → H w d → H w e → H z d → H z e → d = e
  unique : ∀ d e, heavy B d → heavy B e → d = e
  start : ∃ i j k l, i ≠ k ∧ B i j = B k l

def NoScene : Prop := ∀ B H, Scene B H → False

theorem distinct {B : Grid} {H} (s : Scene B H) (i k : U) (ne : i ≠ k) :
    ∃ c, occurs B i c ∧ ¬occurs B k c := by
  obtain ⟨j,hj⟩ := s.cover i (.inl k) (fun e => ne (Sum.inl.inj e).symm)
  refine ⟨B i j,⟨j,rfl⟩,?_⟩
  rintro ⟨l,el⟩
  exact s.miss k l (el.symm ▸ hj)

end OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated.Picture

namespace RepeatFast.Chart

open Finset
open OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open scoped Classical
noncomputable section

def value (v : Key → ℝ) (r : Expr) : ℝ := ∑ k, (r k : ℝ) * v k

theorem unit_value (v : Key → ℝ) (x : Key) : value v (unit x) = v x := by
  simp [value, unit, ite_mul]

theorem diff_value (v : Key → ℝ) (x y : Key) :
    value v (diff x y) = v x - v y := by
  have val : value v (diff x y) = value v (unit x) - value v (unit y) := by
    unfold value diff
    simp only [Int.cast_sub,sub_mul,sum_sub_distrib]
  rw [val,unit_value,unit_value]

theorem item_value (v : Key → ℝ) (z : C) :
    value v (relation z) = v (a z.1) + v (b z.2.1) + v (c z.2.2) := by
  have val : value v (relation z) =
      value v (unit (a z.1)) + value v (unit (b z.2.1)) + value v (unit (c z.2.2)) := by
    unfold value relation
    simp only [Int.cast_add,add_mul,sum_add_distrib]
  rw [val,unit_value,unit_value,unit_value]

theorem eval_rule {B : Grid} (v : Key → ℝ) (hv : phaseOK B v) :
    Evaluator B (fun r => value v r = 0) where
  null := by simp [value]
  item := fun i j => (item_value _ _).trans (hv i j)
  clear := by
    intro i p r pi pv
    have step : value v (kill i p r) =
        (p i : ℝ) * value v r - (r i : ℝ) * value v p := by
      unfold value kill
      simp only [Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
    have nz : (p i : ℝ) ≠ 0 := by exact_mod_cast pi
    rw [step,pv,mul_zero,sub_zero,mul_eq_zero]
    exact or_iff_right nz

variable {B : Grid} {H : M → C → Prop}

theorem combinatorics (s : Picture.Scene B H) : Facts B H :=
  ⟨s.cover,s.miss,s.shared,s.simple,s.clash,s.pair⟩

theorem to_candidate (s : Picture.Scene B H) : Candidate B (ZMod 2) := by
  refine ⟨?_,s.perms,Picture.distinct s,(combinatorics s).absent,s.unique,s.start⟩
  obtain ⟨x,y,z,ix,iy,iz,tot⟩ := s.labels
  let f : Key → Label.H := Sum.elim x (Sum.elim y z)
  let v := fun k => (f k).1
  let g := fun k => (f k).2
  have vf : phaseOK B v := fun i j => congrArg Prod.fst (tot i j)
  have gf : phaseOK B g := fun i j => congrArg Prod.snd (tot i j)
  have inj (e : I → Key) (ag : Function.Injective (fun i => f (e i))) :
      axisSep (fun r => value v r = 0) g e := by
    intro i j eq h
    rw [diff_value,sub_eq_zero] at h
    exact ag (Prod.ext h eq)
  exact reduce_phase (eval_rule v vf) g gf (inj a ix) (inj b iy) (inj c iz)

end
end RepeatFast.Chart

namespace RepeatFast.Chart

open OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
variable {B : Grid} {H : M → C → Prop}

theorem scene_raw (s : Picture.Scene B H) : Raw B H Label.H :=
  ⟨combinatorics s,s.labels,s.perms,s.unique,s.start⟩

theorem raw_scene (s : Raw B H Label.H) : Picture.Scene B H :=
  ⟨s.axes,s.labels,s.cover,s.miss,s.shared,s.simple,s.clash,s.pair,s.single,s.start⟩

theorem all_prefixes (s : Picture.Scene B H) : prefixes B (ZMod 2) := by
  intro D sub
  obtain ⟨x,y,z,ix,iy,iz,tot⟩ := s.labels
  let f : Key → Label.H := Sum.elim x (Sum.elim y z)
  let v := fun k => (f k).1
  let g := fun k => (f k).2
  have live : phaseOK D f := by
    intro i j
    obtain ⟨k,l,e⟩ := sub i j
    rw [e]
    exact tot k l
  have vf : phaseOK D v := fun i j => congrArg Prod.fst (live i j)
  have gf : phaseOK D g := fun i j => congrArg Prod.snd (live i j)
  have inj (e : I → Key) (ag : Function.Injective (fun i => f (e i))) :
      axisSep (fun r => value v r = 0) g e := by
    intro i j eq h
    rw [diff_value,sub_eq_zero] at h
    exact ag (Prod.ext h eq)
  exact reduce_phase (eval_rule v vf) g gf (inj a ix) (inj b iy) (inj c iz)

theorem anchored_seed (s : Picture.Scene B H) :
    ∃ D G, Starting D (ZMod 2) ∧ Facts D G := by
  obtain ⟨D,G,raw,anc⟩ := align (scene_raw s)
  have sc := raw_scene raw
  have cand := to_candidate sc
  have lat := labelLatin raw (fun _ _ _ e => add_left_cancel e) (fun _ _ _ e => add_right_cancel e)
  exact ⟨D,G,⟨cand,anc,lat,ceiling cand anc lat,all_prefixes sc⟩,raw.toFacts⟩

end RepeatFast.Chart
end
-- === END W30RepeatTransfer_NoSceneSlice.lean ===


namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.SceneToCanonicalProof

open OMA.S_g_gasca_maeztu_7.ClusterCharge.Repeated
open RepeatFast.Chart
open scoped Classical

private theorem agree_of_frame {g : I → I} (ig : Function.Injective g) (m : Seed.Move)
    {d e : C} (h : Picture.agree d e) : Picture.agree (Seed.frame g m d) (Seed.frame g m e) :=
  Seed.trans g m d e h

private theorem labels_pullback {a b c : I → Label.H}
    (ia : Function.Injective a) (ib : Function.Injective b) (ic : Function.Injective c)
    {g : I → I} (ig : Function.Injective g) (m : Seed.Move)
    (law : ∀ d : C, a d.1 + b d.2.1 + c d.2.2 = 0 → True) :
    ∃ a' b' c' : I → Label.H,
      Function.Injective a' ∧ Function.Injective b' ∧ Function.Injective c' ∧
      ∀ d : C, a' d.1 + b' d.2.1 + c' d.2.2 =
        a (Seed.frame g m d).1 + b (Seed.frame g m d).2.1 + c (Seed.frame g m d).2.2 := by
  let _ := law
  cases m with
  | abc =>
    exact ⟨a ∘ g, b ∘ g, c ∘ g, ia.comp ig, ib.comp ig, ic.comp ig, fun _ => rfl⟩
  | acb =>
    refine ⟨a ∘ g, c ∘ g, b ∘ g, ia.comp ig, ic.comp ig, ib.comp ig, fun d => ?_⟩
    change a (g d.1) + c (g d.2.1) + b (g d.2.2) = a (g d.1) + b (g d.2.2) + c (g d.2.1)
    rw [add_assoc, add_comm (c (g d.2.1)), ← add_assoc]
  | bac =>
    refine ⟨b ∘ g, a ∘ g, c ∘ g, ib.comp ig, ia.comp ig, ic.comp ig, fun d => ?_⟩
    change b (g d.1) + a (g d.2.1) + c (g d.2.2) = a (g d.2.1) + b (g d.1) + c (g d.2.2)
    rw [add_comm (b (g d.1))]
  | bca =>
    refine ⟨c ∘ g, a ∘ g, b ∘ g, ic.comp ig, ia.comp ig, ib.comp ig, fun d => ?_⟩
    change c (g d.1) + a (g d.2.1) + b (g d.2.2) = a (g d.2.1) + b (g d.2.2) + c (g d.1)
    abel
  | cab =>
    refine ⟨b ∘ g, c ∘ g, a ∘ g, ib.comp ig, ic.comp ig, ia.comp ig, fun d => ?_⟩
    change b (g d.1) + c (g d.2.1) + a (g d.2.2) = a (g d.2.2) + b (g d.1) + c (g d.2.1)
    abel
  | cba =>
    refine ⟨c ∘ g, b ∘ g, a ∘ g, ic.comp ig, ib.comp ig, ia.comp ig, fun d => ?_⟩
    change c (g d.1) + b (g d.2.1) + a (g d.2.2) = a (g d.2.2) + b (g d.2.1) + c (g d.1)
    abel

private theorem enc_diag :
    (∑ j : Fin 6, (j.val + 8 * j.val) * 64 ^ j.val) = 48929514048 := by
  decide

private theorem enc_bases (p : List C) (hp : p ∈ Seed.bases) :
    let r : Fin 6 → C := fun j => p[j.val]?.getD (0, 0, 0)
    (∀ j : Fin 6, r j ∈ p) ∧
    (∀ d, d ∈ p → ∃ j : Fin 6, r j = d) ∧
    ((∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val) = 38079111744 ∨
     (∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val) = 30428246592 ∨
     (∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val) = 21972529728 ∨
     (∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val) = 20630869632 ∨
     (∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val) = 35797382784 ∨
     (∑ j : Fin 6, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val) = 18483394176) := by
  unfold Seed.bases at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem bases_row_fst_inj (p : List C) (hp : p ∈ Seed.bases) :
    Function.Injective (fun j : Fin 6 => p[j.val]?.getD (0, 0, 0)) := by
  unfold Seed.bases at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem h2_proved : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro B H ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  let s : Picture.Scene B H := ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  obtain ⟨D0, G0, raw, anc⟩ := align (scene_raw s)
  have sc0 := raw_scene raw
  have cand := to_candidate sc0
  have lat := labelLatin raw (fun _ _ _ e => add_left_cancel e) (fun _ _ _ e => add_right_cancel e)
  have st : Starting D0 (ZMod 2) := ⟨cand, anc, lat, ceiling cand anc lat, all_prefixes sc0⟩
  obtain ⟨p, hp, g, m, ig, mp⟩ := Seed.two st
  have og : ∀ i : I, ∃ j : I, g j = i := Seed.onto ig
  let f : C → C := Seed.frame g m
  have fi : Function.Injective f := Seed.frame_inj ig m
  have fo : ∀ d : C, ∃ x : C, f x = d := Seed.frame_onto ig m
  let r1 : I → C := fun j => p[j.val]?.getD (0, 0, 0)
  obtain ⟨r1_mem, r1_onto, r1_enc⟩ := enc_bases p hp
  have r1_inj : Function.Injective r1 := bases_row_fst_inj p hp
  have h1_pull (j : I) : ∃ l : I, D0 1 l = f (r1 j) := (mp (r1 j)).mp (r1_mem j)
  let σ : I → I := fun j => Classical.choose (h1_pull j)
  have hσ (j : I) : D0 1 (σ j) = f (r1 j) := Classical.choose_spec (h1_pull j)
  have σ_inj : Function.Injective σ := by
    intro a b e
    exact r1_inj (fi ((hσ a).symm.trans ((congrArg (D0 1) e).trans (hσ b))))
  have σ_onto : ∀ l : I, ∃ j : I, σ j = l := by
    intro l
    obtain ⟨x, hx⟩ := fo (D0 1 l)
    have hxp : x ∈ p := (mp x).mpr ⟨l, hx.symm⟩
    obtain ⟨j, rfl⟩ := r1_onto x hxp
    refine ⟨j, ?_⟩
    exact perm (fun t => (D0 1 t).1) (sc0.perms 1).1
      (congrArg Prod.fst ((hσ j).trans hx))
  let D : Grid := fun i j =>
    if i = 0 then (j, j, j)
    else if i = 1 then r1 j
    else Classical.choose (fo (D0 i j))
  let τ : U → I → I := fun i j =>
    if i = 0 then g j
    else if i = 1 then σ j
    else j
  have hτ_onto (i : U) : ∀ l : I, ∃ j : I, τ i j = l := by
    intro l
    by_cases h0 : i = 0
    · subst h0; exact og l
    · by_cases h1 : i = 1
      · subst h1; exact σ_onto l
      · exact ⟨l, by simp [τ, h0, h1]⟩
  have hτ_inj (i : U) : Function.Injective (τ i) := perm (τ i) (hτ_onto i)
  have link (i : U) (j : I) : f (D i j) = D0 i (τ i j) := by
    by_cases h0 : i = 0
    · subst h0
      simp only [D, τ, if_true]
      exact (Seed.samePoint g m j).trans (anc.diagonal (g j)).symm
    · by_cases h1 : i = 1
      · subst h1
        simp only [D, τ, if_neg h0, if_true]
        exact (hσ j).symm
      · simp only [D, τ, if_neg h0, if_neg h1]
        exact Classical.choose_spec (fo (D0 i j))
  have same (i : U) (j : I) (k : U) (l : I) : D i j = D k l ↔ D0 i (τ i j) = D0 k (τ k l) := by
    rw [← link i j, ← link k l]
    exact ⟨congrArg f, fun h => fi h⟩
  have occ_iff (i : U) (d : C) : (∃ j : I, D i j = d) ↔ (∃ l : I, D0 i l = f d) := by
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨τ i j, (link i j).symm⟩
    · rintro ⟨l, hl⟩
      obtain ⟨j, rfl⟩ := hτ_onto i l
      exact ⟨j, fi ((link i j).trans hl)⟩
  let G : M → C → Prop := fun w d => G0 w (f d)
  have g_perms : ∀ i : U, (∀ z : I, ∃ j, (D i j).1 = z) ∧
      (∀ z : I, ∃ j, (D i j).2.1 = z) ∧ (∀ z : I, ∃ j, (D i j).2.2 = z) := by
    intro i
    have row_inj : Function.Injective (fun j : I => D i j) := by
      intro a b e
      have h0 : D0 i (τ i a) = D0 i (τ i b) := (same i a i b).mp e
      exact hτ_inj i (perm (fun t => (D0 i t).1) (sc0.perms i).1 (congrArg Prod.fst h0))
    have axis_inj (coord : C → I) (hsep : ∀ d e, coord d = coord e → Picture.agree d e) :
        Function.Injective (fun j => coord (D i j)) := by
      intro a b e
      have hs := agree_of_frame ig m (hsep _ _ e)
      change Picture.agree (f (D i a)) (f (D i b)) at hs
      rw [link i a, link i b] at hs
      rcases hs with u | u | u
      · exact hτ_inj i (perm (fun t => (D0 i t).1) (sc0.perms i).1 u)
      · exact hτ_inj i (perm (fun t => (D0 i t).2.1) (sc0.perms i).2.1 u)
      · exact hτ_inj i (perm (fun t => (D0 i t).2.2) (sc0.perms i).2.2 u)
    have surj_of_inj (q : I → I) (hq : Function.Injective q) : ∀ z : I, ∃ j : I, q j = z :=
      fun z => Finite.surjective_of_injective hq z
    exact ⟨
      surj_of_inj _ (axis_inj Prod.fst (fun _ _ h => Or.inl h)),
      surj_of_inj _ (axis_inj (fun d => d.2.1) (fun _ _ h => Or.inr (Or.inl h))),
      surj_of_inj _ (axis_inj (fun d => d.2.2) (fun _ _ h => Or.inr (Or.inr h)))
    ⟩
  have g_labels : ∃ x y z : I → Label.H, Function.Injective x ∧ Function.Injective y ∧
      Function.Injective z ∧ ∀ i j, x (D i j).1 + y (D i j).2.1 + z (D i j).2.2 = 0 := by
    obtain ⟨a, b, c, ia, ib, ic, tot⟩ := sc0.labels
    obtain ⟨a', b', c', ia', ib', ic', eq⟩ := labels_pullback ia ib ic ig m (fun _ _ => trivial)
    refine ⟨a', b', c', ia', ib', ic', fun i j => ?_⟩
    have heq := eq (D i j)
    change a' (D i j).1 + b' (D i j).2.1 + c' (D i j).2.2 = a (f (D i j)).1 + b (f (D i j)).2.1 + c (f (D i j)).2.2 at heq
    rw [heq, link i j]
    exact tot i (τ i j)
  have g_cover : ∀ i w, w ≠ Sum.inl i → ∃ j, G w (D i j) := by
    intro i w hw
    obtain ⟨l, hl⟩ := sc0.cover i w hw
    obtain ⟨j, rfl⟩ := hτ_onto i l
    exact ⟨j, by show G0 w (f (D i j)); rw [link i j]; exact hl⟩
  have g_miss : ∀ i j, ¬ G (Sum.inl i) (D i j) := by
    intro i j h
    change G0 (Sum.inl i) (f (D i j)) at h
    rw [link i j] at h
    exact sc0.miss i (τ i j) h
  have g_shared : ∀ i j k l, i ≠ k → D i j = D k l → ∃ a, G (Sum.inl a) (D i j) := by
    intro i j k l ne e
    obtain ⟨a, ha⟩ := sc0.shared i (τ i j) k (τ k l) ne ((same i j k l).mp e)
    exact ⟨a, by show G0 (Sum.inl a) (f (D i j)); rw [link i j]; exact ha⟩
  have g_simple : ∀ i j d, G (Sum.inl i) d → G (Sum.inl j) d → i = j :=
    fun i j d hi hj => sc0.simple i j (f d) hi hj
  have g_clash : ∀ w d e, G w d → G w e → (d.1 = e.1 ∨ d.2.1 = e.2.1 ∨ d.2.2 = e.2.2) → d = e :=
    fun w d e hd he sh => fi (sc0.clash w (f d) (f e) hd he (agree_of_frame ig m sh))
  have g_pair : ∀ w z d e, w ≠ z → G w d → G w e → G z d → G z e → d = e :=
    fun w z d e ne h1 h2 h3 h4 => fi (sc0.pair w z (f d) (f e) ne h1 h2 h3 h4)
  have g_unique : ∀ d e, (∃ i, ∀ k, k ≠ i → ∃ j, D k j = d) →
      (∃ i, ∀ k, k ≠ i → ∃ j, D k j = e) → d = e := by
    intro d e ⟨id, hd⟩ ⟨ie, he⟩
    apply fi
    refine sc0.unique (f d) (f e) ⟨id, fun k hk => (occ_iff k d).mp (hd k hk)⟩
      ⟨ie, fun k hk => (occ_iff k e).mp (he k hk)⟩
  have g_start : ∃ i j k l, i ≠ k ∧ D i j = D k l := by
    obtain ⟨i, l1, k, l2, ne, eq⟩ := sc0.start
    obtain ⟨j1, rfl⟩ := hτ_onto i l1
    obtain ⟨j2, rfl⟩ := hτ_onto k l2
    exact ⟨i, j1, k, j2, ne, (same i j1 k j2).mpr eq⟩
  refine ⟨D, G, ⟨g_perms, g_labels, g_cover, g_miss, g_shared, g_simple, g_clash, g_pair, g_unique, g_start⟩, ?_, ?_⟩
  · simpa [D] using enc_diag
  · simpa [D] using r1_enc

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.SceneToCanonicalProof

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.SceneToCanonicalProof.h2_proved
