import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Self-contained Away (#406040) leaf: H2b_FrontFromCircuit.lean
-- Proves R2_AwayLocal.H2 using 45 W30AwayCircuit/Graph4/Strong modules
-- Zero cross-leaf imports | zero AwayLocal* deps | LF only

-- === BEGIN W29AwayPitch.lean ===
section
namespace AwayPitch
abbrev Dir := Fin 13
abbrev Index := Fin 7

def p0 : Nat → Int
  | 0 => -3
  | 1 => -3
  | 2 => -2
  | 3 => -2
  | 4 => -1
  | 5 => -1
  | 6 => -1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | _ => 3

def q0 : Nat → Int
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 3
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 2
  | 8 => 3
  | 9 => 1
  | 10 => 3
  | 11 => 1
  | _ => 2

def p (i : Dir) := p0 i.val
def q (i : Dir) := q0 i.val
def det (i j : Dir) := p i * q j - p j * q i
def block (i : Dir) (n : Nat) :=
  (List.finRange 13).filter fun j => (det i j).natAbs % n == 0

def cone (neg short : Bool) := (List.finRange 13).filter fun i =>
  (decide (p i < 0) == neg) && (if short then q i != 3 else (p i).natAbs != 3)

theorem basic : ∀ i : Dir, 0 < q i ∧ p i ≠ 0 ∧
    (q i = 3 → (p i).natAbs ≤ 2) ∧ ((p i).natAbs = 3 → q i ≤ 2) := by
  decide +kernel

theorem sep : ∀ i j : Dir, i ≠ j → 0 < (det i j).natAbs ∧ (det i j).natAbs ≤ 18 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem periods : ∀ i : Dir, ∀ n : Fin 19, 2 ≤ n.val → (block i n.val).length ≤ 5 := by
  decide +kernel

theorem sectors : ∀ neg short, (cone neg short).length ≤ 5 := by
  decide +kernel

def distance (i j : Index) : Int := j.val - (i.val : Int)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 4096 in
theorem slopes : ∀ a b c : Index, a < b → b < c → ∀ x y z : Index,
    distance x y ≠ 0 → distance x y ≠ distance a b →
    distance x y * distance a c = distance x z * distance a b →
      ∃ i : Dir, q i * distance x y = p i * distance a b ∧
        (q i = 3 → a.val = 0 ∧ c.val = 6) ∧
        ((p i).natAbs = 3 → (x.val = 0 ∧ z.val = 6) ∨ (x.val = 6 ∧ z.val = 0)) := by
  decide +kernel

end AwayPitch
end
-- === END W29AwayPitch.lean ===

-- === BEGIN W30AwayLightRoutes.lean ===
section
namespace AwayRoute
abbrev U := Fin 6
abbrev Cell := Nat × Nat × Nat × Nat
abbrev Bag := List Cell
abbrev Plan := List (U × Bag)
def users : List U := [0,1,2,3,4,5]
theorem indexed : ∀ i : U, i ∈ users := by decide
theorem unique : users.Nodup := by decide
def owns (c : Cell) (h : U) : Bool := c.2.2.2.testBit h.val
def apart (a b : Cell) : Bool := a.1 != b.1 && a.2.1 != b.2.1 && a.2.2.1 != b.2.2.1
def pair (j : U) (a b : Cell) : Bool :=
  a == b || (apart a b && users.all fun t => t == j || !(owns a t && owns b t))

structure Incidence (multi single : Bag) (ray : U → Cell → Prop) : Prop where
  used : ∀ c ∈ multi, ∃ h, ray h c
  once : ∀ h j c, ray h c → ray j c → h = j
  avoid : ∀ h c, ray h c → owns c h = false
  cover : ∀ h i, i ≠ h → ∃ c ∈ multi ++ single, ray h c ∧ owns c i = true
  owner : ∀ h, ∃ j, ∀ a b, ray h a → ray h b → pair j a b = true

-- Single-use entries may be discarded unless needed for coverage.
def pieces : Bag → List Bag
  | [] => [[]]
  | c :: t => let u := pieces t; u ++ u.map (c :: ·)
theorem pick (b : Bag) (P : Cell → Prop) :
    ∃ s ∈ pieces b, ∀ a, a ∈ s ↔ a ∈ b ∧ P a := by
  classical
  induction b with
  | nil => exact ⟨[],by simp [pieces],by simp⟩
  | cons c b ih =>
    obtain ⟨s,m,h⟩ := ih
    rw [pieces]
    by_cases e : P c
    · refine ⟨c::s,List.mem_append_right _ (List.mem_map.mpr ⟨s,m,rfl⟩),?_⟩
      intro a
      by_cases eq : a = c
      · simp [eq,e]
      simp [eq,h a]
    refine ⟨s,List.mem_append_left _ m,?_⟩
    intro a
    by_cases eq : a = c
    · simp [eq,e,h c]
    simp [eq,h a]

def sound (b : Bag) : Bool := users.any fun j => b.all fun a => b.all fun c => pair j a c
def possible (v : Bag) (h : U) := v.filter fun c => !(owns c h)
def seeds (v : Bag) (h : U) := (pieces (possible v h)).filter sound

variable {multi single : Bag} {ray : U → Cell → Prop}
def collected (v : Bag) (ray : U → Cell → Prop) (h : U) (s : Bag) : Prop :=
  (∀ c ∈ s, ray h c) ∧ ∀ c ∈ v, ray h c → c ∈ s

theorem sound_of (law : Incidence multi single ray) {h : U} {s : Bag}
    (used : ∀ c ∈ s, ray h c) : sound s = true := by
  obtain ⟨j,ok⟩ := law.owner h
  apply List.any_eq_true.mpr
  refine ⟨j,indexed j,List.all_eq_true.mpr ?_⟩
  intro c hc
  exact List.all_eq_true.mpr fun d hd => ok c d (used c hc) (used d hd)

theorem seed_of (law : Incidence multi single ray) (h : U) :
    ∃ s ∈ seeds multi h, collected multi ray h s := by
  obtain ⟨s,m,e⟩ := pick (possible multi h) (ray h)
  have h1 : ∀ c ∈ s, ray h c := fun c hc => ((e c).mp hc).2
  refine ⟨s,List.mem_filter.mpr ⟨m,sound_of law h1⟩,h1,?_⟩
  intro c hc a
  exact (e c).mpr ⟨List.mem_filter.mpr ⟨hc,by simp [law.avoid h c a]⟩,a⟩

def fill (single : Bag) (h : U) : List U → Bag → List Bag
  | [], s => [s]
  | i :: t, s =>
    if i == h || s.any (fun c => owns c i) then fill single h t s
    else ((possible single h).filter (fun c => owns c i && sound (c::s))).flatMap
      fun c => fill single h t (c::s)

theorem filled (law : Incidence multi single ray) {h : U} (t : List U)
    (s : Bag) (info : collected multi ray h s) :
    ∃ r ∈ fill single h t s, collected multi ray h r := by
  induction t generalizing s with
  | nil => exact ⟨s,by simp [fill],info⟩
  | cons i t ih =>
    rw [fill]
    split
    · exact ih s info
    next bad =>
      have ne : i ≠ h := fun e => bad (by simp [e])
      obtain ⟨c,mem,a,u⟩ := law.cover h i ne
      have r : c ∈ single := by
        rcases List.mem_append.mp mem with m|m
        · exfalso
          apply bad
          rw [Bool.or_eq_true]
          exact Or.inr (List.any_eq_true.mpr ⟨c,info.2 c m a,u⟩)
        exact m
      have all : ∀ d ∈ c::s, ray h d := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl|m
        · exact a
        exact info.1 d m
      obtain ⟨z,m,f⟩ := ih (c::s) ⟨all,fun d hd p => List.mem_cons_of_mem _ (info.2 d hd p)⟩
      refine ⟨z,List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr ⟨?_,?_⟩,m⟩,f⟩
      · exact List.mem_filter.mpr ⟨r,by simp [law.avoid h c a]⟩
      rw [Bool.and_eq_true]
      exact ⟨u,sound_of law all⟩

def options (multi single : Bag) (h : U) :=
  (seeds multi h).flatMap (fill single h users)
theorem available (law : Incidence multi single ray) (h : U) :
    ∃ s ∈ options multi single h, collected multi ray h s := by
  obtain ⟨s,m,f⟩ := seed_of law h
  obtain ⟨r,t,z⟩ := filled law users s f
  exact ⟨r,List.mem_flatMap.mpr ⟨s,m,t⟩,z⟩

def clash (s : Bag) (l : Plan) := l.any fun p => p.2.any fun x => s.contains x
def deals (opts : U → List Bag) : List U → List Plan
  | [] => [[]]
  | h::hs => (deals opts hs).flatMap fun l =>
      ((opts h).filter (fun s => !(clash s l))).map fun s => (h,s)::l

def lists (multi : Bag) (opts : U → List Bag) :=
  (deals opts users).filter (fun l => multi.all fun c => l.any fun p => p.2.contains c)

def witness (ray : U → Cell → Prop) (l : Plan) : Prop :=
  ∀ p ∈ l, ∀ c ∈ p.2, ray p.1 c

theorem issued (law : Incidence multi single ray) (opts : U → List Bag)
    (hq : ∀ h, options multi single h = opts h)
    (t : List U) (nt : t.Nodup) :
    ∃ l ∈ deals opts t,
      (∀ p ∈ l, p.1 ∈ t ∧ collected multi ray p.1 p.2) ∧
      ∀ h ∈ t, ∃ s, (h,s) ∈ l := by
  induction t with
  | nil => exact ⟨[],by simp [deals],by simp⟩
  | cons h t ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp nt
    obtain ⟨l,m,f,g⟩ := ih v
    obtain ⟨s,r,a⟩ := available law h
    rw [hq] at r
    have no : clash s l = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨p,hp,e⟩ := List.any_eq_true.mp bad
      obtain ⟨c,hc,b⟩ := List.any_eq_true.mp e
      have eq := law.once h p.1 c (a.1 c (List.contains_iff_mem.mp b)) ((f p hp).2.1 c hc)
      exact u (eq.symm ▸ (f p hp).1)
    refine ⟨(h,s)::l,List.mem_flatMap.mpr ⟨l,m,List.mem_map.mpr
      ⟨s,List.mem_filter.mpr ⟨r,by simp [no]⟩,rfl⟩⟩,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|e
      · exact ⟨by simp,a⟩
      exact ⟨List.mem_cons_of_mem _ (f p e).1,(f p e).2⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|b
    · exact ⟨s,by simp⟩
    obtain ⟨d,md⟩ := g j b
    exact ⟨d,List.mem_cons_of_mem _ md⟩

theorem choices (law : Incidence multi single ray) (opts : U → List Bag)
    (hq : ∀ h, options multi single h = opts h) :
    ∃ l ∈ lists multi opts, witness ray l := by
  obtain ⟨l,m,a,b⟩ := issued law opts hq users unique
  refine ⟨l,List.mem_filter.mpr ⟨m,List.all_eq_true.mpr ?_⟩,
    fun p hp => (a p hp).2.1⟩
  intro c hc
  obtain ⟨h,hh⟩ := law.used c hc
  obtain ⟨s,hs⟩ := b h (indexed h)
  exact List.any_eq_true.mpr ⟨(h,s),hs,List.contains_iff_mem.mpr ((a _ hs).2.2 _ hc hh)⟩

end AwayRoute
end
-- === END W30AwayLightRoutes.lean ===

-- === BEGIN W30AwayWeave.lean ===
section
namespace AwayFour
open Finset Function
open scoped Classical
noncomputable section

def mates (S T : Finset ℝ) (k x : ℝ) := S.filter fun y => k-x-y ∈ T
def demand (R S T : Finset ℝ) (k y : ℝ) :=
  R.filter fun x => (mates (S.erase y) T k x).card ≤ 3

def hit (R S T : Finset ℝ) (k : ℝ) := ∀ x ∈ R, 4 ≤ (mates S T k x).card

structure Thick (R S T : Finset ℝ) (k : ℝ) : Prop where
  nr : R.card = 7
  ns : S.card = 7
  nt : T.card = 7
  total : R.sum id + S.sum id + T.sum id = 7*k
  rs : hit R S T k
  st : hit S T R k
  tr : hit T R S k

structure Ends (S : Finset ℝ) (d : ℝ) : Prop where
  lo : 0 ∈ S
  hi : d ∈ S
  interior : ∀ x ∈ S, 0 ≤ x ∧ x ≤ d

variable {R S T : Finset ℝ} {k d e f t : ℝ}

theorem hit.flip (h : hit R S T k) : hit R T S k := by
  intro x xr
  let F := fun y : ℝ => k-x-y
  have fit : (mates S T k x).image F ⊆ mates T S k x := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by
      unfold F
      rw [sub_sub_cancel]
      exact (mem_filter.mp hy).1⟩
  have inj : Injective F := fun _ _ eq => sub_right_inj.mp eq
  have size := card_le_card fit
  rw [card_image_of_injective _ inj] at size
  exact (h x xr).trans size

theorem Thick.turn (h : Thick R S T k) : Thick S T R k :=
  ⟨h.ns,h.nt,h.nr,by linarith [h.total],h.st,h.tr,h.rs⟩

theorem Thick.flip (h : Thick R S T k) : Thick S R T k :=
  ⟨h.ns,h.nr,h.nt,by linarith [h.total],h.st.flip,h.rs.flip,h.tr.flip⟩

/-- Four distinct partners at each of the two extremes in R share at least
    one partner in S. The associated values in T differ by the width of R. -/
theorem spread (h : Thick R S T k) (x : Ends R d) (z : Ends T f) : d ≤ f := by
  let L := mates S T k 0
  let U := mates S T k d
  have both : (L ∩ U).Nonempty := by
    have l : 4 ≤ L.card := h.rs 0 x.lo
    have u : 4 ≤ U.card := h.rs d x.hi
    have bound : L ∪ U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have s := (card_le_card bound).trans_eq h.ns
    have eq := card_union_add_card_inter L U
    exact card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := both
  have a := z.interior _ (mem_filter.mp (mem_inter.mp hy).1).2
  have b := z.interior _ (mem_filter.mp (mem_inter.mp hy).2).2
  linarith

theorem same_width (h : Thick R S T k) (x : Ends R d) (y : Ends S e) (z : Ends T f) :
    d = e ∧ d = f := by
  have a := spread h x z
  have b := spread h.turn y x
  have c := spread h.turn.turn z y
  exact ⟨le_antisymm (a.trans c) b,le_antisymm a (c.trans b)⟩

def lower (A : Finset ℝ) (v : ℝ) := A.filter fun x => x ≤ v
def upper (A : Finset ℝ) (v : ℝ) := A.filter fun x => v ≤ x

structure Split (S T : Finset ℝ) (d t : ℝ) : Prop where
  middle : t ∈ S
  nl : (lower S t).card = 4
  nu : (upper S t).card = 4
  left : ∀ x ∈ lower S t, t-x ∈ T
  right : ∀ x ∈ upper S t, t+d-x ∈ T

theorem split_at_median (h : Thick R S T (t+d)) (x : Ends R d) (z : Ends T d) :
    Split S T d t := by
  let L := mates S T (t+d) d
  let U := mates S T (t+d) 0
  have a : 4 ≤ L.card := h.rs d x.hi
  have b : 4 ≤ U.card := h.rs 0 x.lo
  have l (j) (hj : j ∈ L) : t-j ∈ T := by
    have e := (mem_filter.mp hj).2
    simpa only [add_sub_cancel_right] using e
  have u (j) (hj : j ∈ U) : t+d-j ∈ T := by
    have e := (mem_filter.mp hj).2
    simpa only [sub_zero] using e
  have ll (j) (hj : j ∈ L) : j ≤ t := sub_nonneg.mp (z.interior _ (l j hj)).1
  have uu (j) (hj : j ∈ U) : t ≤ j := by linarith [(z.interior _ (u j hj)).2]
  have sub : L ∩ U ⊆ {t} := by
    intro j hj
    exact mem_singleton.mpr (le_antisymm (ll j (mem_inter.mp hj).1) (uu j (mem_inter.mp hj).2))
  have small := card_le_card sub
  rw [card_singleton] at small
  have both : L ∪ U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have bd := card_le_card both
  have n := h.ns
  have eq := card_union_add_card_inter L U
  have full : L ∪ U = S := eq_of_subset_of_card_le both (by omega)
  have centre : L ∩ U = {t} := eq_of_subset_of_card_le sub (by rw [card_singleton];omega)
  have mid : t ∈ L ∩ U := centre.symm ▸ mem_singleton_self _
  have el : lower S t = L := by
    ext j
    refine ⟨fun hj => ?_,fun hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,ll j hj⟩⟩
    obtain ⟨m,r⟩ := mem_filter.mp hj
    rw [← full] at m
    rcases mem_union.mp m with e|e
    · exact e
    rw [le_antisymm r (uu j e)]
    exact (mem_inter.mp mid).1
  have eu : upper S t = U := by
    ext j
    refine ⟨fun hj => ?_,fun hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,uu j hj⟩⟩
    obtain ⟨m,r⟩ := mem_filter.mp hj
    rw [← full] at m
    rcases mem_union.mp m with e|e
    · rw [le_antisymm (ll j e) r]
      exact (mem_inter.mp mid).2
    exact e
  exact ⟨(mem_filter.mp (mem_inter.mp mid).1).1,by rw [el];omega,by rw [eu];omega,
    by rw [el];exact l,by rw [eu];exact u⟩

theorem joined (a : Split R S d t) (b : Split S T d t)
    (x : Ends R d) : R ⊆ T := by
  intro j hj
  rcases le_total j t with r|r
  · have k := a.left j (mem_filter.mpr ⟨hj,r⟩)
    have e := b.left (t-j) (mem_filter.mpr ⟨k,sub_le_self _ (x.interior j hj).1⟩)
    rwa [sub_sub_cancel] at e
  have k := a.right j (mem_filter.mpr ⟨hj,r⟩)
  have e := b.right (t+d-j) (mem_filter.mpr ⟨k,by linarith [(x.interior j hj).2]⟩)
  rwa [sub_sub_cancel] at e

theorem same_sets (h : Thick R S T (t+d)) (x : Ends R d) (y : Ends S d) (z : Ends T d) :
    R = S ∧ R = T := by
  have rz := split_at_median h.flip y z
  have ry := split_at_median h.turn.turn z y
  have yz := split_at_median h x z
  have zz : Split T S d t := split_at_median h.turn.turn.flip x y
  exact ⟨eq_of_subset_of_card_le (joined rz zz x) (by rw [h.nr,h.ns]),
    eq_of_subset_of_card_le (joined ry yz x) (by rw [h.nr,h.nt])⟩



theorem reflect_sum (A : Finset ℝ) (k : ℝ) (n : A.card = 4)
    (closed : ∀ x ∈ A, k - x ∈ A) : A.sum id = 2*k := by
  let G := fun x : ℝ => k-x
  have inj : Injective G := fun _ _ eq => sub_right_inj.mp eq
  have e : A.image G = A :=
    eq_of_subset_of_card_le (image_subset_iff.mpr closed) (card_image_of_injective _ inj).symm.le
  have eq : (A.image G).sum id = ∑ x ∈ A, (k - x) := sum_image inj.injOn
  rw [e,sum_sub_distrib,sum_const,n,nsmul_eq_mul] at eq
  change (∑ x ∈ A, x) = (↑(4:ℕ):ℝ) * k - ∑ x ∈ A, x at eq
  norm_num at eq
  change (∑ x ∈ A, x) = _
  linarith

theorem ranges (s : Split S S d t) (e : Ends S d) :
    (lower S t).sum id = 2*t ∧ (upper S t).sum id = 2*(t+d) ∧
    lower S t ∪ upper S t = S ∧ lower S t ∩ upper S t = {t} := by
  refine ⟨reflect_sum _ t s.nl ?_,reflect_sum _ (t+d) s.nu ?_,?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨s.left x hx,sub_le_self _ (e.interior x (mem_filter.mp hx).1).1⟩
  · intro x hx
    exact mem_filter.mpr ⟨s.right x hx,by linarith [(e.interior x (mem_filter.mp hx).1).2]⟩
  · ext x
    simp only [lower,upper,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (le_total x t).imp (And.intro h) (And.intro h)⟩
  ext x
  simp only [lower,upper,mem_inter,mem_filter,mem_singleton]
  exact ⟨fun h => le_antisymm h.1.2 h.2.2,fun h => h.symm ▸
    (show (t ∈ S ∧ t ≤ t) ∧ (t ∈ S ∧ t ≤ t) from ⟨⟨s.middle,le_rfl⟩,s.middle,le_rfl⟩)⟩

theorem centred (h : Thick S S S (t+d)) (e : Ends S d) : d = 2*t := by
  obtain ⟨a,b,c,g⟩ := ranges (split_at_median h e e) e
  have w : (lower S t ∪ upper S t).sum id + (lower S t ∩ upper S t).sum id = (lower S t).sum id + (upper S t).sum id := sum_union_inter
  rw [c,g,sum_singleton,id_eq,a,b] at w
  linarith [h.total]

theorem middle_pair (A : Finset ℝ) {x y : ℝ} (n : A.card = 4)
    (xa : x ∈ A) (ya : y ∈ A) (bounds : ∀ r ∈ A, x ≤ r ∧ r ≤ y)
    (total : A.sum id = 2*(x+y)) :
    ∃ r : ℝ, x < r ∧ r < x+y-r ∧ A = {x,y,r,x+y-r} := by
  have xy : x ≠ y := by
    intro eq
    subst y
    have sub : A ⊆ {x} := fun r hr => mem_singleton.mpr (le_antisymm (bounds r hr).2 (bounds r hr).1)
    have bound := card_le_card sub
    rw [card_singleton,n] at bound
    omega
  have ym := mem_erase.mpr ⟨xy.symm,ya⟩
  have two : ((A.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem ym,card_erase_of_mem xa,n]
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  have val (r) (m : r ∈ ({a,b}:Finset ℝ)) : r ≠ y ∧ r ≠ x ∧ r ∈ A := by
    rw [← eq] at m
    exact ⟨(mem_erase.mp m).1,mem_erase.mp (mem_erase.mp m).2⟩
  obtain ⟨ay,ax,ha⟩ := val a (by simp)
  obtain ⟨by',bx,hb⟩ := val b (by simp)
  have rep : A = {x,y,a,b} := by rw [← eq,insert_erase ym,insert_erase xa]
  rw [rep,sum_insert (by simp [xy,ax.symm,bx.symm]),
    sum_insert (by simp [ay.symm,by'.symm]),sum_insert (by simpa using ne),
    sum_singleton] at total
  simp only [id_eq] at total
  rcases lt_or_gt_of_ne ne with lt|lt
  · refine ⟨a,lt_of_le_of_ne (bounds a ha).1 ax.symm,?_,?_⟩
    · linarith
    rw [rep,show x+y-a=b by linarith]
  refine ⟨b,lt_of_le_of_ne (bounds b hb).1 bx.symm,?_,?_⟩
  · linarith
  rw [rep,show x+y-b=a by linarith]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

def shape (t a b : ℝ) : Finset ℝ := {0,a,t-a,t,t+b,2*t-b,2*t}

theorem describe (h : Thick S S S (t+2*t)) (e : Ends S (2*t)) :
    ∃ a b, 0 < a ∧ a < t-a ∧ 0 < b ∧ b < t-b ∧ S = shape t a b := by
  have s := split_at_median h e e
  obtain ⟨a,b,c,_⟩ := ranges s e
  obtain ⟨l,u⟩ := e.interior t s.middle
  obtain ⟨x,xp,xr,left⟩ := middle_pair (lower S t) (x:=0) (y:=t) s.nl
    (mem_filter.mpr ⟨e.lo,l⟩) (mem_filter.mpr ⟨s.middle,le_rfl⟩)
    (fun i hi => ⟨(e.interior i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
    (by simpa only [zero_add] using a)
  obtain ⟨y,yp,yr,right⟩ := middle_pair (upper S t) (x:=t) (y:=2*t) s.nu
    (mem_filter.mpr ⟨s.middle,le_rfl⟩) (mem_filter.mpr ⟨e.hi,u⟩)
    (fun i hi => ⟨(mem_filter.mp hi).2,(e.interior i (mem_filter.mp hi).1).2⟩) b
  refine ⟨x,y-t,xp,by linarith,by linarith,by linarith,?_⟩
  rw [← c,left,right,shape,zero_add,show t+(y-t)=y by ring,show 2*t-(y-t)=t+2*t-y by ring]
  ext z
  simp only [mem_union,mem_insert,mem_singleton]
  tauto


theorem card3 (A : Finset ℝ) (u v w : ℝ) (sub : A ⊆ {u,v,w}) : A.card ≤ 3 := by
  have a := card_le_card sub
  have b := card_insert_le u ({v,w} : Finset ℝ)
  have c := card_insert_le v ({w} : Finset ℝ)
  rw [card_singleton] at c
  omega

set_option maxHeartbeats 6000000 in
theorem symmetric {a b : ℝ} (ha : 0 < a) (la : a < t-a)
    (hb : 0 < b) (lb : b < t-b)
    (h : hit (shape t a b) (shape t a b) (shape t a b) (t+2*t)) : a = b := by
  by_contra ne
  have many := h a (by simp [shape])
  have few : (mates (shape t a b) (shape t a b) (t+2*t) a).card ≤ 3 := by
    apply card3 _ (t-a) (t+b) (2*t)
    intro y hy
    obtain ⟨m,n⟩ := mem_filter.mp hy
    simp only [shape,mem_insert,mem_singleton] at m n ⊢
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        (rcases n with n|n|n|n|n|n|n <;> exact (ne (by linarith)).elim)
  omega

set_option maxHeartbeats 6000000 in
theorem forced0 {a : ℝ} (ha : 0 < a) (la : a < t-a) (bad : t ≠ 3*a) :
    (0) ∈ demand (shape t a a) (shape t a a) (shape t a a) (t+2*t) t := by
  refine mem_filter.mpr ⟨by simp [shape],?_⟩
  apply card3 _ (t+a) (2*t-a) (2*t)
  intro y hy
  obtain ⟨e,n⟩ := mem_filter.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp e
  simp only [shape,mem_insert,mem_singleton] at m n ⊢
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact (ne rfl).elim |
      (rcases n with n|n|n|n|n|n|n <;> exact (bad (by linarith)).elim)

set_option maxHeartbeats 6000000 in
theorem forced1 {a : ℝ} (ha : 0 < a) (la : a < t-a) (bad : t ≠ 3*a) :
    (a) ∈ demand (shape t a a) (shape t a a) (shape t a a) (t+2*t) t := by
  refine mem_filter.mpr ⟨by simp [shape],?_⟩
  apply card3 _ (t-a) (2*t-a) (2*t)
  intro y hy
  obtain ⟨e,n⟩ := mem_filter.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp e
  simp only [shape,mem_insert,mem_singleton] at m n ⊢
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact (ne rfl).elim |
      (rcases n with n|n|n|n|n|n|n <;> exact (bad (by linarith)).elim)

set_option maxHeartbeats 6000000 in
theorem forced2 {a : ℝ} (ha : 0 < a) (la : a < t-a) (bad : t ≠ 3*a) :
    (t-a) ∈ demand (shape t a a) (shape t a a) (shape t a a) (t+2*t) t := by
  refine mem_filter.mpr ⟨by simp [shape],?_⟩
  apply card3 _ (a) (t+a) (2*t)
  intro y hy
  obtain ⟨e,n⟩ := mem_filter.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp e
  simp only [shape,mem_insert,mem_singleton] at m n ⊢
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact (ne rfl).elim |
      (rcases n with n|n|n|n|n|n|n <;> exact (bad (by linarith)).elim)

set_option maxHeartbeats 6000000 in
theorem forced5 {a : ℝ} (ha : 0 < a) (la : a < t-a) (bad : t ≠ 3*a) :
    (2*t-a) ∈ demand (shape t a a) (shape t a a) (shape t a a) (t+2*t) t := by
  refine mem_filter.mpr ⟨by simp [shape],?_⟩
  apply card3 _ (0) (a) (t+a)
  intro y hy
  obtain ⟨e,n⟩ := mem_filter.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp e
  simp only [shape,mem_insert,mem_singleton] at m n ⊢
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact (ne rfl).elim |
      (rcases n with n|n|n|n|n|n|n <;> exact (bad (by linarith)).elim)

set_option maxHeartbeats 6000000 in
theorem forced6 {a : ℝ} (ha : 0 < a) (la : a < t-a) (bad : t ≠ 3*a) :
    (2*t) ∈ demand (shape t a a) (shape t a a) (shape t a a) (t+2*t) t := by
  refine mem_filter.mpr ⟨by simp [shape],?_⟩
  apply card3 _ (0) (a) (t-a)
  intro y hy
  obtain ⟨e,n⟩ := mem_filter.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp e
  simp only [shape,mem_insert,mem_singleton] at m n ⊢
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      exact (ne rfl).elim |
      (rcases n with n|n|n|n|n|n|n <;> exact (bad (by linarith)).elim)

theorem pitch {a : ℝ} (ha : 0 < a) (la : a < t-a)
    (demand_le : (demand (shape t a a) (shape t a a) (shape t a a) (t+2*t) t).card ≤ 4) :
    t = 3*a := by
  by_contra bad
  let F : Finset ℝ := {0,a,t-a,2*t-a,2*t}
  have sub : F ⊆ demand (shape t a a) (shape t a a) (shape t a a) (t+2*t) t := by
    intro r hr
    simp only [F,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact forced0 ha la bad
    · exact forced1 ha la bad
    · exact forced2 ha la bad
    · exact forced5 ha la bad
    exact forced6 ha la bad
  have n : F.card = 5 := by
    unfold F
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
      card_insert_of_notMem,card_singleton]
    all_goals simp only [mem_insert,mem_singleton,not_or]
    all_goals repeat' first | constructor | exact ne_of_lt (by linarith)
  have w := (card_le_card sub).trans demand_le
  omega

def slots (a : ℝ) : Finset ℝ := {0,a,2*a,3*a,4*a,5*a,6*a}

theorem classify (h : Thick R S T (t+d)) (x : Ends R d) (y : Ends S d) (z : Ends T d)
    (use : ∀ i ∈ S, (demand R S T (t+d) i).card ≤ 4) :
    ∃ a, 0 < a ∧ R = slots a ∧ S = slots a ∧ T = slots a := by
  obtain ⟨rfl,rfl⟩ := same_sets h x y z
  obtain rfl := centred h x
  obtain ⟨a,b,ha,la,hb,lb,e⟩ := describe h x
  have u := use t (split_at_median h x x).middle
  have h0 := h.rs
  rw [e] at h0 u
  obtain rfl := symmetric ha la hb lb h0
  obtain rfl := pitch ha la u
  refine ⟨a,ha,?_⟩
  rw [e,shape,slots,show 3*a-a=2*a by ring,show 3*a+a=4*a by ring,
    show 2*(3*a)-a=5*a by ring,show 2*(3*a)=6*a by ring]
  exact ⟨rfl,rfl,rfl⟩


abbrev I := Fin 7

structure Weave (H : Type) [Fintype H] (k : ℝ) where
  size : Fintype.card H = 4
  X : I → ℝ
  Y : I → ℝ
  Z : I → ℝ
  P : H → Equiv.Perm I
  Q : H → Equiv.Perm I
  xi : Injective X
  yi : Injective Y
  zi : Injective Z
  add : ∀ h i, X i + Y (P h i) + Z (Q h i) = k
  apart : ∀ i, Injective fun h => P h i

end
noncomputable section
namespace Weave
variable {k : ℝ}
variable {H : Type} [Fintype H] (w : Weave H k)

def turn : Weave H k where
  size := w.size
  X := w.Y
  Y := w.Z
  Z := w.X
  P h := (w.P h).symm.trans (w.Q h)
  Q h := (w.P h).symm
  xi := w.yi
  yi := w.zi
  zi := w.xi
  add := by
    intro h i
    have e := w.add h ((w.P h).symm i)
    rw [(w.P h).apply_symm_apply] at e
    simp only [Equiv.trans_apply]
    linarith
  apart := by
    intro i h g eq
    have a := w.add h ((w.P h).symm i)
    have b := w.add g ((w.P g).symm i)
    rw [(w.P h).apply_symm_apply] at a
    rw [(w.P g).apply_symm_apply] at b
    change w.Q h ((w.P h).symm i) = w.Q g ((w.P g).symm i) at eq
    rw [eq] at a
    have t : (w.P h).symm i = (w.P g).symm i := w.xi (by linarith)
    apply w.apart ((w.P h).symm i)
    change w.P h ((w.P h).symm i) = w.P g ((w.P h).symm i)
    rw [(w.P h).apply_symm_apply,t,(w.P g).apply_symm_apply]

def R := univ.image w.X
def S := univ.image w.Y
def T := univ.image w.Z

theorem partners (i : I) (U : Finset ℝ) (use : ∀ h, w.Y (w.P h i) ∈ U) :
    4 ≤ (mates U w.T k (w.X i)).card := by
  let F := fun h => w.Y (w.P h i)
  have inj : Injective F := w.yi.comp (w.apart i)
  have sub : univ.image F ⊆ mates U w.T k (w.X i) := by
    intro r hr
    obtain ⟨h,_,rfl⟩ := mem_image.mp hr
    exact mem_filter.mpr ⟨use h,mem_image.mpr ⟨w.Q h i,mem_univ _,by
      change w.Z (w.Q h i) = k - w.X i - w.Y (w.P h i)
      linarith [w.add h i]⟩⟩
  have n := card_le_card sub
  rwa [card_image_of_injective _ inj,card_univ,w.size] at n

theorem enough : hit w.R w.S w.T k := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact w.partners i _ fun h => mem_image_of_mem _ (mem_univ _)

theorem regular : Thick w.R w.S w.T k := by
  refine ⟨by rw [R,card_image_of_injective _ w.xi,card_univ,Fintype.card_fin],
    by rw [S,card_image_of_injective _ w.yi,card_univ,Fintype.card_fin],by rw [T,card_image_of_injective _ w.zi,card_univ,Fintype.card_fin],
    ?_,w.enough,w.turn.enough,w.turn.turn.enough⟩
  obtain ⟨h⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H by rw [w.size];decide)
  have e : (∑ i, (w.X i + w.Y (w.P h i) + w.Z (w.Q h i))) = ∑ _i : I, k :=
    sum_congr rfl fun i _ => w.add h i
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (w.P h) w.Y,Equiv.sum_comp (w.Q h) w.Z,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  unfold R S T
  rw [sum_image w.xi.injOn,sum_image w.yi.injOn,sum_image w.zi.injOn]
  simpa only [id_eq,Nat.cast_ofNat] using e

theorem capacity (r : ℝ) (hr : r ∈ w.S) : (demand w.R w.S w.T k r).card ≤ 4 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  let A := univ.image fun h => w.X ((w.P h).symm j)
  have sub : demand w.R w.S w.T k (w.Y j) ⊆ A := by
    intro x hx
    obtain ⟨mem,low⟩ := mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    by_contra bad
    have all (h : H) : w.Y (w.P h i) ∈ w.S.erase (w.Y j) := by
      refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_univ _)⟩
      intro e
      exact bad (mem_image.mpr ⟨h,mem_univ _,by
        rw [← w.yi e,(w.P h).symm_apply_apply]⟩)
    have many := w.partners i _ all
    omega
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_univ,w.size]))

theorem ordered_ends (A : I → ℝ) :
    ∃ m d, Ends (univ.image fun i => A i - m) d := by
  obtain ⟨i,_,lo⟩ := exists_min_image univ A univ_nonempty
  obtain ⟨j,_,hi⟩ := exists_max_image univ A univ_nonempty
  refine ⟨A i,A j-A i,mem_image.mpr ⟨i,mem_univ _,sub_self _⟩,
    mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
  intro a ha
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  exact ⟨sub_nonneg.mpr (lo r (mem_univ _)),by linarith [hi r (mem_univ _)]⟩

def shift (a b c : ℝ) : Weave H (k-a-b-c) where
  size := w.size
  X i := w.X i - a
  Y i := w.Y i - b
  Z i := w.Z i - c
  P := w.P
  Q := w.Q
  xi := fun _ _ e => w.xi (sub_left_inj.mp e)
  yi := fun _ _ e => w.yi (sub_left_inj.mp e)
  zi := fun _ _ e => w.zi (sub_left_inj.mp e)
  add := fun h i => by linarith [w.add h i]
  apart := w.apart

theorem affine_slots : ∃ a b c step, 0 < step ∧
    (univ.image fun i => w.X i - a) = slots step ∧
    (univ.image fun i => w.Y i - b) = slots step ∧
    (univ.image fun i => w.Z i - c) = slots step := by
  obtain ⟨a,x,hx⟩ := ordered_ends w.X
  obtain ⟨b,y,hy⟩ := ordered_ends w.Y
  obtain ⟨c,z,hz⟩ := ordered_ends w.Z
  let V := w.shift a b c
  obtain ⟨ex,ey⟩ := same_width V.regular hx hy hz
  subst y z
  have h : Thick V.R V.S V.T ((k-a-b-c-x)+x) := by rw [sub_add_cancel]; exact V.regular
  have use : ∀ i ∈ V.S, (demand V.R V.S V.T ((k-a-b-c-x)+x) i).card ≤ 4 := by
    rw [sub_add_cancel]
    exact V.capacity
  obtain ⟨step,positive,one,two,three⟩ := classify h hx hy hz use
  exact ⟨a,b,c,step,positive,one,two,three⟩

end Weave

theorem member_slots {x a : ℝ} : x ∈ slots a ↔ ∃ i : I, x = (i.val : ℝ)*a := by
  simp only [slots,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨3,by norm_num⟩
    · exact ⟨4,by norm_num⟩
    · exact ⟨5,by norm_num⟩
    exact ⟨6,by norm_num⟩
  rintro ⟨i,rfl⟩
  fin_cases i <;> norm_num

theorem reflected {x a : ℝ} (h : x ∈ slots a) : 6*a-x ∈ slots a := by
  obtain ⟨i,rfl⟩ := member_slots.mp h
  apply member_slots.mpr
  refine ⟨⟨6-i.val,by omega⟩,?_⟩
  change _ = ((6-i.val : ℕ):ℝ)*a
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

def stripe (A : Finset ℝ) (r u : ℝ) : Prop :=
  ∀ x, x ∈ A ↔ ∃ i : I, x = r*((i.val:ℝ)-u)

theorem stripe_left (X : I → ℝ) {a r : ℝ} (nz : r ≠ 0)
    (eq : (univ.image fun i => X i - a) = slots r) :
    stripe (univ.image X) r (-a/r) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,h⟩ := member_slots.mp (show X i-a ∈ slots r by
      rw [← eq];exact mem_image_of_mem _ (mem_univ i))
    refine ⟨j,?_⟩
    rw [mul_sub,mul_div_cancel₀ _ nz]
    linarith
  rintro ⟨i,rfl⟩
  have h : r*((i.val:ℝ) - -a/r) - a ∈ slots r := by
    apply member_slots.mpr
    refine ⟨i,?_⟩
    rw [mul_sub,mul_div_cancel₀ _ nz]
    ring
  rw [← eq] at h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  exact mem_image.mpr ⟨j,mem_univ _,sub_left_inj.mp e⟩

theorem stripe_right (Y : I → ℝ) {b r : ℝ} (nz : r ≠ 0)
    (eq : (univ.image fun i => -Y i - b) = slots r) :
    stripe (univ.image Y) r ((6*r+b)/r) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have h : -Y i-b ∈ slots r := by rw [← eq]; exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,t⟩ := member_slots.mp (reflected h)
    refine ⟨j,?_⟩
    rw [mul_sub,mul_div_cancel₀ _ nz]
    linarith
  rintro ⟨i,rfl⟩
  have h : 6*r-((i.val:ℝ)*r) ∈ slots r := reflected (member_slots.mpr ⟨i,rfl⟩)
  rw [← eq] at h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  refine mem_image.mpr ⟨j,mem_univ _,?_⟩
  rw [mul_sub,mul_div_cancel₀ _ nz]
  linarith

end
end AwayFour
end
-- === END W30AwayWeave.lean ===

-- === BEGIN W30AwayLightCancel.lean ===
section
namespace AwayRoute

abbrev Axis := Fin 3
abbrev Edge := U × Cell × Cell × Axis × Axis

def project (c : Cell) (a : Axis) : Nat :=
  if a.val == 0 then c.1 else if a.val == 1 then c.2.1 + 7 else c.2.2.1 + 14

def left (e : Edge) : List Nat :=
  [project e.2.1 e.2.2.2.1, project e.2.2.1 e.2.2.2.2]
def right (e : Edge) : List Nat :=
  [project e.2.2.1 e.2.2.2.1, project e.2.1 e.2.2.2.2]

def allowed (l : Plan) (e : Edge) :=
  l.any fun p => e.1 == p.1 && p.2.contains e.2.1 && p.2.contains e.2.2.1

def perm : List Nat → List Nat → Bool
  | [], y => y.isEmpty
  | i::x, y => y.contains i && perm x (y.erase i)

theorem perm_ok {x y : List Nat} (p : perm x y = true) : List.Perm x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .nil
    | cons i y => simp [perm] at p
  | cons i x ih =>
    rw [perm,Bool.and_eq_true] at p
    have m := List.contains_iff_mem.mp p.1
    exact (List.Perm.cons i (ih p.2)).trans (List.perm_cons_erase m).symm

def checked (l : Plan) (a b n : Nat) (r : List Edge) :=
  (r.all (allowed l)) &&
    perm (List.replicate n a ++ r.flatMap left) (List.replicate n b ++ r.flatMap right)

def diff (a b : Nat) : Prop := a < 14 ∧ b < 14 ∧ a / 7 = b / 7 ∧ a ≠ b

variable {V : Type} {ray : U → Cell → Prop}

def power (act : Nat → V → V) (a n : Nat) (v : V) :=
  (List.replicate n a).foldr act v

structure Frame (ray : U → Cell → Prop) (V : Type) where
  act : Nat → V → V
  seed : V
  swap : ∀ i j v, act i (act j v) = act j (act i v)
  transport : ∀ e : Edge, ray e.1 e.2.1 → ray e.1 e.2.2.1 → ∀ v,
      (left e).foldr act v = (right e).foldr act v
  separate : ∀ a b n, diff a b → n = 1 ∨ n = 7 →
    ∀ v, power act a n v ≠ power act b n v
  square : ∀ a b c, diff a b → diff a c → diff b c →
    ∀ v w, power act a 2 v = power act b 2 v → power act a 2 w ≠ power act c 2 w

variable (G : Frame ray V)

theorem commute {x y : List Nat} (p : List.Perm x y) (v : V) :
    x.foldr G.act v = y.foldr G.act v := by
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (G.act i) ih
  | swap i j l => exact G.swap j i _
  | trans _ _ h k => exact h.trans k

theorem move {l : Plan} (w : witness ray l) (r : List Edge)
    (h : r.all (allowed l) = true) (v : V) :
    (r.flatMap left).foldr G.act v = (r.flatMap right).foldr G.act v := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨p,m,q⟩ := List.any_eq_true.mp h.1
    rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at q
    have s : ray e.1 e.2.1 := q.1.1.symm ▸ w p m _ (List.contains_iff_mem.mp q.1.2)
    have t : ray e.1 e.2.2.1 := q.1.1.symm ▸ w p m _ (List.contains_iff_mem.mp q.2)
    rw [List.flatMap_cons,List.flatMap_cons,List.foldr_append,List.foldr_append,
        ih h.2,G.transport e s t]

theorem identity {l : Plan} (w : witness ray l) (a b n : Nat) (r : List Edge)
    (h : checked l a b n r = true) :
    ∃ v, power G.act a n v = power G.act b n v := by
  rw [checked,Bool.and_eq_true] at h
  have m := commute G (perm_ok h.2) G.seed
  rw [List.foldr_append,List.foldr_append,move G w r h.1] at m
  exact ⟨_,m⟩

include G in
theorem bad {l : Plan} (w : witness ray l) (a b n : Nat) (r : List Edge)
    (ab : diff a b) (odd : n = 1 ∨ n = 7) (h : checked l a b n r = true) : False := by
  obtain ⟨v,hv⟩ := identity G w a b n r h
  exact G.separate a b n ab odd v hv

include G in
theorem bad2 {l : Plan} (w : witness ray l) (a b c : Nat) (r s : List Edge)
    (ab : diff a b) (ac : diff a c) (bc : diff b c)
    (h : checked l a b 2 r = true) (k : checked l a c 2 s = true) : False := by
  obtain ⟨v,hv⟩ := identity G w a b 2 r h
  obtain ⟨u,hu⟩ := identity G w a c 2 s k
  exact G.square a b c ab ac bc v u hv hu

end AwayRoute
end
-- === END W30AwayLightCancel.lean ===

-- === BEGIN W30AwayLightCycle0.lean ===
section
namespace AwayRoute.Cycle0
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def multi : Bag := [(0,0,2,3),(0,4,6,48),(1,0,1,20),(1,5,6,10),(2,0,0,40),(2,6,6,5),(3,2,2,52),(3,4,4,11),(4,1,1,42),(4,5,5,21),(6,3,0,7),(6,6,3,56)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def single : Bag := [(0,1,4,4),(0,2,5,8),(1,1,3,1),(1,3,5,32),(2,2,3,2),(2,3,4,16),(5,1,0,16),(5,2,1,1),(5,3,2,8),(5,4,3,4),(5,5,4,32),(5,6,5,2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def optionsTable : U → List Bag
  | 0 => [[(2,3,4,16),(5,4,3,4),(4,1,1,42)],[(3,2,2,52),(4,1,1,42)],[(5,6,5,2),(2,0,0,40),(3,2,2,52)],[(0,1,4,4),(1,5,6,10),(6,6,3,56)],[(1,5,6,10),(3,2,2,52)],[(5,3,2,8),(2,2,3,2),(0,4,6,48),(1,0,1,20)]]
  | 1 => [[(0,1,4,4),(5,2,1,1),(6,6,3,56)],[(4,5,5,21),(6,6,3,56)],[(2,0,0,40),(4,5,5,21)],[(1,1,3,1),(2,0,0,40),(3,2,2,52)],[(5,5,4,32),(0,2,5,8),(1,0,1,20),(2,6,6,5)],[(5,3,2,8),(0,4,6,48),(4,5,5,21)]]
  | 2 => [[(1,3,5,32),(5,1,0,16),(3,4,4,11)],[(3,4,4,11),(6,6,3,56)],[(5,2,1,1),(1,5,6,10),(6,6,3,56)],[(5,6,5,2),(1,1,3,1),(0,4,6,48),(2,0,0,40)],[(0,0,2,3),(6,6,3,56)],[(2,3,4,16),(0,0,2,3),(4,1,1,42)]]
  | 3 => [[(5,6,5,2),(1,1,3,1),(3,2,2,52)],[(3,2,2,52),(6,3,0,7)],[(5,5,4,32),(1,0,1,20),(6,3,0,7)],[(0,4,6,48),(6,3,0,7)],[(2,2,3,2),(0,4,6,48),(4,5,5,21)],[(1,3,5,32),(5,1,0,16),(0,0,2,3),(2,6,6,5)]]
  | 4 => [[(5,5,4,32),(0,2,5,8),(6,3,0,7)],[(4,1,1,42),(6,3,0,7)],[(2,6,6,5),(4,1,1,42)],[(1,3,5,32),(2,6,6,5),(3,4,4,11)],[(0,1,4,4),(5,2,1,1),(1,5,6,10),(2,0,0,40)],[(5,4,3,4),(0,0,2,3),(4,1,1,42)]]
  | 5 => [[(5,3,2,8),(2,2,3,2),(4,5,5,21)],[(3,4,4,11),(4,5,5,21)],[(5,1,0,16),(2,6,6,5),(3,4,4,11)],[(0,2,5,8),(1,0,1,20),(6,3,0,7)],[(1,0,1,20),(3,4,4,11)],[(2,3,4,16),(5,4,3,4),(0,0,2,3),(1,5,6,10)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted0 : options multi single 0 = optionsTable 0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted1 : options multi single 1 = optionsTable 1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted2 : options multi single 2 = optionsTable 2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted3 : options multi single 3 = optionsTable 3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted4 : options multi single 4 = optionsTable 4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted5 : options multi single 5 = optionsTable 5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem rows : ∀ i, options multi single i = optionsTable i
  | 0 => opted0
  | 1 => opted1
  | 2 => opted2
  | 3 => opted3
  | 4 => opted4
  | 5 => opted5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table0 : Plan := [(0,[(5,3,2,8),(2,2,3,2),(0,4,6,48),(1,0,1,20)]),(1,[(1,1,3,1),(2,0,0,40),(3,2,2,52)]),(2,[(5,2,1,1),(1,5,6,10),(6,6,3,56)]),(3,[(1,3,5,32),(5,1,0,16),(0,0,2,3),(2,6,6,5)]),(4,[(4,1,1,42),(6,3,0,7)]),(5,[(3,4,4,11),(4,5,5,21)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table1 : Plan := [(0,[(3,2,2,52),(4,1,1,42)]),(1,[(5,5,4,32),(0,2,5,8),(1,0,1,20),(2,6,6,5)]),(2,[(0,0,2,3),(6,6,3,56)]),(3,[(0,4,6,48),(6,3,0,7)]),(4,[(0,1,4,4),(5,2,1,1),(1,5,6,10),(2,0,0,40)]),(5,[(3,4,4,11),(4,5,5,21)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table2 : Plan := [(0,[(0,1,4,4),(1,5,6,10),(6,6,3,56)]),(1,[(5,5,4,32),(0,2,5,8),(1,0,1,20),(2,6,6,5)]),(2,[(5,6,5,2),(1,1,3,1),(0,4,6,48),(2,0,0,40)]),(3,[(3,2,2,52),(6,3,0,7)]),(4,[(5,4,3,4),(0,0,2,3),(4,1,1,42)]),(5,[(3,4,4,11),(4,5,5,21)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table3 : Plan := [(0,[(5,6,5,2),(2,0,0,40),(3,2,2,52)]),(1,[(5,5,4,32),(0,2,5,8),(1,0,1,20),(2,6,6,5)]),(2,[(5,2,1,1),(1,5,6,10),(6,6,3,56)]),(3,[(0,4,6,48),(6,3,0,7)]),(4,[(5,4,3,4),(0,0,2,3),(4,1,1,42)]),(5,[(3,4,4,11),(4,5,5,21)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table4 : Plan := [(0,[(5,3,2,8),(2,2,3,2),(0,4,6,48),(1,0,1,20)]),(1,[(4,5,5,21),(6,6,3,56)]),(2,[(2,3,4,16),(0,0,2,3),(4,1,1,42)]),(3,[(3,2,2,52),(6,3,0,7)]),(4,[(0,1,4,4),(5,2,1,1),(1,5,6,10),(2,0,0,40)]),(5,[(5,1,0,16),(2,6,6,5),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table5 : Plan := [(0,[(3,2,2,52),(4,1,1,42)]),(1,[(5,3,2,8),(0,4,6,48),(4,5,5,21)]),(2,[(0,0,2,3),(6,6,3,56)]),(3,[(5,5,4,32),(1,0,1,20),(6,3,0,7)]),(4,[(0,1,4,4),(5,2,1,1),(1,5,6,10),(2,0,0,40)]),(5,[(5,1,0,16),(2,6,6,5),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table6 : Plan := [(0,[(5,3,2,8),(2,2,3,2),(0,4,6,48),(1,0,1,20)]),(1,[(2,0,0,40),(4,5,5,21)]),(2,[(5,2,1,1),(1,5,6,10),(6,6,3,56)]),(3,[(3,2,2,52),(6,3,0,7)]),(4,[(5,4,3,4),(0,0,2,3),(4,1,1,42)]),(5,[(5,1,0,16),(2,6,6,5),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table7 : Plan := [(0,[(5,6,5,2),(2,0,0,40),(3,2,2,52)]),(1,[(5,3,2,8),(0,4,6,48),(4,5,5,21)]),(2,[(5,2,1,1),(1,5,6,10),(6,6,3,56)]),(3,[(5,5,4,32),(1,0,1,20),(6,3,0,7)]),(4,[(5,4,3,4),(0,0,2,3),(4,1,1,42)]),(5,[(5,1,0,16),(2,6,6,5),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table8 : Plan := [(0,[(1,5,6,10),(3,2,2,52)]),(1,[(4,5,5,21),(6,6,3,56)]),(2,[(5,6,5,2),(1,1,3,1),(0,4,6,48),(2,0,0,40)]),(3,[(5,5,4,32),(1,0,1,20),(6,3,0,7)]),(4,[(5,4,3,4),(0,0,2,3),(4,1,1,42)]),(5,[(5,1,0,16),(2,6,6,5),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table9 : Plan := [(0,[(0,1,4,4),(1,5,6,10),(6,6,3,56)]),(1,[(1,1,3,1),(2,0,0,40),(3,2,2,52)]),(2,[(2,3,4,16),(0,0,2,3),(4,1,1,42)]),(3,[(2,2,3,2),(0,4,6,48),(4,5,5,21)]),(4,[(1,3,5,32),(2,6,6,5),(3,4,4,11)]),(5,[(0,2,5,8),(1,0,1,20),(6,3,0,7)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table10 : Plan := [(0,[(3,2,2,52),(4,1,1,42)]),(1,[(5,3,2,8),(0,4,6,48),(4,5,5,21)]),(2,[(3,4,4,11),(6,6,3,56)]),(3,[(1,3,5,32),(5,1,0,16),(0,0,2,3),(2,6,6,5)]),(4,[(0,1,4,4),(5,2,1,1),(1,5,6,10),(2,0,0,40)]),(5,[(0,2,5,8),(1,0,1,20),(6,3,0,7)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table11 : Plan := [(0,[(5,6,5,2),(2,0,0,40),(3,2,2,52)]),(1,[(5,3,2,8),(0,4,6,48),(4,5,5,21)]),(2,[(5,2,1,1),(1,5,6,10),(6,6,3,56)]),(3,[(1,3,5,32),(5,1,0,16),(0,0,2,3),(2,6,6,5)]),(4,[(4,1,1,42),(6,3,0,7)]),(5,[(1,0,1,20),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table12 : Plan := [(0,[(1,5,6,10),(3,2,2,52)]),(1,[(4,5,5,21),(6,6,3,56)]),(2,[(5,6,5,2),(1,1,3,1),(0,4,6,48),(2,0,0,40)]),(3,[(1,3,5,32),(5,1,0,16),(0,0,2,3),(2,6,6,5)]),(4,[(4,1,1,42),(6,3,0,7)]),(5,[(1,0,1,20),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table13 : Plan := [(0,[(1,5,6,10),(3,2,2,52)]),(1,[(2,0,0,40),(4,5,5,21)]),(2,[(0,0,2,3),(6,6,3,56)]),(3,[(0,4,6,48),(6,3,0,7)]),(4,[(2,6,6,5),(4,1,1,42)]),(5,[(1,0,1,20),(3,4,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table14 : Plan := [(0,[(5,6,5,2),(2,0,0,40),(3,2,2,52)]),(1,[(5,5,4,32),(0,2,5,8),(1,0,1,20),(2,6,6,5)]),(2,[(3,4,4,11),(6,6,3,56)]),(3,[(2,2,3,2),(0,4,6,48),(4,5,5,21)]),(4,[(4,1,1,42),(6,3,0,7)]),(5,[(2,3,4,16),(5,4,3,4),(0,0,2,3),(1,5,6,10)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table15 : Plan := [(0,[(5,3,2,8),(2,2,3,2),(0,4,6,48),(1,0,1,20)]),(1,[(2,0,0,40),(4,5,5,21)]),(2,[(3,4,4,11),(6,6,3,56)]),(3,[(3,2,2,52),(6,3,0,7)]),(4,[(2,6,6,5),(4,1,1,42)]),(5,[(2,3,4,16),(5,4,3,4),(0,0,2,3),(1,5,6,10)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table16 : Plan := [(0,[(5,6,5,2),(2,0,0,40),(3,2,2,52)]),(1,[(5,3,2,8),(0,4,6,48),(4,5,5,21)]),(2,[(3,4,4,11),(6,6,3,56)]),(3,[(5,5,4,32),(1,0,1,20),(6,3,0,7)]),(4,[(2,6,6,5),(4,1,1,42)]),(5,[(2,3,4,16),(5,4,3,4),(0,0,2,3),(1,5,6,10)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table17 : Plan := [(0,[(3,2,2,52),(4,1,1,42)]),(1,[(4,5,5,21),(6,6,3,56)]),(2,[(5,6,5,2),(1,1,3,1),(0,4,6,48),(2,0,0,40)]),(3,[(5,5,4,32),(1,0,1,20),(6,3,0,7)]),(4,[(1,3,5,32),(2,6,6,5),(3,4,4,11)]),(5,[(2,3,4,16),(5,4,3,4),(0,0,2,3),(1,5,6,10)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def plans : List Plan := [table0,table1,table2,table3,table4,table5,table6,table7,table8,table9,table10,table11,table12,table13,table14,table15,table16,table17]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem completeness : lists multi optionsTable = plans := by
  apply eq_of_beq
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem scheme {ray : U → Cell → Prop} (law : Incidence multi single ray) :
    ∃ l ∈ plans, witness ray l := by
  rw [← completeness]
  exact choices law optionsTable rows

end AwayRoute.Cycle0
end
-- === END W30AwayLightCycle0.lean ===

-- === BEGIN W30AwayLightCycle1.lean ===
section
namespace AwayRoute.Cycle1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def multi : Bag := [(0,1,5,6),(0,4,6,56),(1,3,4,52),(2,6,6,7),(3,1,2,48),(3,5,4,11),(4,0,0,38),(4,1,1,9),(5,2,1,36),(5,3,2,3),(5,6,5,24),(6,2,0,25)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def single : Bag := [(0,0,3,1),(1,0,2,8),(1,2,3,2),(1,4,5,1),(2,0,1,16),(2,3,3,8),(2,5,5,32),(3,4,3,4),(4,5,3,16),(6,4,1,2),(6,5,2,4),(6,6,3,32)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def optionsTable : U → List Bag
  | 0 => [[(4,0,0,38),(5,6,5,24)],[(2,3,3,8),(3,1,2,48),(4,0,0,38)],[(6,4,1,2),(1,3,4,52),(5,6,5,24)],[(6,5,2,4),(1,2,3,2),(0,4,6,56)],[(0,4,6,56),(4,0,0,38)],[(4,5,3,16),(1,0,2,8),(0,1,5,6),(5,2,1,36)]]
  | 1 => [[(2,5,5,32),(3,4,3,4),(6,2,0,25)],[(2,3,3,8),(1,4,5,1),(3,1,2,48),(5,2,1,36)],[(1,3,4,52),(6,2,0,25)],[(0,0,3,1),(1,3,4,52),(5,6,5,24)],[(1,3,4,52),(4,1,1,9)],[(6,5,2,4),(0,4,6,56),(4,1,1,9)]]
  | 2 => [[(2,5,5,32),(5,3,2,3),(6,2,0,25)],[(6,6,3,32),(2,0,1,16),(3,5,4,11)],[(6,4,1,2),(0,0,3,1),(3,1,2,48),(5,6,5,24)],[(0,4,6,56),(5,3,2,3)],[(1,2,3,2),(0,4,6,56),(4,1,1,9)],[(0,4,6,56),(3,5,4,11)]]
  | 3 => [[(1,4,5,1),(3,1,2,48),(4,0,0,38)],[(4,5,3,16),(2,6,6,7),(5,2,1,36)],[(2,6,6,7),(3,1,2,48)],[(6,4,1,2),(0,0,3,1),(1,3,4,52)],[(1,3,4,52),(2,6,6,7)],[(6,6,3,32),(2,0,1,16),(0,1,5,6),(5,3,2,3)]]
  | 4 => [[(2,5,5,32),(3,4,3,4),(4,1,1,9),(5,3,2,3)],[(2,3,3,8),(1,4,5,1),(4,0,0,38)],[(3,5,4,11),(5,2,1,36)],[(3,5,4,11),(4,0,0,38)],[(1,0,2,8),(2,6,6,7),(5,2,1,36)],[(6,6,3,32),(0,1,5,6),(3,5,4,11)]]
  | 5 => [[(3,4,3,4),(5,3,2,3),(6,2,0,25)],[(6,5,2,4),(1,2,3,2),(4,1,1,9),(5,6,5,24)],[(4,5,3,16),(1,0,2,8),(2,6,6,7)],[(2,6,6,7),(6,2,0,25)],[(0,1,5,6),(6,2,0,25)],[(2,0,1,16),(0,1,5,6),(3,5,4,11)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted0 : options multi single 0 = optionsTable 0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted1 : options multi single 1 = optionsTable 1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted2 : options multi single 2 = optionsTable 2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted3 : options multi single 3 = optionsTable 3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted4 : options multi single 4 = optionsTable 4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem opted5 : options multi single 5 = optionsTable 5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem rows : ∀ i, options multi single i = optionsTable i
  | 0 => opted0
  | 1 => opted1
  | 2 => opted2
  | 3 => opted3
  | 4 => opted4
  | 5 => opted5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table0 : Plan := [(0,[(4,5,3,16),(1,0,2,8),(0,1,5,6),(5,2,1,36)]),(1,[(0,0,3,1),(1,3,4,52),(5,6,5,24)]),(2,[(1,2,3,2),(0,4,6,56),(4,1,1,9)]),(3,[(2,6,6,7),(3,1,2,48)]),(4,[(3,5,4,11),(4,0,0,38)]),(5,[(3,4,3,4),(5,3,2,3),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table1 : Plan := [(0,[(4,5,3,16),(1,0,2,8),(0,1,5,6),(5,2,1,36)]),(1,[(6,5,2,4),(0,4,6,56),(4,1,1,9)]),(2,[(6,4,1,2),(0,0,3,1),(3,1,2,48),(5,6,5,24)]),(3,[(1,3,4,52),(2,6,6,7)]),(4,[(3,5,4,11),(4,0,0,38)]),(5,[(3,4,3,4),(5,3,2,3),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table2 : Plan := [(0,[(0,4,6,56),(4,0,0,38)]),(1,[(1,3,4,52),(4,1,1,9)]),(2,[(6,4,1,2),(0,0,3,1),(3,1,2,48),(5,6,5,24)]),(3,[(4,5,3,16),(2,6,6,7),(5,2,1,36)]),(4,[(6,6,3,32),(0,1,5,6),(3,5,4,11)]),(5,[(3,4,3,4),(5,3,2,3),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table3 : Plan := [(0,[(2,3,3,8),(3,1,2,48),(4,0,0,38)]),(1,[(0,0,3,1),(1,3,4,52),(5,6,5,24)]),(2,[(1,2,3,2),(0,4,6,56),(4,1,1,9)]),(3,[(4,5,3,16),(2,6,6,7),(5,2,1,36)]),(4,[(6,6,3,32),(0,1,5,6),(3,5,4,11)]),(5,[(3,4,3,4),(5,3,2,3),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table4 : Plan := [(0,[(4,0,0,38),(5,6,5,24)]),(1,[(2,3,3,8),(1,4,5,1),(3,1,2,48),(5,2,1,36)]),(2,[(1,2,3,2),(0,4,6,56),(4,1,1,9)]),(3,[(1,3,4,52),(2,6,6,7)]),(4,[(6,6,3,32),(0,1,5,6),(3,5,4,11)]),(5,[(3,4,3,4),(5,3,2,3),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table5 : Plan := [(0,[(4,5,3,16),(1,0,2,8),(0,1,5,6),(5,2,1,36)]),(1,[(1,3,4,52),(6,2,0,25)]),(2,[(0,4,6,56),(5,3,2,3)]),(3,[(2,6,6,7),(3,1,2,48)]),(4,[(3,5,4,11),(4,0,0,38)]),(5,[(6,5,2,4),(1,2,3,2),(4,1,1,9),(5,6,5,24)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table6 : Plan := [(0,[(2,3,3,8),(3,1,2,48),(4,0,0,38)]),(1,[(1,3,4,52),(6,2,0,25)]),(2,[(0,4,6,56),(3,5,4,11)]),(3,[(6,6,3,32),(2,0,1,16),(0,1,5,6),(5,3,2,3)]),(4,[(1,0,2,8),(2,6,6,7),(5,2,1,36)]),(5,[(6,5,2,4),(1,2,3,2),(4,1,1,9),(5,6,5,24)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table7 : Plan := [(0,[(2,3,3,8),(3,1,2,48),(4,0,0,38)]),(1,[(1,3,4,52),(6,2,0,25)]),(2,[(0,4,6,56),(5,3,2,3)]),(3,[(4,5,3,16),(2,6,6,7),(5,2,1,36)]),(4,[(6,6,3,32),(0,1,5,6),(3,5,4,11)]),(5,[(6,5,2,4),(1,2,3,2),(4,1,1,9),(5,6,5,24)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table8 : Plan := [(0,[(0,4,6,56),(4,0,0,38)]),(1,[(2,3,3,8),(1,4,5,1),(3,1,2,48),(5,2,1,36)]),(2,[(2,5,5,32),(5,3,2,3),(6,2,0,25)]),(3,[(1,3,4,52),(2,6,6,7)]),(4,[(6,6,3,32),(0,1,5,6),(3,5,4,11)]),(5,[(6,5,2,4),(1,2,3,2),(4,1,1,9),(5,6,5,24)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table9 : Plan := [(0,[(4,5,3,16),(1,0,2,8),(0,1,5,6),(5,2,1,36)]),(1,[(0,0,3,1),(1,3,4,52),(5,6,5,24)]),(2,[(0,4,6,56),(3,5,4,11)]),(3,[(1,4,5,1),(3,1,2,48),(4,0,0,38)]),(4,[(2,5,5,32),(3,4,3,4),(4,1,1,9),(5,3,2,3)]),(5,[(2,6,6,7),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table10 : Plan := [(0,[(0,4,6,56),(4,0,0,38)]),(1,[(1,3,4,52),(4,1,1,9)]),(2,[(6,4,1,2),(0,0,3,1),(3,1,2,48),(5,6,5,24)]),(3,[(6,6,3,32),(2,0,1,16),(0,1,5,6),(5,3,2,3)]),(4,[(3,5,4,11),(5,2,1,36)]),(5,[(2,6,6,7),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table11 : Plan := [(0,[(2,3,3,8),(3,1,2,48),(4,0,0,38)]),(1,[(0,0,3,1),(1,3,4,52),(5,6,5,24)]),(2,[(1,2,3,2),(0,4,6,56),(4,1,1,9)]),(3,[(6,6,3,32),(2,0,1,16),(0,1,5,6),(5,3,2,3)]),(4,[(3,5,4,11),(5,2,1,36)]),(5,[(2,6,6,7),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table12 : Plan := [(0,[(6,4,1,2),(1,3,4,52),(5,6,5,24)]),(1,[(2,3,3,8),(1,4,5,1),(3,1,2,48),(5,2,1,36)]),(2,[(1,2,3,2),(0,4,6,56),(4,1,1,9)]),(3,[(6,6,3,32),(2,0,1,16),(0,1,5,6),(5,3,2,3)]),(4,[(3,5,4,11),(4,0,0,38)]),(5,[(2,6,6,7),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table13 : Plan := [(0,[(2,3,3,8),(3,1,2,48),(4,0,0,38)]),(1,[(0,0,3,1),(1,3,4,52),(5,6,5,24)]),(2,[(0,4,6,56),(3,5,4,11)]),(3,[(4,5,3,16),(2,6,6,7),(5,2,1,36)]),(4,[(2,5,5,32),(3,4,3,4),(4,1,1,9),(5,3,2,3)]),(5,[(0,1,5,6),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table14 : Plan := [(0,[(4,0,0,38),(5,6,5,24)]),(1,[(2,3,3,8),(1,4,5,1),(3,1,2,48),(5,2,1,36)]),(2,[(0,4,6,56),(3,5,4,11)]),(3,[(1,3,4,52),(2,6,6,7)]),(4,[(2,5,5,32),(3,4,3,4),(4,1,1,9),(5,3,2,3)]),(5,[(0,1,5,6),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table15 : Plan := [(0,[(4,0,0,38),(5,6,5,24)]),(1,[(1,3,4,52),(4,1,1,9)]),(2,[(0,4,6,56),(5,3,2,3)]),(3,[(2,6,6,7),(3,1,2,48)]),(4,[(3,5,4,11),(5,2,1,36)]),(5,[(0,1,5,6),(6,2,0,25)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table16 : Plan := [(0,[(0,4,6,56),(4,0,0,38)]),(1,[(1,3,4,52),(6,2,0,25)]),(2,[(6,4,1,2),(0,0,3,1),(3,1,2,48),(5,6,5,24)]),(3,[(4,5,3,16),(2,6,6,7),(5,2,1,36)]),(4,[(2,5,5,32),(3,4,3,4),(4,1,1,9),(5,3,2,3)]),(5,[(2,0,1,16),(0,1,5,6),(3,5,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def table17 : Plan := [(0,[(6,4,1,2),(1,3,4,52),(5,6,5,24)]),(1,[(6,5,2,4),(0,4,6,56),(4,1,1,9)]),(2,[(2,5,5,32),(5,3,2,3),(6,2,0,25)]),(3,[(1,4,5,1),(3,1,2,48),(4,0,0,38)]),(4,[(1,0,2,8),(2,6,6,7),(5,2,1,36)]),(5,[(2,0,1,16),(0,1,5,6),(3,5,4,11)])]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def plans : List Plan := [table0,table1,table2,table3,table4,table5,table6,table7,table8,table9,table10,table11,table12,table13,table14,table15,table16,table17]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem completeness : lists multi optionsTable = plans := by
  apply eq_of_beq
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem scheme {ray : U → Cell → Prop} (law : Incidence multi single ray) :
    ∃ l ∈ plans, witness ray l := by
  rw [← completeness]
  exact choices law optionsTable rows

end AwayRoute.Cycle1
end
-- === END W30AwayLightCycle1.lean ===

-- === BEGIN W30AwayLightForced0.lean ===
section
namespace AwayRoute.Cycle0
variable {V : Type} {ray : U → Cell → Prop} (G : Frame ray V)

include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no0 (u : witness ray table0) : False := by
  exact bad G u 1 4 1 [(0,(5,3,2,8),(2,2,3,2),0,2),(0,(5,3,2,8),(1,0,1,20),0,1),(0,(1,0,1,20),(5,3,2,8),0,2),(1,(2,0,0,40),(1,1,3,1),0,1),(2,(6,6,3,56),(5,2,1,1),0,2),(4,(4,1,1,42),(6,3,0,7),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no1 (u : witness ray table1) : False := by
  exact bad G u 5 6 1 [(1,(1,0,1,20),(5,5,4,32),0,1),(1,(5,5,4,32),(2,6,6,5),0,1),(1,(2,6,6,5),(5,5,4,32),0,2),(2,(6,6,3,56),(0,0,2,3),0,1),(4,(0,1,4,4),(1,5,6,10),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no2 (u : witness ray table2) : False := by
  exact bad G u 2 4 1 [(0,(1,5,6,10),(0,1,4,4),0,2),(1,(5,5,4,32),(2,6,6,5),0,2),(2,(5,6,5,2),(1,1,3,1),0,1),(2,(0,4,6,48),(5,6,5,2),0,1),(4,(4,1,1,42),(5,4,3,4),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no3 (u : witness ray table3) : False := by
  exact bad G u 3 4 1 [(0,(5,6,5,2),(3,2,2,52),0,1),(2,(5,2,1,1),(6,6,3,56),0,1),(2,(6,6,3,56),(5,2,1,1),0,2),(4,(4,1,1,42),(5,4,3,4),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no4 (u : witness ray table4) : False := by
  exact bad G u 11 12 1 [(0,(5,3,2,8),(2,2,3,2),0,1),(0,(0,4,6,48),(5,3,2,8),0,1),(0,(1,0,1,20),(5,3,2,8),0,1),(2,(2,3,4,16),(0,0,2,3),0,1),(4,(5,2,1,1),(0,1,4,4),0,1),(4,(0,1,4,4),(1,5,6,10),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no5 (u : witness ray table5) : False := by
  exact bad G u 0 5 1 [(0,(3,2,2,52),(4,1,1,42),0,1),(0,(4,1,1,42),(3,2,2,52),0,2),(1,(5,3,2,8),(0,4,6,48),0,2),(3,(5,5,4,32),(1,0,1,20),0,2),(4,(0,1,4,4),(5,2,1,1),0,1),(4,(1,5,6,10),(0,1,4,4),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no6 (u : witness ray table6) : False := by
  exact bad G u 11 12 1 [(0,(5,3,2,8),(2,2,3,2),0,1),(0,(2,2,3,2),(5,3,2,8),0,2),(0,(1,0,1,20),(5,3,2,8),0,1),(2,(5,2,1,1),(1,5,6,10),0,1),(4,(5,4,3,4),(0,0,2,3),0,1),(4,(0,0,2,3),(5,4,3,4),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no7 (u : witness ray table7) : False := by
  exact bad G u 3 4 1 [(0,(5,6,5,2),(3,2,2,52),0,1),(1,(4,5,5,21),(5,3,2,8),0,1),(2,(5,2,1,1),(6,6,3,56),0,1),(3,(6,3,0,7),(5,5,4,32),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no8 (u : witness ray table8) : False := by
  exact bad G u 7 13 1 [(1,(4,5,5,21),(6,6,3,56),0,1),(1,(6,6,3,56),(4,5,5,21),0,2),(2,(5,6,5,2),(1,1,3,1),0,2),(3,(1,0,1,20),(5,5,4,32),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no9 (u : witness ray table9) : False := by
  exact bad G u 0 1 7 [(0,(1,5,6,10),(0,1,4,4),0,1),(0,(1,5,6,10),(0,1,4,4),0,2),(0,(1,5,6,10),(0,1,4,4),0,2),(0,(1,5,6,10),(0,1,4,4),0,2),(0,(6,6,3,56),(0,1,4,4),0,1),(0,(6,6,3,56),(0,1,4,4),0,1),(0,(0,1,4,4),(6,6,3,56),0,2),(0,(0,1,4,4),(6,6,3,56),0,2),(1,(1,1,3,1),(2,0,0,40),0,1),(1,(1,1,3,1),(3,2,2,52),0,1),(1,(3,2,2,52),(1,1,3,1),0,2),(2,(0,0,2,3),(2,3,4,16),0,1),(2,(2,3,4,16),(0,0,2,3),0,2),(2,(4,1,1,42),(2,3,4,16),0,1),(3,(2,2,3,2),(0,4,6,48),0,2),(3,(2,2,3,2),(0,4,6,48),0,2),(3,(2,2,3,2),(0,4,6,48),0,2),(3,(2,2,3,2),(4,5,5,21),0,1),(4,(1,3,5,32),(2,6,6,5),0,1),(4,(1,3,5,32),(2,6,6,5),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no10 (u : witness ray table10) : False := by
  exact bad G u 8 10 1 [(1,(4,5,5,21),(5,3,2,8),0,1),(1,(5,3,2,8),(4,5,5,21),0,2),(3,(1,3,5,32),(0,0,2,3),0,2),(4,(0,1,4,4),(1,5,6,10),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no11 (u : witness ray table11) : False := by
  exact bad G u 4 6 1 [(0,(3,2,2,52),(5,6,5,2),0,1),(0,(5,6,5,2),(3,2,2,52),0,2),(1,(5,3,2,8),(4,5,5,21),0,2),(2,(6,6,3,56),(5,2,1,1),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no12 (u : witness ray table12) : False := by
  exact bad G u 3 5 1 [(0,(1,5,6,10),(3,2,2,52),0,2),(2,(5,6,5,2),(0,4,6,48),0,2),(3,(0,0,2,3),(1,3,5,32),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no14 (u : witness ray table14) : False := by
  exact bad G u 4 6 1 [(0,(3,2,2,52),(5,6,5,2),0,1),(1,(5,5,4,32),(0,2,5,8),0,1),(2,(6,6,3,56),(3,4,4,11),0,1),(3,(0,4,6,48),(2,2,3,2),0,1),(3,(2,2,3,2),(4,5,5,21),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no15 (u : witness ray table15) : False := by
  exact bad G u 4 5 1 [(0,(5,3,2,8),(0,4,6,48),0,2),(0,(5,3,2,8),(1,0,1,20),0,1),(0,(1,0,1,20),(5,3,2,8),0,2),(4,(2,6,6,5),(4,1,1,42),0,2),(5,(0,0,2,3),(2,3,4,16),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no16 (u : witness ray table16) : False := by
  exact bad G u 3 6 1 [(0,(5,6,5,2),(3,2,2,52),0,2),(1,(4,5,5,21),(5,3,2,8),0,1),(1,(5,3,2,8),(4,5,5,21),0,2),(3,(6,3,0,7),(5,5,4,32),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no17 (u : witness ray table17) : False := by
  exact bad G u 7 13 1 [(1,(4,5,5,21),(6,6,3,56),0,1),(1,(6,6,3,56),(4,5,5,21),0,2),(2,(5,6,5,2),(1,1,3,1),0,2),(3,(1,0,1,20),(5,5,4,32),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)

include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem forced (law : Incidence multi single ray) : witness ray table13 := by
  obtain ⟨l,p,w⟩ := scheme law
  simp only [plans,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (no0 G w).elim
  · exact (no1 G w).elim
  · exact (no2 G w).elim
  · exact (no3 G w).elim
  · exact (no4 G w).elim
  · exact (no5 G w).elim
  · exact (no6 G w).elim
  · exact (no7 G w).elim
  · exact (no8 G w).elim
  · exact (no9 G w).elim
  · exact (no10 G w).elim
  · exact (no11 G w).elim
  · exact (no12 G w).elim
  · exact w
  · exact (no14 G w).elim
  · exact (no15 G w).elim
  · exact (no16 G w).elim
  · exact (no17 G w).elim

end AwayRoute.Cycle0
end
-- === END W30AwayLightForced0.lean ===

-- === BEGIN W30AwayLightForced1.lean ===
section
namespace AwayRoute.Cycle1
variable {V : Type} {ray : U → Cell → Prop} (G : Frame ray V)

include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no0 (u : witness ray table0) : False := by
  exact bad G u 3 5 1 [(0,(4,5,3,16),(1,0,2,8),0,1),(0,(5,2,1,36),(4,5,3,16),0,2),(2,(1,2,3,2),(4,1,1,9),0,2),(4,(4,0,0,38),(3,5,4,11),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no1 (u : witness ray table1) : False := by
  exact bad G u 3 5 1 [(0,(5,2,1,36),(4,5,3,16),0,2),(1,(6,5,2,4),(0,4,6,56),0,1),(1,(4,1,1,9),(6,5,2,4),0,1),(2,(0,0,3,1),(6,4,1,2),0,2),(2,(6,4,1,2),(3,1,2,48),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no2 (u : witness ray table2) : False := by
  exact bad G u 0 5 1 [(0,(4,0,0,38),(0,4,6,56),0,1),(2,(6,4,1,2),(0,0,3,1),0,1),(2,(0,0,3,1),(6,4,1,2),0,2),(3,(5,2,1,36),(4,5,3,16),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no3 (u : witness ray table3) : False := by
  exact bad G u 8 12 7 [(0,(3,1,2,48),(2,3,3,8),0,1),(0,(3,1,2,48),(2,3,3,8),0,1),(0,(4,0,0,38),(2,3,3,8),0,1),(1,(1,3,4,52),(0,0,3,1),0,1),(1,(1,3,4,52),(0,0,3,1),0,1),(1,(1,3,4,52),(0,0,3,1),0,1),(1,(0,0,3,1),(5,6,5,24),0,1),(1,(0,0,3,1),(5,6,5,24),0,1),(2,(1,2,3,2),(0,4,6,56),0,2),(2,(4,1,1,9),(1,2,3,2),0,1),(2,(4,1,1,9),(1,2,3,2),0,1),(2,(4,1,1,9),(1,2,3,2),0,1),(2,(4,1,1,9),(1,2,3,2),0,2),(3,(2,6,6,7),(4,5,3,16),0,1),(3,(2,6,6,7),(4,5,3,16),0,1),(3,(2,6,6,7),(4,5,3,16),0,2),(3,(5,2,1,36),(4,5,3,16),0,1),(3,(5,2,1,36),(4,5,3,16),0,1),(3,(5,2,1,36),(4,5,3,16),0,1),(3,(4,5,3,16),(5,2,1,36),0,2),(4,(0,1,5,6),(6,6,3,32),0,1),(4,(0,1,5,6),(6,6,3,32),0,1),(4,(6,6,3,32),(3,5,4,11),0,1),(4,(6,6,3,32),(3,5,4,11),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no4 (u : witness ray table4) : False := by
  exact bad G u 7 10 1 [(0,(4,0,0,38),(5,6,5,24),0,1),(1,(5,2,1,36),(2,3,3,8),0,2),(2,(1,2,3,2),(4,1,1,9),0,2),(3,(2,6,6,7),(1,3,4,52),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no5 (u : witness ray table5) : False := by
  exact bad G u 3 5 1 [(0,(5,2,1,36),(4,5,3,16),0,1),(1,(1,3,4,52),(6,2,0,25),0,2),(4,(4,0,0,38),(3,5,4,11),0,2),(5,(6,5,2,4),(1,2,3,2),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no6 (u : witness ray table6) : False := by
  exact bad G u 7 13 1 [(1,(6,2,0,25),(1,3,4,52),0,1),(3,(5,3,2,3),(6,6,3,32),0,1),(4,(1,0,2,8),(5,2,1,36),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no7 (u : witness ray table7) : False := by
  exact bad G u 1 6 1 [(0,(2,3,3,8),(4,0,0,38),0,2),(1,(6,2,0,25),(1,3,4,52),0,2),(3,(4,5,3,16),(2,6,6,7),0,1),(4,(6,6,3,32),(3,5,4,11),0,1),(4,(3,5,4,11),(6,6,3,32),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no8 (u : witness ray table8) : False := by
  exact bad G u 8 10 1 [(1,(1,4,5,1),(2,3,3,8),0,2),(3,(2,6,6,7),(1,3,4,52),0,1),(4,(0,1,5,6),(6,6,3,32),0,1),(4,(6,6,3,32),(0,1,5,6),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no9 (u : witness ray table9) : False := by
  exact bad G u 1 4 1 [(0,(4,5,3,16),(0,1,5,6),0,1),(2,(0,4,6,56),(3,5,4,11),0,1),(3,(3,1,2,48),(1,4,5,1),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no10 (u : witness ray table10) : False := by
  exact bad G u 8 9 1 [(2,(6,4,1,2),(0,0,3,1),0,2),(3,(6,6,3,32),(2,0,1,16),0,2),(3,(0,1,5,6),(6,6,3,32),0,1),(5,(2,6,6,7),(6,2,0,25),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no11 (u : witness ray table11) : False := by
  exact bad G u 9 10 1 [(1,(5,6,5,24),(0,0,3,1),0,1),(2,(1,2,3,2),(4,1,1,9),0,1),(2,(4,1,1,9),(1,2,3,2),0,2),(3,(2,0,1,16),(6,6,3,32),0,1),(3,(6,6,3,32),(2,0,1,16),0,2),(3,(0,1,5,6),(6,6,3,32),0,1),(3,(6,6,3,32),(5,3,2,3),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no12 (u : witness ray table12) : False := by
  exact bad G u 1 2 7 [(0,(6,4,1,2),(1,3,4,52),0,1),(0,(6,4,1,2),(1,3,4,52),0,1),(0,(6,4,1,2),(1,3,4,52),0,1),(0,(5,6,5,24),(6,4,1,2),0,2),(1,(2,3,3,8),(1,4,5,1),0,1),(1,(2,3,3,8),(1,4,5,1),0,1),(1,(2,3,3,8),(1,4,5,1),0,1),(1,(2,3,3,8),(1,4,5,1),0,2),(1,(2,3,3,8),(5,2,1,36),0,2),(3,(2,0,1,16),(6,6,3,32),0,2),(3,(2,0,1,16),(6,6,3,32),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no13 (u : witness ray table13) : False := by
  exact bad G u 3 5 1 [(1,(5,6,5,24),(0,0,3,1),0,2),(2,(0,4,6,56),(3,5,4,11),0,1),(4,(2,5,5,32),(3,4,3,4),0,1),(4,(3,4,3,4),(2,5,5,32),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no14 (u : witness ray table14) : False := by
  exact bad G u 8 13 1 [(1,(3,1,2,48),(2,3,3,8),0,1),(2,(0,4,6,56),(3,5,4,11),0,1),(2,(3,5,4,11),(0,4,6,56),0,2),(3,(1,3,4,52),(2,6,6,7),0,1),(3,(2,6,6,7),(1,3,4,52),0,2),(4,(2,5,5,32),(3,4,3,4),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no16 (u : witness ray table16) : False := by
  exact bad G u 0 5 1 [(0,(4,0,0,38),(0,4,6,56),0,1),(2,(6,4,1,2),(0,0,3,1),0,1),(2,(0,0,3,1),(6,4,1,2),0,2),(3,(5,2,1,36),(4,5,3,16),0,2)] (by unfold diff; decide) (by decide) (by decide +kernel)
include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no17 (u : witness ray table17) : False := by
  exact bad G u 1 6 7 [(0,(6,4,1,2),(1,3,4,52),0,1),(0,(6,4,1,2),(1,3,4,52),0,1),(0,(6,4,1,2),(5,6,5,24),0,1),(0,(6,4,1,2),(5,6,5,24),0,1),(0,(6,4,1,2),(5,6,5,24),0,2),(1,(6,5,2,4),(4,1,1,9),0,1),(1,(6,5,2,4),(4,1,1,9),0,1),(1,(6,5,2,4),(4,1,1,9),0,2),(2,(5,3,2,3),(2,5,5,32),0,1),(2,(5,3,2,3),(2,5,5,32),0,1),(2,(5,3,2,3),(2,5,5,32),0,2),(2,(2,5,5,32),(6,2,0,25),0,2),(3,(3,1,2,48),(1,4,5,1),0,1),(3,(3,1,2,48),(1,4,5,1),0,1),(3,(1,4,5,1),(3,1,2,48),0,2),(3,(1,4,5,1),(3,1,2,48),0,2),(3,(4,0,0,38),(1,4,5,1),0,1),(3,(4,0,0,38),(1,4,5,1),0,1),(3,(4,0,0,38),(1,4,5,1),0,2),(4,(2,6,6,7),(1,0,2,8),0,1),(4,(2,6,6,7),(1,0,2,8),0,1)] (by unfold diff; decide) (by decide) (by decide +kernel)

include G in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem forced (law : Incidence multi single ray) : witness ray table15 := by
  obtain ⟨l,p,w⟩ := scheme law
  simp only [plans,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (no0 G w).elim
  · exact (no1 G w).elim
  · exact (no2 G w).elim
  · exact (no3 G w).elim
  · exact (no4 G w).elim
  · exact (no5 G w).elim
  · exact (no6 G w).elim
  · exact (no7 G w).elim
  · exact (no8 G w).elim
  · exact (no9 G w).elim
  · exact (no10 G w).elim
  · exact (no11 G w).elim
  · exact (no12 G w).elim
  · exact (no13 G w).elim
  · exact (no14 G w).elim
  · exact w
  · exact (no16 G w).elim
  · exact (no17 G w).elim

end AwayRoute.Cycle1
end
-- === END W30AwayLightForced1.lean ===

-- === BEGIN W30AwayLightCells.lean ===
section
namespace AwayRoute
abbrev Index := Fin 7
def idx (n : Nat) : Index := ⟨n%7,Nat.mod_lt _ (by decide)⟩
def row (a : Cell) := idx a.1
def col (a : Cell) := idx a.2.1
def lab (a : Cell) := idx a.2.2.1
def repeated (b : Bool) := if b then Cycle0.multi else Cycle1.multi
def unshared (b : Bool) := if b then Cycle0.single else Cycle1.single
def entries (b : Bool) := repeated b ++ unshared b

def base (b : Bool) : U → Index × Index × Index × Index :=
 if b then fun h => match h with
  | 0 => (1,5,3,2)
  | 1 => (2,0,4,5)
  | 2 => (0,0,6,6)
  | 3 => (0,4,6,3)
  | 4 => (2,6,4,1)
  | 5 => (1,0,3,4)
 else fun h => match h with
  | 0 => (4,0,5,6)
  | 1 => (1,3,4,1)
  | 2 => (0,4,5,3)
  | 3 => (2,6,3,1)
  | 4 => (3,5,5,2)
  | 5 => (0,1,6,2)

def distinguished (b : Bool) := if b then Cycle0.table13 else Cycle1.table15
set_option maxHeartbeats 1500000 in
theorem bounds {b : Bool} {a : Cell} (h : a ∈ entries b) :
    a.1 < 7 ∧ a.2.1 < 7 ∧ a.2.2.1 < 7 ∧ (∃ j, owns a j = true) := by
  have check : ∀ t : Bool, (entries t).all (fun x =>
    decide (x.1 < 7 ∧ x.2.1 < 7 ∧ x.2.2.1 < 7 ∧ (∃ j, owns x j = true))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check b) a h)

set_option maxHeartbeats 1500000 in
theorem two {b : Bool} {a : Cell} (h : a ∈ repeated b) :
    ∃ i j, i ≠ j ∧ owns a i = true ∧ owns a j = true := by
  have check : ∀ t : Bool, (repeated t).all (fun x =>
    decide (∃ i j, i ≠ j ∧ owns x i = true ∧ owns x j = true)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check b) a h)

set_option maxHeartbeats 1500000 in
theorem identify {b : Bool} {a c : Cell} (ha : a ∈ entries b) (hc : c ∈ entries b)
    (r : row a = row c) (s : col a = col c) : a = c := by
  have check : ∀ t : Bool, (entries t).all (fun x => (entries t).all (fun y =>
    decide (row x = row y → col x = col y → x = y))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (check b) a ha) c hc)) r s

set_option maxHeartbeats 1500000 in
theorem covered (b : Bool) (h : U) (i : Index) :
    ∃ a ∈ entries b, owns a h = true ∧ row a = i := by
  have check : ∀ t j k, (entries t).any (fun x =>
    decide (owns x j = true ∧ row x = k)) = true := by decide +kernel
  obtain ⟨a,m,e⟩ := List.any_eq_true.mp (check b h i)
  exact ⟨a,m,of_decide_eq_true e⟩

set_option maxHeartbeats 1500000 in
theorem labelled (b : Bool) (i : Index) : ∃ a ∈ entries b, lab a = i := by
  have check : ∀ t k, (entries t).any (fun x => decide (lab x = k)) = true := by decide +kernel
  obtain ⟨a,m,e⟩ := List.any_eq_true.mp (check b i)
  exact ⟨a,m,of_decide_eq_true e⟩

set_option maxHeartbeats 1500000 in
theorem forced {b : Bool} {ray : U → Cell → Prop} {V : Type}
    (G : Frame ray V) (L : Incidence (repeated b) (unshared b) ray) (h : U) :
    ∃ a c, ray h a ∧ ray h c ∧ (row a,col a,row c,col c) = base b h := by
  have w : witness ray (distinguished b) := by
    cases b
    · exact Cycle1.forced G L
    exact Cycle0.forced G L
  have check : ∀ t j, (distinguished t).any (fun p =>
      p.1 == j && p.2.any fun a => p.2.any fun c => (row a,col a,row c,col c) == base t j) = true := by
    decide +kernel
  obtain ⟨p,m,z⟩ := List.any_eq_true.mp (check b h)
  rw [Bool.and_eq_true,beq_iff_eq] at z
  obtain ⟨a,ma,s⟩ := List.any_eq_true.mp z.2
  obtain ⟨c,mc,e⟩ := List.any_eq_true.mp s
  exact ⟨a,c,z.1 ▸ w p m a ma,z.1 ▸ w p m c mc,beq_iff_eq.mp e⟩

end AwayRoute
end
-- === END W30AwayLightCells.lean ===

-- === BEGIN W30AwayLightSpokes.lean ===
section
namespace AwayCycle
open AwayRoute

/- Each slot uses three bits for its column, followed by three bits
for its additive label.  Seven slots constitute a matching. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def cy (m i : Nat) := (m >>> (6*i)) &&& 7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def cz (m i : Nat) := (m >>> (6*i+3)) &&& 7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def pack (y z : Nat → Nat) : Nat :=
  (List.range 7).foldr (fun i n => n*64 + y i + 8*z i) 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def initial := pack id id
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def pole (s : Bool) := pack (fun i => (i+1)%7) (fun i => (i+if s then 4 else 6)%7)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def twin (i j k l a : Nat) :=
  if a == i then j else if a == j then i else if a == k then l else if a == l then k else a
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def around (m : Nat) : List Nat :=
  let r := List.range 7
  r.flatMap fun i => r.flatMap fun j => r.flatMap fun k => r.filterMap fun l =>
    if i < j && i < k && i < l && j != k && j != l && k != l then
      some (pack (cy m ∘ twin i j k l) (cz m ∘ twin i k j l))
    else none

/- Test that three or more six-bit slots agree. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def close (x y : Nat) : Bool :=
  let z := x ^^^ y
  let a := z ||| z >>> 1
  let b := a ||| a >>> 2 ||| a >>> 4
  let r := 69810262081
  let q := (b &&& r) ^^^ r
  let t := q &&& (q-1)
  (t &&& (t-1)) != 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def chain (s : Bool) : List (Nat × Nat) :=
  let L := around initial
  let R := around (pole s)
  L.flatMap fun a => R.filterMap fun b => if close a b then some (a,b) else none

/- Both coordinate permutations of a neighbour of the initial
matching are self-inverse.  Only three rows of each opposite
edge are needed for the test. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def opposite (s : Bool) (a b : Nat) :=
  let p := cy a ∘ cy b
  let q := cz a ∘ cz b
  [0,1,2].all fun i =>
     let v := p (p (p (p i)))
     q i == (if s then v else p (p v))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
abbrev Path := Nat × Nat
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
def cycles (s : Bool) (r : List Path) :=
  r.flatMap fun x => r.filterMap fun y =>
    if opposite s x.1 y.2 && opposite s y.1 x.2 then some (x,y) else none

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem edges : (around initial).length = 210 := by decide +kernel
end AwayCycle
end
-- === END W30AwayLightSpokes.lean ===

-- === BEGIN W30AwayLightPathsA.lean ===
section
namespace AwayCycle
open AwayRoute
namespace PathsA
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def rightSide : List Nat := [1673119285362,1673612382834,1695657649266,2978779104882,1673117224002,1673637868098,1696740357186,3047505999426,1673478200394,1673505747018,1698224616522,3116536903242,1687067749458,1688152518738,1689768899154,3195675031122,2429023325274,2497752281178,2566915306074,2654509151322,1673120979243,1673729710443,1703173757355,3459815413803,1673116949763,1673771915907,1705330154115,3597261707907,1673461407051,1673507641995,1706814413451,3666292611723,1685993987475,1688154413715,1689902946963,3745430739603,2360303852571,2497754176155,2567049353883,2663098948251,1673120721132,1672925886828,1651637696940,161286141996,1673118753012,1672942607028,1652711385780,230005541556,1673471144268,1673489832588,1655278353036,367763339916,1686003724692,1687079381652,1689099123348,446901467796,2360313589788,2429034957468,2566245530268,2611562887836,1673712937197,1672909371693,1660291332525,711237777453,1673578816245,1672909572789,1661365021365,779957177013,1673586750213,1673721072261,1662447729285,848684071557,1686463787925,1687671597717,1687942806165,996853103253,2360773653021,2429627173533,2497542568605,2620216523421,1702100019438,1650564217134,1659234367854,1264013490222,1693510149366,1650564418230,1659251088054,1332732889782,1693518083334,1702108154502,1659276573318,1401459784326,1693862540622,1702469130894,1650950879886,1470490688142,2380704986142,2458014255774,2475197414046,2552554011294,3391095941352,92566927656,642535078248,1196367755688,2841340159728,92567128752,642551798448,1197441444528,2841348093696,3391104076416,642577283712,1198524152448,2841692550984,3391465052808,92953590408,1200008411784,2854225131408,3405054601872,107600362128,658708314768,1673774014689,1705332252897,3597263806689,1673641861857,1706948633313,3666426831585,1696744350945,1698492884193,3754020676833,3047509993185,3116805170913,3212854765281,1672942902561,1652711681313,230005837089,1673624310561,1655412831009,367897817889,1695669576993,1697689318689,455491663137,2978791032609,3116001605409,3161318962977,1672926383457,1661381832033,779973987681,1673739944289,1662466601313,848702943585,1696278308193,1696549516641,1005459813729,2979399763809,3047315158881,3169989113697,1651638193569,1660324863393,1333806665121,1703183991201,1660352410017,1402535621025,1703677088673,1652158837665,1471698645921,3008843810721,3026026968993,3103383566241,161286638625,711271308321,1266160954401,3459825647649,711298854945,1267245723681,3460318745121,161807282721,1268862104097,3482364011553,184909771809,736017724449,1655547153057,368032139937,1706279389857,464081734305,3665757588129,3711074945697,1662485289633,848721631905,1705156106913,1014066404001,3597087660705,3719761615521,1661428066977,1403611277985,1653366647457,1472906455713,3576856439457,3654213036705,780020222625,1335967091361,230660803233,1337715624609,262219041441,813326994081,962548152993,421250153121,1473177664161,356758796961,1405631019681,830510152353]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem right_ok : around (pole true) = rightSide := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def visit (l : List Nat) : List Path :=
  l.flatMap fun a => rightSide.filterMap fun b => if close a b then some (a,b) else none
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem add_visit (x y : List Nat) : visit (x++y) = visit x ++ visit y := List.flatMap_append
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g0 : List Nat := [3759776740881,3759344994321,3722200242705,736124234769,3759774675993,3759355799577,3723268270617,804838255641,3759210808353,3759223678497,3723827685921,873059920929,3713610339369,3714680432169,3715371968553,900406783017,186368451633,255084537393,323438323761,359240903217,3759778660554]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g0_ok : visit g0 = [(3759210808353,736017724449),(3759210808353,368032139937),(873059920929,1697689318689),(873059920929,161286638625)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g21 : List Nat := [3759462547722,3729716576586,1217160741258,3759774401754,3759490073178,3731858293338,1354594189914,3759194015010,3759225799266,3732417708642,1422815855202,3712536577386,3714682552938,3715506242154,1450162717290,117648950706,255086658162,323572597362,367830925938,3759778402443,3759598018827]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g21_ok : visit g21 = [(3759490073178,2566915306074),(3759490073178,3719761615521),(367830925938,1673612382834),(367830925938,368032139937)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g42 : List Nat := [3738309828939,1766921937291,3759776208531,3759614739027,3739383517779,1835641365075,3759189075747,3759207989859,3741010960995,1972577051235,3712531638123,3713607520875,3715641713259,1999923913323,117644011443,186365633139,323708068467,376424178291,3759445774476,3759581503692,3746963464524]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g42_ok : visit g42 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g63 : List Nat := [2316873572748,3759311427732,3759581704788,3748037153364,2385593000532,3759304681692,3759439229532,3749105181276,2454307021404,3712066857324,3713274892908,3714485396076,2549875548780,117179230644,186033005172,254889501300,385077813876,3728642838669,3737236349133,3745906499853,2869649285517]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g63_ok : visit g63 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g84 : List Nat := [3720052742805,3737236550229,3745923220053,2938368713301,3720045996765,3728636293725,3745934025309,3007082734173,3719465610021,3728072426085,3736683487845,3075304399461,77920545717,155230069365,232544346741,310016549493,1148441268366,1698202722510,2248170873102,2802003550542,598685260950]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g84_ok : visit g84 = [(3720052742805,1673507641995),(3720052742805,3719761615521),(3745934025309,1673612382834),(3745934025309,3745430739603),(1698202722510,1650950879886),(1698202722510,1705332252897)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g105 : List Nat := [1698202923606,2248187593302,2803077239382,598678514910,1148434723422,2248198398558,2804145267294,598098128166,1147870855782,1697649861222,2804704682598,551440690542,1102270386798,1653106614894,2204214567534,3759492175488,3731860395648,1354596292224,3759360022656,3732551932032,1422950078592]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g105_ok : visit g105 = [(1653106614894,1673507641995),(1653106614894,1702100019438)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g126 : List Nat := [3723272493696,3724096182912,1458752658048,804842478720,873328417920,917586746496,3759615034560,3739383813312,1835641660608,3759342471360,3741145442496,1972711532736,3722197719744,3724231912128,2008514112192,736121711808,873464147136,926180256960,3759598515456,3748053964032,2385609811200]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g126_ok : visit g126 = [(3723272493696,3745430739603),(3723272493696,1650950879886),(3741145442496,1702100019438),(3741145442496,1198524152448)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g147 : List Nat := [3759458105088,3749124056832,2454325896960,3721881606912,3723092110080,2558482262784,735805598976,804662095104,934850407680,3738310325568,3746996995392,2939442488640,3729712133952,3747009865536,3008158574400,3729280387392,3737891449152,3076512360768,706059627840,783373905216,860846107968]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g147_ok : visit g147 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g168 : List Nat := [1766922433920,2316907103616,2871796749696,1217156298624,2316919973760,2872866842496,1216724552064,1766503557504,2873558378880,1179579800448,1730416028544,2281523981184,3741279990336,1972846080576,3732822209088,2017104409152,1423220355648,1475936465472,3749142970944,2454344811072,3731698926144]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g168_ok : visit g168 = [(1217156298624,1198524152448),(1217156298624,1697689318689),(2873558378880,2841348093696),(2873558378880,1705332252897),(1423220355648,2841348093696),(1423220355648,736017724449)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g189 : List Nat := [2567089078848,1354434822720,1484623135296,3748085748288,3009234457152,3739099484736,3077720396352,1334203601472,1411675804224,2385641595456,2941588464192,1835357332032,2942412153408,1807725552192,2358833504832,2575700140608,2034402140736,3078930899520,1962512032320,3011268649536,2436147782208]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g189_ok : visit g189 = [(2567089078848,2566915306074),(2567089078848,161286638625)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem left_ok : around initial = g0 ++ g21 ++ g42 ++ g63 ++ g84 ++ g105 ++ g126 ++ g147 ++ g168 ++ g189 := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def short : List Path := [
  (3759210808353,736017724449),
  (3759210808353,368032139937),
  (873059920929,1697689318689),
  (873059920929,161286638625),
  (3759490073178,2566915306074),
  (3759490073178,3719761615521),
  (367830925938,1673612382834),
  (367830925938,368032139937),
  (3720052742805,1673507641995),
  (3720052742805,3719761615521),
  (3745934025309,1673612382834),
  (3745934025309,3745430739603),
  (1698202722510,1650950879886),
  (1698202722510,1705332252897),
  (1653106614894,1673507641995),
  (1653106614894,1702100019438),
  (3723272493696,3745430739603),
  (3723272493696,1650950879886),
  (3741145442496,1702100019438),
  (3741145442496,1198524152448),
  (1217156298624,1198524152448),
  (1217156298624,1697689318689),
  (2873558378880,2841348093696),
  (2873558378880,1705332252897),
  (1423220355648,2841348093696),
  (1423220355648,736017724449),
  (2567089078848,2566915306074),
  (2567089078848,161286638625)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem short_ok : chain true = short := by
  unfold chain
  rw [left_ok,right_ok]
  change visit (g0 ++ g21 ++ g42 ++ g63 ++ g84 ++ g105 ++ g126 ++ g147 ++ g168 ++ g189) = short
  simp only [add_visit,g0_ok,g21_ok,g42_ok,g63_ok,g84_ok,g105_ok,g126_ok,g147_ok,g168_ok,g189_ok]
  rfl
end PathsA
end AwayCycle
end
-- === END W30AwayLightPathsA.lean ===

-- === BEGIN W30AwayLightPathsB.lean ===
section
namespace AwayCycle
open AwayRoute
namespace PathsB
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def rightSide : List Nat := [2790068798538,2789637051978,2752492300362,247452600906,2790081184338,2789662307922,2753574778962,316179266130,2790442160730,2790455030874,2755059038298,385210169946,2804031709794,2805101802594,2805793338978,464348297826,3545987285610,3614701565034,3682939745898,3711343573098,2790070492419,2789754379587,2760008408451,728488909827,2790080910099,2789796581523,2762164801683,865935200403,2790425367387,2790457151643,2763649061019,934966104219,2802957947811,2805103923363,2805927612579,1014104232099,3477267812907,3614703685803,3683074019499,3719933595819,2790070234308,2789889850692,2768601660804,1278250105860,2790068266188,2789906796684,2769675575436,1346969731212,2790420428124,2790439342236,2772242313372,1484727300252,2802953008548,2804028891300,2806063083684,1563865428132,3477262873644,3545984467116,3683209490604,3728526848172,2789737606341,2789873335557,2777255296389,1828201741317,2789603485389,2789873762445,2778329211021,1896921366669,2789611190037,2789745737877,2779411689621,1965648031893,2802488227749,2803696263333,2804906766501,2113817063589,3476798092845,3545651839149,3614506528941,3737180483757,2758934670534,2767528180998,2776198331718,2380977454086,2750344800462,2767528607886,2776215277710,2449697079438,2750352505110,2758942802070,2776240533654,2518423744662,2750696962398,2759303778462,2767914840222,2587454648478,3437539407918,3514848903342,3592161374382,3669517971630,659769437376,1209530891520,1759499042112,2313331719552,110013655752,1209531318408,1759515988104,2314405634184,110021360400,659777568912,1759541244048,2315488112784,110365817688,660138545304,1209917550744,2316972372120,122898398112,673728094368,1224564322464,1775672275104,2789784003825,2762152223985,865922622705,2789651850993,2762843760369,934160803569,2753564322033,2754388011249,962564630769,316168809201,384539142897,421398719217,2789906862897,2769675641649,1346969797425,2789634299697,2771437270833,1483922257713,2752489548081,2754523740465,1512326084913,247449848625,384674872113,429992229681,2789890343793,2778345792369,1896937948017,2789749933425,2779415885169,1965652227441,2752173435249,2753383938417,2062294235505,247133735793,315988425585,438662380401,2768602153905,2777288823729,2450770625457,2760003962289,2777301693873,2519484904881,2759572215729,2768183277489,2587723085745,217387764657,294700235697,372056832945,1278250598961,1828235268657,2383124914737,728484463665,1828248138801,2384195007537,728052717105,1277831722545,2384886543921,690907965489,1241744193585,1792852146225,2771571818673,1484056805553,2763114037425,1520916381873,934431080625,979748438193,2779434799281,1965671141553,2761990754481,2070901051569,865761153201,988435108017,2778377576625,2520560787633,2769391313073,2588931121329,845529931953,922886529201,1896969732273,2452916601009,1346685468849,2453740290225,1319053689009,1870161641649,2079512113329,1538214113457,2590141624497,1473722757297,2522594980017,1947474112689]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem right_ok : around (pole false) = rightSide := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def visit (l : List Nat) : List Path :=
  l.flatMap fun a => rightSide.filterMap fun b => if close a b then some (a,b) else none
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem add_visit (x y : List Nat) : visit (x++y) = visit x ++ visit y := List.flatMap_append
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g0 : List Nat := [3759776740881,3759344994321,3722200242705,736124234769,3759774675993,3759355799577,3723268270617,804838255641,3759210808353,3759223678497,3723827685921,873059920929,3713610339369,3714680432169,3715371968553,900406783017,186368451633,255084537393,323438323761,359240903217,3759778660554]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g0_ok : visit g0 = [(255084537393,2753564322033),(255084537393,2384886543921),(323438323761,316168809201),(323438323761,2453740290225)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g21 : List Nat := [3759462547722,3729716576586,1217160741258,3759774401754,3759490073178,3731858293338,1354594189914,3759194015010,3759225799266,3732417708642,1422815855202,3712536577386,3714682552938,3715506242154,1450162717290,117648950706,255086658162,323572597362,367830925938,3759778402443,3759598018827]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g21_ok : visit g21 = [(3759225799266,2804031709794),(3759225799266,2453740290225)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g42 : List Nat := [3738309828939,1766921937291,3759776208531,3759614739027,3739383517779,1835641365075,3759189075747,3759207989859,3741010960995,1972577051235,3712531638123,3713607520875,3715641713259,1999923913323,117644011443,186365633139,323708068467,376424178291,3759445774476,3759581503692,3746963464524]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g42_ok : visit g42 = [(3715641713259,3719933595819),(3715641713259,2753564322033),(3759445774476,3719933595819),(3759445774476,934431080625)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g63 : List Nat := [2316873572748,3759311427732,3759581704788,3748037153364,2385593000532,3759304681692,3759439229532,3749105181276,2454307021404,3712066857324,3713274892908,3714485396076,2549875548780,117179230644,186033005172,254889501300,385077813876,3728642838669,3737236349133,3745906499853,2869649285517]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g63_ok : visit g63 = [(3728642838669,3728526848172),(3728642838669,2789873762445)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g84 : List Nat := [3720052742805,3737236550229,3745923220053,2938368713301,3720045996765,3728636293725,3745934025309,3007082734173,3719465610021,3728072426085,3736683487845,3075304399461,77920545717,155230069365,232544346741,310016549493,1148441268366,1698202722510,2248170873102,2802003550542,598685260950]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g84_ok : visit g84 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g105 : List Nat := [1698202923606,2248187593302,2803077239382,598678514910,1148434723422,2248198398558,2804145267294,598098128166,1147870855782,1697649861222,2804704682598,551440690542,1102270386798,1653106614894,2204214567534,3759492175488,3731860395648,1354596292224,3759360022656,3732551932032,1422950078592]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g105_ok : visit g105 = [(2803077239382,2790442160730),(2803077239382,2776240533654),(2804145267294,2804031709794),(2804145267294,2777301693873)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g126 : List Nat := [3723272493696,3724096182912,1458752658048,804842478720,873328417920,917586746496,3759615034560,3739383813312,1835641660608,3759342471360,3741145442496,1972711532736,3722197719744,3724231912128,2008514112192,736121711808,873464147136,926180256960,3759598515456,3748053964032,2385609811200]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g126_ok : visit g126 = [(3724231912128,3728526848172),(3724231912128,316168809201)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g147 : List Nat := [3759458105088,3749124056832,2454325896960,3721881606912,3723092110080,2558482262784,735805598976,804662095104,934850407680,3738310325568,3746996995392,2939442488640,3729712133952,3747009865536,3008158574400,3729280387392,3737891449152,3076512360768,706059627840,783373905216,860846107968]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g147_ok : visit g147 = [(934850407680,1209530891520),(934850407680,934431080625),(3738310325568,2776240533654),(3738310325568,1209530891520)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g168 : List Nat := [1766922433920,2316907103616,2871796749696,1217156298624,2316919973760,2872866842496,1216724552064,1766503557504,2873558378880,1179579800448,1730416028544,2281523981184,3741279990336,1972846080576,3732822209088,2017104409152,1423220355648,1475936465472,3749142970944,2454344811072,3731698926144]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g168_ok : visit g168 = [(1766922433920,1759499042112),(1766922433920,2777301693873)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def g189 : List Nat := [2567089078848,1354434822720,1484623135296,3748085748288,3009234457152,3739099484736,3077720396352,1334203601472,1411675804224,2385641595456,2941588464192,1835357332032,2942412153408,1807725552192,2358833504832,2575700140608,2034402140736,3078930899520,1962512032320,3011268649536,2436147782208]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem g189_ok : visit g189 = [(1484623135296,2789873762445),(1484623135296,1759499042112),(2385641595456,2790442160730),(2385641595456,2384886543921)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem left_ok : around initial = g0 ++ g21 ++ g42 ++ g63 ++ g84 ++ g105 ++ g126 ++ g147 ++ g168 ++ g189 := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def short : List Path := [
  (255084537393,2753564322033),
  (255084537393,2384886543921),
  (323438323761,316168809201),
  (323438323761,2453740290225),
  (3759225799266,2804031709794),
  (3759225799266,2453740290225),
  (3715641713259,3719933595819),
  (3715641713259,2753564322033),
  (3759445774476,3719933595819),
  (3759445774476,934431080625),
  (3728642838669,3728526848172),
  (3728642838669,2789873762445),
  (2803077239382,2790442160730),
  (2803077239382,2776240533654),
  (2804145267294,2804031709794),
  (2804145267294,2777301693873),
  (3724231912128,3728526848172),
  (3724231912128,316168809201),
  (934850407680,1209530891520),
  (934850407680,934431080625),
  (3738310325568,2776240533654),
  (3738310325568,1209530891520),
  (1766922433920,1759499042112),
  (1766922433920,2777301693873),
  (1484623135296,2789873762445),
  (1484623135296,1759499042112),
  (2385641595456,2790442160730),
  (2385641595456,2384886543921)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem short_ok : chain false = short := by
  unfold chain
  rw [left_ok,right_ok]
  change visit (g0 ++ g21 ++ g42 ++ g63 ++ g84 ++ g105 ++ g126 ++ g147 ++ g168 ++ g189) = short
  simp only [add_visit,g0_ok,g21_ok,g42_ok,g63_ok,g84_ok,g105_ok,g126_ok,g147_ok,g168_ok,g189_ok]
  rfl
end PathsB
end AwayCycle
end
-- === END W30AwayLightPathsB.lean ===

-- === BEGIN W30AwayLightWitness.lean ===
section
namespace AwayCycle
open AwayRoute
abbrev Circle := Path × Path
abbrev Key := Nat × Nat × Nat × Nat

def word (s : Bool) (c : Circle) (u : U) :=
  match u.val with
  | 0 => initial
  | 1 => c.1.1
  | 2 => c.1.2
  | 3 => pole s
  | 4 => c.2.2
  | _ => c.2.1

def remap {n : Nat} (k : Nat) (i : Fin n) : Fin n :=
  ⟨((k >>> (3*i.val)) &&& 7) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def renameU (w : Key) : U → U := remap w.1
def renameX (w : Key) : Index → Index := remap w.2.1
def renameY (w : Key) : Index → Index := remap w.2.2.1
def renameZ (w : Key) : Index → Index := remap w.2.2.2

def fits (s : Bool) (c : Circle) (h : U) (i j k : Index) : Prop :=
  cy (word s c h) i.val = j.val ∧ cz (word s c h) i.val = k.val
instance (s : Bool) (c : Circle) (h : U) (i j k : Index) : Decidable (fits s c h i j k) := by
  unfold fits
  infer_instance

def check (s : Bool) (c : Circle) (w : Key) : Bool :=
  decide (∀ h, ∃ u, renameU w u = h) &&
  decide (∀ i, ∃ a, renameX w a = i) &&
  decide (∀ j, ∃ b, renameY w b = j) &&
  (entries (!s)).all fun a => users.all fun h =>
    !(owns a h) || decide (fits s c (renameU w h)
      (renameX w (row a)) (renameY w (col a)) (renameZ w (lab a)))

structure Isomorphism (s : Bool) (c : Circle) (w : Key) : Prop where
  users : ∀ h, ∃ u, renameU w u = h
  rows : ∀ i, ∃ a, renameX w a = i
  cols : ∀ j, ∃ b, renameY w b = j
  hit : ∀ a ∈ entries (!s), ∀ h, owns a h = true →
    fits s c (renameU w h) (renameX w (row a)) (renameY w (col a)) (renameZ w (lab a))

theorem certify {s : Bool} {c : Circle} {w : Key} (ok : check s c w = true) :
    Isomorphism s c w := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,ok.1.2,?_⟩
  intro a m h g
  have p := List.all_eq_true.mp (List.all_eq_true.mp ok.2 a m) h (indexed h)
  simpa [g] using p

def verify (s : Bool) : List Circle → List Key → Bool
  | [],_ => true
  | _::_,[] => false
  | c::cs,w::ws => check s c w && verify s cs ws

theorem verified {s : Bool} {cs : List Circle} {ws : List Key} (h : verify s cs ws = true)
    {c : Circle} (m : c ∈ cs) : ∃ w, Isomorphism s c w := by
  induction cs generalizing ws with
  | nil => simp at m
  | cons d ds ih =>
    cases ws with
    | nil => simp [verify] at h
    | cons w ws =>
      rw [verify,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with e|n
      · exact ⟨w,certify (e.symm ▸ h.1)⟩
      exact ih h.2 n

def Conditions (s : Bool) (c : Circle) : Prop :=
  c.1 ∈ chain s ∧ c.2 ∈ chain s ∧
  opposite s c.1.1 c.2.2 = true ∧ opposite s c.2.1 c.1.2 = true

theorem qualify {s : Bool} {c : Circle} (h : Conditions s c) :
    c ∈ cycles s (chain s) := by
  apply List.mem_flatMap.mpr
  refine ⟨c.1,h.1,List.mem_filterMap.mpr ⟨c.2,h.2.1,?_⟩⟩
  simp [h.2.2.1,h.2.2.2]

end AwayCycle
end
-- === END W30AwayLightWitness.lean ===

-- === BEGIN W30AwayLightNormalise.lean ===
section
namespace AwayCycle
open AwayRoute
namespace PathsA
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def keys : List Key := [(117384,1150289,1517313,1401540),(107304,879368,1217776,1102003),(144705,84686,951412,1004164),(79941,1620101,680491,704627),(144705,951202,1620752,1644888),(79941,680281,1321166,1345302),(107304,280245,647269,735777),(117384,579782,918190,805994),(79941,84686,951412,1004164),(144705,384272,1250949,1074381),(117384,210028,351260,436632),(107304,1745443,52115,137046),(117384,879368,1217776,1102003),(107304,579782,918190,805994),(144705,1620101,680491,704627),(79941,1320564,381346,408618),(117384,1446298,1587530,1672461),(107304,1150289,1517313,1401540),(144705,1250347,85337,109473),(79941,951202,1620752,1644888),(144705,680281,1321166,1345302),(79941,384272,1250949,1074381),(107304,210028,351260,436632),(117384,280245,647269,735777),(117384,1745443,52115,137046),(107304,1446298,1587530,1672461),(79941,1250347,85337,109473),(144705,1320564,381346,408618)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def finalPairs : List Circle := [((3759210808353,736017724449),(3723272493696,1650950879886)),((3759210808353,368032139937),(1698202722510,1650950879886)),((873059920929,1697689318689),(3720052742805,1673507641995)),((873059920929,161286638625),(1653106614894,1673507641995)),((3759490073178,2566915306074),(3741145442496,1198524152448)),((3759490073178,3719761615521),(1217156298624,1198524152448)),((367830925938,1673612382834),(2873558378880,1705332252897)),((367830925938,368032139937),(1698202722510,1705332252897)),((3720052742805,1673507641995),(873059920929,1697689318689)),((3720052742805,3719761615521),(1217156298624,1697689318689)),((3745934025309,1673612382834),(2873558378880,2841348093696)),((3745934025309,3745430739603),(1423220355648,2841348093696)),((1698202722510,1650950879886),(3759210808353,368032139937)),((1698202722510,1705332252897),(367830925938,368032139937)),((1653106614894,1673507641995),(873059920929,161286638625)),((1653106614894,1702100019438),(2567089078848,161286638625)),((3723272493696,3745430739603),(1423220355648,736017724449)),((3723272493696,1650950879886),(3759210808353,736017724449)),((3741145442496,1702100019438),(2567089078848,2566915306074)),((3741145442496,1198524152448),(3759490073178,2566915306074)),((1217156298624,1198524152448),(3759490073178,3719761615521)),((1217156298624,1697689318689),(3720052742805,3719761615521)),((2873558378880,2841348093696),(3745934025309,1673612382834)),((2873558378880,1705332252897),(367830925938,1673612382834)),((1423220355648,2841348093696),(3745934025309,3745430739603)),((1423220355648,736017724449),(3723272493696,3745430739603)),((2567089078848,2566915306074),(3741145442496,1702100019438)),((2567089078848,161286638625),(1653106614894,1702100019438))]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem match_eq : cycles true short = finalPairs := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem ok : verify true finalPairs keys = true := by decide +kernel
end PathsA
namespace PathsB
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def keys : List Key := [(108648,1089886,1378398,1378188),(116040,723660,808332,807730),(78597,43932,381332,843024),(146049,1509130,1620738,473221),(146049,343077,680477,1139033),(78597,938672,1250984,1709099),(108648,452739,738115,737513),(116040,1688617,142569,141918),(116040,793877,1107477,1107267),(108648,1389472,1677984,1677333),(146049,1579347,85323,543438),(78597,343077,680477,1139033),(108648,793877,1107477,1107267),(116040,452739,738115,737513),(78597,1579347,85323,543438),(146049,1238209,1321201,173684),(78597,1238209,1321201,173684),(146049,639086,951398,1409954),(108648,723660,808332,807730),(116040,153202,438578,441504),(108648,1688617,142569,141918),(116040,1089886,1378398,1378188),(146049,43932,381332,843024),(78597,639086,951398,1409954),(146049,938672,1250984,1709099),(78597,1509130,1620738,473221),(116040,1389472,1677984,1677333),(108648,153202,438578,441504)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def finalPairs : List Circle := [((255084537393,2753564322033),(3738310325568,1209530891520)),((255084537393,2384886543921),(934850407680,1209530891520)),((323438323761,316168809201),(1766922433920,1759499042112)),((323438323761,2453740290225),(1484623135296,1759499042112)),((3759225799266,2804031709794),(3728642838669,2789873762445)),((3759225799266,2453740290225),(1484623135296,2789873762445)),((3715641713259,3719933595819),(2803077239382,2776240533654)),((3715641713259,2753564322033),(3738310325568,2776240533654)),((3759445774476,3719933595819),(2803077239382,2790442160730)),((3759445774476,934431080625),(2385641595456,2790442160730)),((3728642838669,3728526848172),(2804145267294,2804031709794)),((3728642838669,2789873762445),(3759225799266,2804031709794)),((2803077239382,2790442160730),(3759445774476,3719933595819)),((2803077239382,2776240533654),(3715641713259,3719933595819)),((2804145267294,2804031709794),(3728642838669,3728526848172)),((2804145267294,2777301693873),(3724231912128,3728526848172)),((3724231912128,3728526848172),(2804145267294,2777301693873)),((3724231912128,316168809201),(1766922433920,2777301693873)),((934850407680,1209530891520),(255084537393,2384886543921)),((934850407680,934431080625),(2385641595456,2384886543921)),((3738310325568,2776240533654),(3715641713259,2753564322033)),((3738310325568,1209530891520),(255084537393,2753564322033)),((1766922433920,1759499042112),(323438323761,316168809201)),((1766922433920,2777301693873),(3724231912128,316168809201)),((1484623135296,2789873762445),(3759225799266,2453740290225)),((1484623135296,1759499042112),(323438323761,2453740290225)),((2385641595456,2790442160730),(3759445774476,934431080625)),((2385641595456,2384886543921),(934850407680,934431080625))]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem match_eq : cycles false short = finalPairs := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem ok : verify false finalPairs keys = true := by decide +kernel
end PathsB

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem normalise {s : Bool} {c : Circle} (h : Conditions s c) :
    ∃ w, Isomorphism s c w := by
  have m := qualify h
  cases s
  · rw [PathsB.short_ok,PathsB.match_eq] at m
    exact verified PathsB.ok m
  rw [PathsA.short_ok,PathsA.match_eq] at m
  exact verified PathsA.ok m
end AwayCycle
end
-- === END W30AwayLightNormalise.lean ===

-- === BEGIN W30AwayLightLinear.lean ===
section
namespace AwayCycle
open AwayRoute

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def uid (i : Nat) : U := ⟨i%6,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def coords (s : Bool) (c : Circle) (code : Nat) :=
  let i := code % 7
  let t := word s c (uid (code/7))
  [i,7 + cy t i,14 + cz t i]

structure Distinct (s : Bool) (c : Circle) (V : Type) where
  act : Nat → V → V
  seed : V
  swap : ∀ i j v, act i (act j v) = act j (act i v)
  zero : ∀ code v, (coords s c code).foldr act v = v
  free : ∀ a b n, AwayRoute.diff a b → 0 < n → ∀ v, power act a n v ≠ power act b n v

variable {V : Type} {s : Bool} {c : Circle} (G : Distinct s c V)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem exchange {x y : List Nat} (p : List.Perm x y) (v : V) :
    x.foldr G.act v = y.foldr G.act v := by
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (G.act i) ih
  | swap i j l => exact G.swap j i _
  | trans _ _ h k => exact h.trans k

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem vanish (r : List Nat) (v : V) :
    (r.flatMap (coords s c)).foldr G.act v = v := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [List.flatMap_cons,List.foldr_append,ih,G.zero]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def read : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,m => if m == 0 then [] else (m%64-1) :: read n (m/64)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def proofOK (s : Bool) (c : Circle) (p : Nat) :=
  let i := p%16
  let j := (p/16)%16
  let n := (p/256)%16
  let r := (p/4096)%(2^144)
  let t := p/(2^156)
  decide (i < 14 ∧ j < 14 ∧ i / 7 = j / 7 ∧ i ≠ j ∧ 0 < n) &&
    AwayRoute.perm (List.replicate n j ++ (read 24 r).flatMap (coords s c))
         (List.replicate n i ++ (read 24 t).flatMap (coords s c))

include G in
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem contradict {p : Nat} (h : proofOK s c p = true) : False := by
  simp only [proofOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨u,v,e,d,n⟩,m⟩ := h
  have k := exchange G (perm_ok m) G.seed
  rw [List.foldr_append,List.foldr_append,vanish G,vanish G] at k
  exact G.free _ _ _ ⟨u,v,e,d⟩ n G.seed k.symm

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def acceptable (s : Bool) (x y : Path) : Bool :=
  x.1 == y.1 || x.2 == y.2 || (opposite s x.1 y.2 && opposite s y.1 x.2)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def validate (s : Bool) (x : Path) : List Path → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | y::ys,p::ps => (acceptable s x y || proofOK s (x,y) p) && validate s x ys ps

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def runChecks (s : Bool) (L : List Path) : List Path → List (List Nat) → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,r::rs => validate s x L r && runChecks s L xs rs

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem passed {x y : Path} {ys : List Path} {ps : List Nat} (h : validate s x ys ps = true)
    (m : y ∈ ys) (g : Distinct s (x,y) V) : acceptable s x y = true := by
  induction ys generalizing ps with
  | nil => simp at m
  | cons a l ih =>
    cases ps with
    | nil => simp [validate] at h
    | cons p ps =>
      rw [validate,Bool.and_eq_true,Bool.or_eq_true] at h
      rcases List.mem_cons.mp m with e|n
      · subst a
        exact h.1.resolve_right (fun r => contradict g r)
      exact ih h.2 n

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def Works (s : Bool) (L T : List Path) := ∀ x ∈ T, ∀ y ∈ L, ∀ W : Type,
    Distinct s (x,y) W → acceptable s x y = true

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem run_ok {xs ys : List Path} {rs : List (List Nat)} (h : runChecks s ys xs rs = true) :
    Works s ys xs := by
  induction xs generalizing rs with
  | nil => intro x m; simp at m
  | cons a l ih =>
    cases rs with
    | nil => simp [runChecks] at h
    | cons r rs =>
      rw [runChecks,Bool.and_eq_true] at h
      intro x m y n W g
      rcases List.mem_cons.mp m with e|n'
      · subst a
        exact passed h.1 n g
      exact ih h.2 _ n' _ n W g

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem combine {L M N : List Path} (h : Works s L M) (k : Works s L N) : Works s L (M++N) := by
  intro x m
  exact (List.mem_append.mp m).elim (h x) (k x)

end AwayCycle
end
-- === END W30AwayLightLinear.lean ===

-- === BEGIN W30AwayLightSumA.lean ===
section
namespace AwayCycle
open AwayRoute
namespace PathsA
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part0 : List Path := [(3759210808353,736017724449),(3759210808353,368032139937),(873059920929,1697689318689),(873059920929,161286638625)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part0_codes : List (List Nat) := [
  [0,0,2740315569995442971631909061343030661854873555383,3653754093327257295509212081790707549139831407065,1257712130251253618577108162598558969211486755837262753589143,2264140067782568164594670996783656700513225389502785,21009086036631729449177969470296568407554036372001,21009086036631729449177969470296568407554036372001,10583920825993399389333922367625187325282078058615138,9833257047519314377971554745421286459311299840590128,15375271256278098243799927631081431669846595998675537,15036750939531327855370999131703522615418790857675328,659394828099816787749195259006809886747039969391301201,4677170614868222063981342385900284733653898447385137,10549484193663789989323748043754309906631435403137377,10548844786697457719297033931639996532810335932649825,678482130827210713042367770652386587751435162960306786,0,12745207716048805261060009044306435608287017424920881,71552206045993639097054752381086823111512616790104245046665469110113,1735533194330447215366875738850586085841420046657,1735533194330447215366875738850586085841420046657,7216895085139998610089795703953005551060995108364849,3759621618181414575646591501860593300376158547063333,30326158974616235552726460278862872657860605116995,0,35989477819273484360765739005638469359027345842516,72892394161878783045408781031724615605339646071056],
  [0,0,1735533194330447215366875738850586085841420046657,1735533194330447215366875738850586085841420017985,126237203924456739559843277425868945822781182578976,7753405391736007476971057256683097012853769309455825474578242,21009086036631729449177969470296568407554034536993,0,7292619138724206017539224124348117965016918305280321,9874179093364579659681257920737342383861665951793456,11015794559824681201663111235692848957590406662533732,15036750939531327855370999131703522615418790740234816,0,769995334662617863805744924677145275774833596431663649,7292619138724206017539224124348117965016918305280321,12874367923247923806456259691397737120149109876728215,15451452029123971558411294702986767922246161896407618,466944292496083491480134040234729738718746748041921074,12745207716048805261060009044306435608287017426755889,14717504175626858749175881726057059543312697807442311,7274966234279420721409085532213553394533241641748768488286045615939,2740315569995442971631909061343030661854873555383,3587347112681034394163332152204161439434215263064596,3586707705714702124136618040089848065613115792577044,30326158974616235552726460278862872657860606952003,30326158974616235552726460278862872657860606980675,35989477819273484360765739005638469359027345842516,1735533194330447215366875738850586085841420017985],
  [1461501637330902918203684832716283019655932666295,3014347126994987268795099967477333728040360907073,0,0,12446421975066968795719743226318000498456107700490785,1926350501854463227624844339822105787595248229483074,40760928883548024106084714693202197875435913632037466695584488625953,2831659422328624404019639363387798350583369359654,0,799976853282381005814072478526393239943121582233752128,6030977850298304073399893192505786648298934292468068,6030338443331971803373179080391473274477834821980516,9453175277960946437806208958613008106512029343605030,9453175277960946437806208958613008106512029341770022,440579259677895668742901504504038216882597372555981366,10186849099901059702744458744636582182379306934141521,3233663716446955887958040422686820948677479822008578,12827599870853334913073741776750816063520120349925714,6109716251009506468118116712868376395982897658368613,108790528128819085973786789735318317275638484705841,70608797853549247235715523480605423387127249474115,0,188351023511020113583499882816310974158158311215460,2978036051782723607234802078640227790562196539696750629808091,247176464413588956041198197333141365699309595013426,3197034831661350133570560571566869105497352511843,222422280431296787864123285479009322053887238173217,181500234586031506154420110162953397503521126969889],
  [1096126227998177188652763624537212264741949571545,3014347126994987268795099967477333728040360907073,0,0,205889043158990948601944100808906370394029501993572,165606404280057936918955037607163819664762865717856,1918220898996810080142336342940121463298411635100,2831659422328624404019639363387798350583369359654,151208877619154212727433375129169581335066087433966160,10688418193062558947985485833164401561187477183394402,277852298840714398412572843708288742925601903568192756050418065774372,5420070165893986653590752932430380346082754371371450,7625110761216986431430562423791072351988642615685457,12027153692857666021060061139932516807192311761236272,0,127007597975034791760601394793314516509517313520726598,3233663716446955887958040422686820948677479823843586,7976145185733402676096609974549114579772251979657640,988797201506689005597180519634610230485967103468054,149073167007752097656775852937060868004905122550324,70608797853549247235715523480605423387127249474115,99656142895500942735013759530841548402788908233249,12243980454938355039957804108355240949694674489839022817994518,1166095618885394165861765035903504314307977519649045,9499760642650868968323951412655839627763568918790,8860353676318598941609839298342465806664098431238,169625533782717919944015170897133597968816676389382,0]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part0_ok : Works true short part0 :=
  run_ok (rs := part0_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part4 : List Path := [(3759490073178,2566915306074),(3759490073178,3719761615521),(367830925938,1673612382834),(367830925938,368032139937)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part4_codes : List (List Nat) := [
  [1345591057100835482091373831478523605518354389091487011350423,205523667749658222872393179600727299639115519365408,7208400106873012736877736785862842156009244996817441,126602579333789465289394198634048016577695163372132,0,0,2831659422328624404019639363387798350583369388326,224066469773294053647102430915815140451000160641381,240234331636267167179730694377739021355943916839508,199312285791001885470027519061683096805577805636180,1735533194330447215366875738850586085841420030330,2648971717662261539244178759298262973126377783556,7129661706161810342159513265500252408325281630916896,7129022299195478072132799153385939034504182160429344,10967656349645094586794777366515256385630489388040788,446945469466256748673164367905048300948530563985925,3105690979328168701182830269522101416768856695122,14121753985373934920466260983877941928493249615419809445925664868180,702717116352841077957750823469696171854124772123492867,0,513555233464659312798945058762133794923123577535345250,8666522021667587942083075597403468771182223040000532,11348834245431460704148775916948071950694502154916117,4332986979276794426744374607795600082524926515368245,10593420586636050258302246319037843164909842265579858,10593420586636050258302246319037843164909842263744850,0,46859396246922074814905644948965824317718346449414],
  [2265418881715232704648099221012283448155424212980033,13468314202945200423996806979594584469221017422963179319240514,2088120464336527544383514704743389364333413794964034,166885218212722476972383261835790567306961799352928,0,0,26032997914956708230503136082758791287621304746290,26672404881288978257217248197072165108720775233842,187437584987688299259622579795863297270873353191986,0,730750818665451459101842416358141509827966419356,2648971717662261539244178759298262973126377783556,250476117877921365926979824504933136162638456336925287929295785215824,3941304540472112444665787072627636233257136176333181,182139641552363776181134222277266771324620597105184,141857002673430764498145159075524220595353962693155,3105690979328168701182830269522101416768856695122,1552845489664084350591415134761050708384428483016,9209013160674352469033805861247344074540759517897253,53948501282647952601085005960358199872248170337026579,0,29747221638528531634253025624503135046699396306317826,6456457514466263185461940939430314542396267554169307,4332986979276794426744374607795600082524926517203253,6145705728828779952478882451874014865341924950159636,13166759594566437571529384388243038491769025212723555,117468194100471322050621168429571247704845586899540,46859396246922074814905644948965824317718346449414],
  [18451458171302649342321521013043073123156154507809,18451458171302649342321521013043073123156154536481,40760931737526048720343635028466767094166288831943422908701055653665,3197034831661350133570560571566869105497352495516,1552845489664084350591415134761050708384428470566,24114777015959898150360799739818669824322893398322,0,0,6937182893064777220945055342523534666502873935304794951534368,114362503121143153349438338160049146288076730163461,0,9134385233318143238773030204476768872849583956486,14691288490007235678080603129370211216647619948405280,418334565350752994057814707237982075949612980005593616,9114015554247843779350566347120785678263124003819797,6533095006573802407235246662845874633239475829629222,12874641954804923350753422882303871423215295948984898,14277226807380924245067021670201279283641348382024229,6533095006573802407235246662845874633239475829629222,12114843791097520196152282229895493788371667399242108,11985044176932069380729317470689878902688475478782230,13957340636510122868845190152440502837714155859440092,721385607517287366383425591680397613005699828512805382,0,5486477146540209554936632862016926455788371072791138,5487116553506541824963346974131239829609470543278690,1552845489664084350591415134761050708384428470566,1552845489664084350591415134761050708384428499238],
  [18451458171302649342321521013043073123156152672801,0,1552845489664084350591415134761050708384428499238,1552845489664084350591415134761050708384428499238,61657100324897466861717953880218189891734664143205,24114777015959898150360799739818669824322893398322,0,0,1503976528665832284263979423167099994914683558940966,486126796815523889535103705243009773016921354398154171762556,9134385233318143238773030204476768872849585791494,9134385233318143238773030204476768872849585791494,629831481636034950338338734480322869057751021296583232,0,9073093508402578497640863171804729753712757892616469,9824396693842995779029944906122943993504635581129024,14615107717161362363469236057464874964248054168142390,14277226807380924245067021670201279283641348499464741,9789960061513386379019770582252066574853992927486278,9789320654547054108993056470137753201032893456998726,11985044176932069380729317470689878902688475476947222,57858264881726647455322025475055683132280661274434168421889721370438,3917007075751486183650650812283728028055356501246486,610744178908641025045166222834746168053355827845046838,2999458079064678695315899928244036594777616599060995,6456731546023262729759104130336448845462453162226198,3471066388660894430733751477701172171682839830967,3197034831661350133570560571566869105497352495516]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part4_ok : Works true short part4 :=
  run_ok (rs := part4_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part8 : List Path := [(3720052742805,1673507641995),(3720052742805,3719761615521),(3745934025309,1673612382834),(3745934025309,3745430739603)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part8_codes : List (List Nat) := [
  [8004553123809022101569194098485037330966814119170402,12406596055449701691198692814626481786170483264721217,0,151332922570622673112615912879346375856359384235119184,76546148255206040340917993113515323154479475696212,105593493297157735840216229163751448170141134455346,12652091704273970167970805065435022122870122048812148796196640,1505255342598496824317407647395726742556882382418214,0,0,15437111044307662073526421045565739395115793305872,14797704077975392046812308931252365574016322818320,2923003274661805836407369665432566039311865119024,1370157784997721485815954530671515330927436906925,0,175562884184374713049217640530043497736168900747792,1187470080331358621040493926581979953470445359482,3105690979328168701182830269522101416768856695122,170264940749050189970729283011446971789916146524677,129982301870117178287740219809704421060649510248961,8448849621557616588703114287630787368942217569894915,175533562807775761809421179103087127308087051279147617,3181141001355376564335095499011079527658594228330955,283962083381167993926553780967518619888985615675014586967550945175349,3613745486005323828123386209495099301476750797844755,5737216021194792586840952541129813761348091719205305,155010517409408890761978322569970767772257348772421,1368878971065056945762526306442888583285237958193696],
  [9833257047519314377971554745421286459311300317577520,9833257047519314377971554745421286459311300315742512,464904584273483550094916022590070076229439435871621696,10526008823614162361200101356128804610628211679498850,76546148255206040340917993113515323154479475696212,0,193648966946344636661988240334907500104411066949893,574005723665105753049369374122974409323788987652378429523836,0,0,212191768969980467436697491649995340916295708197187,2648971717662261539244178759298262973126377812228,2923003274661805836407369665432566039311865119024,47607899465681519926951078146217767865051891406663141391505061062450,187437584987688299259622579795863297270873353191986,228359630832953580969325755111919221821239464395314,1552845489664084350591415134761050708384428454344,3105690979328168701182830269522101416768856695122,12826503744625336735885089013126278851255378674491954,2306432271412831167790190126630384140394519203484243,824302177877968887166086996612425099289963653065613905,0,6369498167045074461828821691883695702726739684778245,6370137574011406731855535803998009076547839155265797,3613745486005323828123386209495099301476750796009747,13207681640411702853239087563559094416319391323926883,114727878530475879078989259368228217042990710927938,6448236567756276856547045212246285450410703050678790],
  [4899227519890186126115914750171114984952871879275089,5738129459718124401164829844150261438235376795914852,11266442090626931052135043184503691495461399112470884,92081416426653175761781408131426859884860086246746038471867177232164,3014347126994987268795099967477333728040360919418,3288378683994531565958290873611636794225848254876,0,6576757367989063131916581747223273588451702092294,12879483178978581966669972588312244110717911470352,49782399521583880651313014614398390357030211699011,0,0,13855583585010958753165258595962631632470611692462612,13517063268264188364736330096584722578042806551462403,2482045875597526615707535452680481981079881219367011110524874,784735035394361685642991024866599213866507722170628,38821137241602108764785378369026267709610715038292,38821137241602108764785378369026267709610715038292,8354491422097440169046588885618542346485681528140131,9105155200571525180408956507822443212456459863605541,9029796522396650498689079008635509869255450979483940,9029157115430318228662364896521196495434351508996388,0,581180832444859187634309698308259150364066879750328869,562094169124431594611163900774796762733492793168003604,3198404989446347855056376526097540620828280134935140,1370157784997721485815954530671515330927436923140,1370157784997721485815954530671515330927436923140],
  [4726313607423473674605941288400369750189829124788800,4726953014389805944632655400514683124010928595276352,11266442090626931052135043184503691495461399114305892,15816188031490365017935501799051525303339045028479418,1370157784997721485815954530671515330927436923140,1370157784997721485815954530671515330927436894468,6576757367989063131916581747223273588451703955974,6576757367989063131916581747223273588451703927302,12879483178978581966669972588312244110717911470352,1370157784997721485815954530671515330927436894468,0,0,12114478415688187470422731308687314717616754000982560,13517063268264188364736330096584722578042806434021891,103127209284161837165747511008542720574471748206931,6120960394434469010764318710073675495468034613806519940454149,0,38821137241602108764785378369026267709610713203284,8395413467942705450756292060934598271036047639343459,5813853513302331808614258264545373852191300110270724,5813853513302331808614258264545373852191300110270724,11354680251980784315821590656278937082773125451239882,372303566500640541653233388398260249800973369046839909,13931124950890499797749911555753654511049078002266629,0,842971308449381507861788478935240853815359808927248980,3014347126994987268795099967477333728040360919418,27066990573945615080918826330980166583097673913098158354592537536262]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part8_ok : Works true short part8 :=
  run_ok (rs := part8_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part12 : List Path := [(1698202722510,1650950879886),(1698202722510,1705332252897),(1653106614894,1673507641995),(1653106614894,1702100019438)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part12_codes : List (List Nat) := [
  [654156806231622831690353252566354728404593092128445009,0,9453175277960946437806208958613008106512028866617638,10204478463401363719195290692931222346303906555130193,12365125946490437320894663257498157255487746450919712,64705235463860143276188388928071253121896639015478570350744896673616,4297088845309854123815996599092006380854627473383968,635069503504228906397180740920778027400197898559439424,1644189341997265782979145436805818397112924258608,1644189341997265782979145436805818397112924258608,3379539848623046635481245715052314947576887573062164,6836813315581630669924449917144727198261724134363680,0,0,2648971717662261539244178759298262973126377767341,3562410240994075863121481779745939860411335619016,24388808572959442447523990645952972890508378894898,0,66955043760221989940206311398814715837987419877638,30052127417616691255563269372728569591675119620419,893540760680045038117551614425437555513822515172594856122253,1884058298224200224429325209975378347713954415501616,15071735634974936343975499837386668640201810149904,15071735634974936343975499837386668640201810149904,14995189486719730303634581844273153317047325024674368,14656669169972959915205653344895244262619519885537846,10169402424105422049158402256946031553832164429164880,10170041831071754319185116369060344927653263899652432],
  [15071370259565603618245948916178489569446890922406449,442618967900495610128119522148697879371904677210059297,9494097323806211719515912133929064031062394977820966,6913176776132170347400592449654152986038746801795376,12365125946490437320894663257498157255487746452754720,14337422406068490809010535939248781190513426833441149,745710932112875247735440109766429472352541899227197968,0,2648971717662261539244178759298262973126377767341,47607902319659544541209998481482337083782266606569097604621628090162,3206625936156334183971272253281569712813844818575875,3207265343122666453997986365395883086634944289063427,0,0,1644189341997265782979145436805818397112924258608,1644189341997265782979145436805818397112924229936,24388808572959442447523990645952972890508380729906,24388808572959442447523990645952972890508380758578,1644189341997265782979145436805818397112924229936,30052127417616691255563269372728569591675119620419,120299853522799946454640807792959046055428956385558,7345294142400392348958056299603315839678321622380310213056305,15071735634974936343975499837386668640201808314896,0,13254723724363291290918768669112149776014566922986067,14656669169972959915205653344895244262619519768097334,12494286153689555866290913904589458767349838902727053,6913176776132170347400592449654152986038746801795376],
  [5472592880985565977213697856106121767101639965020513,12447518101294966972908395989942537710720849375924545,775651528686793124462057960440361380596279518918111798,0,5729634481451138527952770926060098043183626684367444,102853177727162292868584320102408417508286258483744,9073093508402578497640863171804729753712758367768853,9073093508402578497640863171804729753712758369603861,0,64671447451892454130513053847695523619775023252018,2569924802447108479221801121560446617386748852621235368286154,182413673109363320478297413183401074390806084993363,1370157784997721485815954530671515330927436878253,2923003274661805836407369665432566039311865119024,0,0,241239114011932162935995727700231465931957368791329,3105690979328168701182830269522101416768856723794,175562884184374713049217640530043497736168900747792,216484930029639994758920815846099422286535011951120,12066340205508600855554397439509722145656836726489616,1546268732296095287459498553013827434795977255481905,33913958302101086287526269448731167353983274371672987126402169992976,2740315569995442971631909061343030661854873571605,5650896080739936133234547405697508295499663318466899,5650256673773603863207833293583194921678563847979347,9806767330342691762579112957828303829580035960140352,416294857128153052672596689593322413460305667837157925],
  [5472592880985565977213697856106121767101639966855521,7596063416175034735931264187740836226972981005656471,10349258469349456289529843221672179132938572438037073,126883553023566331375418857043137721988224016719573574,608715431948321065431834732826331877686696129466885,143135816606095304551573383304150968237552896328227,11647071923299298080894715353124238454393040789070118,7245028991658618491265216636982793999189371641684288,93718792493844149629811289897931648635436682011152,64671447451892454130513053847695523619775023252018,786013849327026225696419249095225961508706545647876,11835869205643661957790068432985162951835282727313873785116421,1004782375664995756265033322492444576013453783496,2923003274661805836407369665432566039311865119024,0,0,44484456086259357572824657095801864410777453900133,43845049119927087546110544981488490589677983412581,0,205249636192658678575229988694592996572930031858277,199951692757334155496741631175996470626677275771475,159669053878401143813752567974253919897410641359446,1826877046663628647754606040895353774569915847051,2740315569995442971631909061343030661854873571605,271005328258580902591706480255273172935985925793567081354497493337875,5039988396335618713425407145622101993283483397370281,102723195425292175690296579882598713087225608801903157,0]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part12_ok : Works true short part12 :=
  run_ok (rs := part12_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part16 : List Path := [(3723272493696,3745430739603),(3723272493696,1650950879886),(3741145442496,1702100019438),(3741145442496,1198524152448)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part16_codes : List (List Nat) := [
  [683720152695404669101209777092841746093882040223162978,5057252384426590004146688172708563086453169421386306,8310555029125179900068090610335009088207275260125442,8309915622158847630041376498220695714386175789637890,1826877046663628647754606040895353774569915834706,1826877046663628647754606040895353774569915834706,7596976854698366550255141490761283903860266082366018,4139063980773450245785223176554558279354330048741942,3745097945660438727896942383835475237868327195002,2831659422328624404019639363387798350583369343432,36263509376273028657928929911772772425212831339092,0,26946436438288522554380439103206468174906262594098,26946436438288522554380439103206468174906262594098,78829744563535576150611250664634515372691872293153,41926828220930277465968208638548369126379572064613,0,0,1665823376967857812493131090257336922159355145588557331724200,2644221837340936104760016783591935053312496363503954,10213338817077682318136900532229564812110570814591297,8344991661454789300078264934205886506857917915603203,15416832709089695795536344918511800968218061831676497,15755353025836466183965273417889710022645866972676706,532571744706495022482017079423625800968754211186323971,0,78398993794287432562343766009673621359163009848554124139069472651010,13125289485607173201225354831114713961086288398922050],
  [0,794320659258205745157759442763177135121675667263525426,7672700908282573957704569911156396317816189279281490,13254449692806291746621605478206015472948380850729384,14121756839351959534725181319142511147223624815325765659042231895892,2831659422328624404019639363387798350583369343432,3967428882239402334328677939012439792233486237065765,3966789475273070064301963826898126418412386766578213,1826877046663628647754606040895353774569915806034,1826877046663628647754606040895353774569915834706,36263509376273028657928929911772772425212833174100,36263509376273028657928929911772772425212833202772,0,26946436438288522554380439103206468174906260759090,1826877046663628647754606040895353774569915806034,41926828220930277465968208638548369126379572064613,0,0,91252508480848250955342571742722921039767295762737,8161516641071622604984058213762878186029216996531340736100179,10254260862922947599846603707545620736660936925794625,7672700908282573957704569911156396317816189279281490,15416832709089695795536344918511800968218061714235985,11354314876571451590092039735070758012018212054843909,15831533798682339498576640489795046275045432870408787,491269617091671372832148558320761598065588818873782851,15056663899339961407631524337549281971561602668405144,13125289485607173201225354831114713961086288400757058],
  [7509743475720178282324859052308530761124552604918065,7509104068753846012298144940194217387303453134430513,11347738119203462526960123153323534738429760362041957,827027239024624688838510154713326653747801537987094,367644847343943622238594367533373008140442625761362435,9046603791225955882248421384211747123981494014001701,11687993969144563362604418528440294378943406900273446,4713068748835162366909720394603878435324197489369414,90978476923848706658179380836588617973581807903237,7588481876431380677043082572671120508808515970818610,8354491422097440169046588885618542346485682005127523,8354491422097440169046588885618542346485682003292515,229364413208618576725590788434411666397252916375814,2923003274661805836407369665432566039311865147696,52796746648578867920108114581875724085070570807824,0,1753702303817439676007396759137301558466222778842781589485480,170538972306049734267892473917581274856101632549169,0,0,205249636192658678575229988694592996572930031858277,246171682037923960284933164010648921123296143061605,2740315569995442971631909061343030661854873571605,1826877046663628647754606040895353774569915818379,3197034831661350133570560571566869105497352483171,20968724567507430741332624436893511918109227390045484141846237304677,0,727042440948428959309765341555728031200966842955354644],
  [257323088460054861747846187957948706152254434111550962625216357652321,4321386310030480384831132859435914586056407150334343,188076991954020569286336691910176671091972823327281,147794353075087557603347628708434120362706188915252,0,54072546234116412986267543710534994393541467138179603,6836539284024631125627286726238592895195538528170364,4713068748835162366909720394603878435324197491204422,131261115802781718341168444038331168702848443884033,2468202233894895484548860491551667717132684768965203,6525787498387147892644228238682293218141195924160805,10927830430027827482273726954823737673344865069711620,32609755282945771362419717829982064876073001455939,31970348316613501335705605715668691054973530968387,52796746648578867920108114581875724085070570807824,123405544502128115155823638062481147472197813121637,2645500651273600644813445007820561800954695186981202,13876425452280815552009807936674365642396465110038694580762451,0,0,0,193374935389345092364825049428773197038225579414083,2740315569995442971631909061343030661854873571605,822094670998632891489572718402909198556462207405,3197034831661350133570560571566869105497352483171,1644189341997265782979145436805818397112924271065,78273825878235833953099524046390059219090241168888356,9589094930232720409199151648055622427340030491898422]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part16_ok : Works true short part16 :=
  run_ok (rs := part16_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part20 : List Path := [(1217156298624,1198524152448),(1217156298624,1697689318689),(2873558378880,2841348093696),(2873558378880,1705332252897)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part20_codes : List (List Nat) := [
  [3014347126994987268795099967477333728040360907073,7274963380301396107150165196948984175802866441842812275169478588227,193374935389345092364825049428773197038225579414083,234296981234610374074528224744829121588591690617411,848627502473556768518101514698456958636805723897475682,0,6748940529637110131967453366577660681704911186456854,6749579936603442401994167478691974055526010656944406,8286440252109220001917729810595190418382952065999363,489229908869071431446930540676101935576281506703483473,3952905209718426486579028820987321729725655541367076,10968752475873092763983430130139793597895231180914948,981419687529626901631817283305402191820690148426819113883533,199586317348001429767190709967817399871763293171990,6828318337314644796712390999054563803209974022816272,120665228932132672184191729001138116810342937150035,10213338817077682318136900532229564812110571291578689,10213338817077682318136900532229564812110571289743681,82483498656862833446120462746425222921831701918309,0,0,0,2740315569995442971631909061343030661854873600277,218129119371637260541899961282905240683647934419284,1644189341997265782979145436805818397112924242393,3197034831661350133570560571566869105497352483171,2686514040971199107955535913438662493193790177485412,13206585514183704676050434799934557204054649648493123],
  [3014347126994987268795099967477333728040360907073,1461501637330902918203684832716283019655932694967,0,181500234586031506154420110162953397503521126969889,8828931391115984528868460074439065721741488543896084,29623176687060071249070487874326340525406099505164802,3561222770913744504500441285819357880457865202332124,243629147295787870106113461051917566173022478595880886000440609912646,175657607759244222194603716853263921829380348080300641,0,3952905209718426486579028820987321729725655543202084,6076375744907895245296595152622036189596996580168138,1885337112156864764482753434204005095356153238978864,13060202953609585295983806022514803296045569735887664057718577,1708038694778159604218168917935111011534142820962865,160947867811065683867180792202880667539609574994518,5765623959270412012313536665065736512542653976158467,12786677825008069631364038601434760138969754238722386,82483498656862833446120462746425222921831701918309,111530843698814528945418698796661347937493360677443,0,0,20735054479632185152014778564162265341368549040417,21374461445964455178728890678475639162468019527969,1278813932664540053428224228626747642198941147531,3197034831661350133570560571566869105497352483171,135919652271773971392942689442614320828001736471058,176202291150706983075931752644356871557268372746774],
  [12494560185246555410588077095495593070416024974983729,13897145037822556304901675883393000930842077408023060,109064559685818630270949980641452620341823974429028,6529071643729162092932054385443753493327426376331668973332246,6193935282860699748779604051353652204990571084271893,11734762021539152255986936443087215435572396425241051,394009240755165112705800189151950216602770909291201030,14311206720448867737915257342561932863848348976267798,13577258866951754928679844365632224484914884885438923,11605601814340033710590685795995913923710303977103621,0,699679933262762795330858790926707646203902288268444261,12514107769645856237119051380133173355803928285712,12514107769645856237119051380133173355803928314384,33913961156079110901785189783995736572713649571578943339518737020688,3105690979328168701182830269522101416768856707467,5106395376981841614771287075208648102989100098789969,5107034783948173884798001187322961476810199569277521,1461501637330902918203684832716283019655932711189,1461501637330902918203684832716283019655932682517,1461501637330902918203684832716283019655932682517,18816833580635375071872442221222143878070137692449,0,0,0,44758487643258901869987848001936167476962939425381,6193935282860699748779604051353652204990571084271893,8734573191655808109211934672426820699284952502141188],
  [14235665354569326693330604382770909985269882666463781,13897145037822556304901675883393000930842077525463572,2890157124933141743720536409760263154255328906442526372046811,1164816804952729625808336811674877566665778696171797,9409878291955018438854424795443788222054721953485109,9409238884988686168827710683329474848233622482997557,0,605506157040447068986324216394291009710908950582190646,98191200967106771275762345390656736848243798353567869389000056633141,11605601814340033710590685795995913923710303975268613,586418854313053143693151704748714308706513757013185061,3536925306193118243485305025475449675256085527245317,12514107769645856237119051380133173355803926450704,0,1461501637330902918203684832716283019655932711189,1461501637330902918203684832716283019655932711189,5279309289448554066281260536979393337752142853276258,6076649776464894789593758343528170492663182188225029,3105690979328168701182830269522101416768856707467,3379722536327712998346021175656404482954344042925,55719749923240673756515484247308290124382437921108,18816833580635375071872442221222143878070137692449,0,0,44758487643258901869987848001936167476962941260389,44758487643258901869987848001936167476962941260389,9444314924284627838864599119314665640705364608962870,8693651145810542827502231497110764774734586390937860]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part20_ok : Works true short part20 :=
  run_ok (rs := part20_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part24 : List Path := [(1423220355648,2841348093696),(1423220355648,736017724449),(2567089078848,2566915306074),(2567089078848,161286638625)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part24_codes : List (List Nat) := [
  [32883786839945315659582908736116367942258488816195,32883786839945315659582908736116367942258488816195,84767094965192369255813720297544415140044098515250,6942132777321788861467502955402344343365687083270,10593420586636050258302246319037843164909841788592466,8725073431013157240243610721014164859657188889604372,15796914478648063735701690705320079321017332805677666,13475501815452590812999912809154353279671340718461443,8689997391717215570206722285028974067185446763639059,8690636798683547840233436397143287441006546234126611,556856147256237638552321894334341604391045915905147412,0,4519145750331818185950568963362836632153600905273920,7977058624256734490420487277569562256659537056367187,10886360321068563111969697397695413142662128138469715,85234445844519679940915044678411289895244108472120363775946604795667,537809766574688978540859085864080959311201088449180163,5437334153984957944312033959516841439252440395387475,1918220898996810080142336342940121463298411622755,1918220898996810080142336342940121463298411622755,2923003274661805836407369665432566039311865131481,3836441797993620160284672685880242926596822983051,0,42200859777929821763131399544682672192565057561189,0,0,405292672802326015504359350172634234888336218657123,2073934626303472940506132047337118095334802832664072593246137],
  [0,32883786839945315659582908736116367942258486981187,1918220898996810080142336342940121463298411594083,6942132777321788861467502955402344343365687083270,10634342632481315540011949494353899089460207899795794,8052782677840941897869915697964674670615460253282659,15796914478648063735701690705320079321017332688237154,11734396646129819530257385521879036364817483028845078,11015520528267681657365948044786714654524220590277049,8052782677840941897869915697964674670615460253282659,13592604634143729409320983056375745456621272609956452,515594941687259254184163076406793457412430889705644628,4346231837865105734440595501592091397390558152651318,4346871244831438004467309613706404771211657623138870,10886360321068563111969697397695413142662128140304723,15436106261931997077770156012243246950539774054478249,0,818645983853793626509773960849208994468517738095387203,20968727421485455355591544772158081136839602589951440354962804332389,2923003274661805836407369665432566039311865131481,1918220898996810080142336342940121463298411622755,1918220898996810080142336342940121463298411594083,42200859777929821763131399544682672192565059424869,42200859777929821763131399544682672192565059396197,0,0,8569627890407237732997059170842659359204664683606855997622116,97189858882505044060545041375632820807119521984834],
  [38547105684602564467622187462891964643425227678036,37907698718270294440908075348578590822325757190484,58734097050235661025310584214785623852422797029921,87781442092187356524608820265021748868084457652742,0,199312285791001885470027519061683096805577805636180,2831659422328624404019639363387798350583369359654,913438523331814323877303020447676887284957995447,153731703476744350708550098341344020130058415137349,194014342355677362391539161543086570859325049549378,2648971717662261539244178759298262973126377783556,1735533194330447215366875738850586085841420059002,5093150518393530307075066181412156788123468463370576,7215981646616666795765918400932557874173710031655309,9969176699791088349364497434863900780139301464035904,102599150473823715305114042132421918565932312000750133,264169876208348655213135201586535504399904827170000841717620361193218,4660546033743583043286775470928137014305312011297176,0,78397870829704294338282061796566853740383537970041380,2848284003453263424714206278359946069931955742966372,137198466204438511446370913671241068470200670106130,11307912199586195422439072741632016026144136043712789,6864947222100250551099870850174515646390100669518134,406571486734990555557787574401260982530535042134371,14284536701616430680022808893754146815571912797114209842284388,0,0],
  [235301763610275369830793258067321566164605142569232,3014347126994987268795099967477333728040360935745,58734097050235661025310584214785623852422797029921,0,169625533782717919944015170897133597968816676389382,210547579627983201653718346213189522519182787592710,2831659422328624404019639363387798350583369359654,1918220898996810080142336342940121463298411606428,1207109008582992629003855941521605006547072392712736,11686258435950232915389051652701443792857565754352134,2648971717662261539244178759298262973126377783556,27066987719967590466659905995715597364367298713192202141475970508550,5093150518393530307075066181412156788123468461535568,12068075738702931302769764315248572731742677872439600,751367126137050508391753145529645577173987814199288357,0,7889825245278546222490204839116809113923823578919234,7889185838312213952463490727002495740102724108431682,391970171939531503590608885619404867487284696593224212,9426685560784323822413767171020025476780764988002870,7968563645989748617208428359479398861607786944819779,96915827325505499763381850469498517740934034125334,8693651145810542827502231497110764774734586866090244,8693651145810542827502231497110764774734586867925252,2161813553153054804020397716217082731641670465918296851007417,176476322707706527373094943550491174623453858771266,0,0]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part24_ok : Works true short part24 :=
  run_ok (rs := part24_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem all_ok : Works true short short :=
  combine (combine (combine (combine (combine (combine (part0_ok) part4_ok) part8_ok) part12_ok) part16_ok) part20_ok) part24_ok
end PathsA
end AwayCycle
end
-- === END W30AwayLightSumA.lean ===

-- === BEGIN W30AwayLightSumB.lean ===
section
namespace AwayCycle
open AwayRoute
namespace PathsB
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part0 : List Path := [(255084537393,2753564322033),(255084537393,2384886543921),(323438323761,316168809201),(323438323761,2453740290225)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part0_codes : List (List Nat) := [
  [0,0,3653754093327257295509212081790707549139831402819,2831659422328624404019639363387798350583369339169,3471066388660894430733751477701172171682839826721,2831659422328624404019639363387798350583369339169,143135816606095304551573383304150968237552897630753,0,120025821965800402157477616886824742989243469533776,143775223572427574578287495418464342058652368118305,8765405943159972667226340696045563605183813318527097204907908667135777,10284404334192897472534554707220394073941340436103457,135280245305441701366228577328300947006902263616016,616936378658307394346730460010360969672260661375569,3685779726857569598429289482564192636822408386832472404494298,1896846437550845624963607452261645824135943872987456,32609755282945771362419717829982064876072999178560,1004782375664995756265033322492444576013453754839,504925797047038996518411401667360501833565155885355617,11683518120380237472417419743640100762195710640210533,553453680100678963377311328313476052753598169385693715,0,4250777512176931137595417335955309162669280456085975,4250777512176931137595417335955309162669280456085975,2276197456290548113669851396653566035425386785997258,1896846437550845624963607452261645824135943778009394,135280245305441701366228577328300947006902263616016,159669053878401143813752567974253919897410638991956],
  [0,0,3653754093327257295509212081790707549139831402819,2831659422328624404019639363387798350583369339169,3471066388660894430733751477701172171682839826721,2831659422328624404019639363387798350583369339169,161587274777397953893894904317194041360709046784596,26946436438288522554380439103206468174906264162865,7345872604634450792621270890440217527545631133405763,832051150902949667619835321325788876627868491780706,7965731986567419992804408720116011063257203871699296,12413172812817690754330609396373705059758934877544754,194653749322009632418253273657399944680424519266886,12038206298989980974378976506479933697528460006945330,1735533194330447215366875738850586085841420022082,35104051629476457118387364892837550364660868796518514561443968869,232261375817476248767956835626975476264784869250431136420592741521319,1004782375664995756265033322492444576013453754839,0,794334086804498722828320439117577715971918736927789618,7325868300973484058928357954292413403714090804040208,518226740760682877614118361869307304060076335761326676,7336920907105799012247273320839830294050238547919168,7336920907105799012247273320839830294050238547919168,12413172812817690754330609396373705059758934877544754,2633077887356287970008713686742473395287619980276035,42200859777929821763131399544682672192565057294948,0],
  [1096126227998177188652763624537212264741949538627,1096126227998177188652763624537212264741949567299,0,0,135280245305441701366228577328300947006902263616016,135280245305441701366228577328300947006902265451024,1278813932664540053428224228626747642198941143397,1278813932664540053428224228626747642198941114725,3105690979328168701182830269522101416768856727891,15476335755941259599584472095776984784575608407131676985366395,143775223572427574578287495418464342058652368118305,143775223572427574578287495418464342058652368118305,7206025166712350019635655798009678196102304008360208,6957478544513763342108641646145865315072067408236833,135280245305441701366228577328300947006902263616016,7681743949663558919510955211058828319000310330049105,120665228932132672184191729001138116810342933746260,0,11389847635129059167290866822566172642933596443402684,11651730459768290333946489598528521606518194331271461,2655731162734916965240870801649575782092286895194452,774230492376045820918402040131450929662730570994021,0,303206052683943781216372862764985507823859097874735665,15160887234852121421985924612182361904400816289096257,914544880071273817386383209866043113530837406622183958,109765158414892830759745514361937531143195788003478472432945697146842,6942132777321788861467502955402344343365688303875],
  [1552845489664084350591415134761050708384428478753,1552845489664084350591415134761050708384428450081,0,0,94358199460176419656525402012245022456536152412688,0,1278813932664540053428224228626747642198941143397,1278813932664540053428224228626747642198941114725,48477128208216890034793388894714571593755936614168232175404599046,2275649393176549025075525014841297429293015909568849,12114478415688187470422731308687314717616753412182561,10598992561628374325677897867462573993922280205881954,14459090100699894933559620247255515483120732895248256740287847185340176,12862036503182944313083916100621693482170763126067542,94358199460176419656525402012245022456536152412688,6456731546023262729759104130336448845462453034041872,161587274777397953893894904317194041360709044949588,161587274777397953893894904317194041360709044949588,11390487042095391437317580934680486016754695913890236,11651730459768290333946489598528521606518194331300133,416710654343973694552825637928230195979398256656764,8098363260155199432631393118685013747290979800727892,839246945558200701319043551329969540842832848245523041,5363162945890414621213196954256490076004901550309987,287746836427371489236208610986324934648071009275851334,0,3836441797993620160284672685880242926596823011738,3197034831661350133570560571566869105497352524186]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part0_ok : Works false short part0 :=
  run_ok (rs := part0_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part4 : List Path := [(3759225799266,2804031709794),(3759225799266,2453740290225),(3715641713259,3719933595819),(3715641713259,2753564322033)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part4_codes : List (List Nat) := [
  [913438523331814323877303020447676887284957991201,913438523331814323877303020447676887284957962529,137837873170770781473085025785554442291300140061200,137837873170770781473085025785554442291300140061200,0,0,755961721909409534440855979722497391917031485915412,53491998553494944231950141081150770093806221736750922366731712306,12791336361477061884415812846839043291094907780952401,12489170897958897706077201007674951776781043252339064,193064548979116941857571541862425076431926157067252226,0,2831659422328624404019639363387798350583369372109,3471066388660894430733751477701172171682839859661,0,112170250665146798972132810910974721758592831078979,9079304890361234835043228832343773956546295899669029,13254723724363291290918768669112149776014566334186068,1516033917173812233339159823037009329826845065621928,6578675588888059941996724083566213709914995375239440,12707014519081140854522223688676689206271224391188905110260078821316419,11383270877761070104158950240818949369345144931029266,7596976854698366550255141490761283903860265956045379,112170250665146798972132810910974721758592831078979,744565297516912486210433196318183996000509103141073444,3842835867656942860551813807023376664807817656168998,1826877046663628647754606040895353774569915814228,1826877046663628647754606040895353774569915842900],
  [913438523331814323877303020447676887284957991201,913438523331814323877303020447676887284957962529,96915827325505499763381850469498517740934028857872,0,0,0,16656032506329304238846071393156521248510688453915113509996455,2740315569995442971631909061343030661854873604374,12791336361477061884415812846839043291094907780923729,12488531490992565436050486895560638402959943781851512,13641199563584981931351255577063561867024831982883332,984901842923940483413005760903911112400140187881452098,24114777015959898150360799739818669824322894647606,130305887328151071572932543664348159605926729934477838255016371845021,153092296510412080681835986227030646308958944117315,153092296510412080681835986227030646308958942282307,161587274777397953893894904317194041360709046784596,161587274777397953893894904317194041360709046784596,1136043491467777474606201766530775744716302469706000,1913836394084817371387725288441972614239444022481185,5726620134324143540683975826092620709455586223587651,8097723853188867162604679006570700373469880330240340,6162056278396419428876286175940028281624326023836180,153092296510412080681835986227030646308958942282307,0,205946315754403853360051207708288439734862280130843236,730750818665451459101842416358141509827966443782,730750818665451459101842416358141509827966415110],
  [141857002673430764498145159075524220595353960325665,159029646912068873787038455859940546076311168504404,3197034831661350133570560571566869105497352491365,3836441797993620160284672685880242926596822978917,757240535842074074494284203951124139559230423335188,5273587726540307319858624455313807098616880194170733242468263,0,0,0,166885218212722476972383261835790567306961802519141,730750818665451459101842416358141509827966390699,15437111044307662073526421045565739395115792863508,648135328141967178485921683325261597595921914490143312,0,3152093656313424868835797262960843402642933117637035,3152093656313424868835797262960843402642933117637035,3379722536327712998346021175656404482954344038672,3197034831661350133570560571566869105497352491365,167524625179054746999097373950103941128061273006693,102213770760830022841870207988095043687186792731172,431949823260275352462367847409264923793038943507239477,13162283745802111681342385603442844875021328952660530,1136591554581776563200528148343044350848673334509975,757240535842074074494284203951124139559230328357126,7450787774224181171975941638300335664649062089607710543876909904303973,9185081071363058933748220522111614940093893625332069,2095702004080181603271696319813105082497878975689253,159029646912068873787038455859940546076311168504404],
  [0,24388808572959442447523990645952972890508378628657,3197034831661350133570560571566869105497352491365,3836441797993620160284672685880242926596822978917,30089180608535486099155832764253257097418798240326724742794999602,1461501637330902918203684832716283019655932686614,0,0,9134385233318143238773030204476768872849587360261,143775223572427574578287495418464342058652368118305,730750818665451459101842416358141509827966390699,212469348621717867103010569757344254722332850696103137879601410496379,6227184445109977790168737881297947643687743465591380,445250766973919233558074807611211726019550123265741345,6197315005397027461777950072529308609473525098266900,6197315005397027461777950072529308609473525098266900,3379722536327712998346021175656404482954344038672,3197034831661350133570560571566869105497352491365,2310816776324823876544801181128532989453486806094390,6206266702925679242151947642129695842968917681918480,0,721358752424701411042303598971596451305213624021996038,11273566911108919203861286148063183375182221427892486,1533754624526449431222379501633694261440173286916368,6826126084858648442335085471805489378680490422047028,11273566911108919203861286148063183375182221427892486,10897960990314877153882939146055098639130647204217350,176841698117039253102645864758670245378367840600595]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part4_ok : Works false short part4 :=
  run_ok (rs := part4_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part8 : List Path := [(3759445774476,3719933595819),(3759445774476,934431080625),(3728642838669,3728526848172),(3728642838669,2789873762445)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part8_codes : List (List Nat) := [
  [200591099723666425523455743290309844447776743625296,12417648661582016644517608181173898676506631510430275,1826877046663628647754606040895353774569915810131,25074310263257431901999080577817058597368513117744034551467886342,7717002676664166952412619107648108646849509521920337,7717002676664166952412619107648108646849509521920337,0,6576757367989063131916581747223273588451701826053,0,0,2923003274661805836407369665432566039311865127218,3745097945660438727896942383835475237868327190868,0,818659411400086604180334957203609575318760807759651395,394148722817677880753056253323172576863459835429204,12793254582376058694495955183181983412558205851545923,2923003274661805836407369665432566039311865127218,3562410240994075863121481779745939860411335614770,167524625179054746999097373950103941128061273006693,32883786839945315659582908736116367942258490384962,1170571467649720056048763820703697931055673884090883,7725954374192818732786616677248495880344902107406932,5726802822028809903548751286696710244833043728687361,12793254582376058694495955183181983412558205851545923,1096126227998177188652763624537212264741949542776,239108346398912288882018503345866085991838141553864027190515403859896,374935365574064165083188673860774096448618807588164197,7705950070531851999093703741100691756513361778041377],
  [141217595707098494471431046961210846774254489838113,997018148216675334512076246818639322471531635376738,4093890976152262680597025157934270634681800147387296717838203,2276928207109213565128953239069924176935214846988625,4630859281735299077760763122763587515468551430087032,4630859281735299077760763122763587515468551430087032,165606404280057936918955037607163819664762865214053,141217595707098494471431046961210846774254489838113,0,0,2923003274661805836407369665432566039311865127218,3745097945660438727896942383835475237868327190868,361593499814575018705772010483511238297557269117182466,12022038437127007860846348243018009816623516032520710,2276928207109213565128953239069924176935214752010563,2656279225848916053835197183461844388224657759998427,2923003274661805836407369665432566039311865127218,3562410240994075863121481779745939860411335614770,149073167007752097656775852937060868004905123852850,0,149712573974084367683489965051374241826004594340402,125963172367457195262680086519734642756595695755873,9203612060416516399761879300890893265951623626405185153135553798858546,10663846696784933142673186381914359052919511822176562,1096126227998177188652763624537212264741949542776,38547105684602564467622187462891964643425225400657,0,575159993762169866699904843179280332929216801584349732],
  [14897296217956438666094519445134512873861829091012031314694392846546721,13242118272741312253249261887429971834970034100040032,100295549861833212761727871645154922223888378634785,6836813315581630669924449917144727198261724008043041,695914648325736723506404160146120277306824961477349890,3083311735506539250247836345521133333030375296094724,2648971717662261539244178759298262973126377796011,3288378683994531565958290873611636794225848283563,1644189341997265782979145436805818397112924238130,1644189341997265782979145436805818397112924266802,0,0,11729646765808494095773223546172708445003600774853069,12031172822360326004085121273222486585496365832978742,0,312072161022959370588223129072356793994913072474079824,0,100295549861833212761727871645154922223888378634785,730750818665451459101842416358141509827966443782,730750818665451459101842416358141509827966415110,2655731162734916965240870801649575782092286883570018,50148751885495575536485042471706460481552202725623893378147309328,12494560185246555410588077095495593070416024386183730,8319141351244498954712537258727217250947753951666691,167524625179054746999097373950103941128061271171685,167524625179054746999097373950103941128061271171685,5859434095616589343375735685265712928866819540275557,755870378057076353008468249420452624228303117619597],
  [7586106936270717959801001584817956548901574982361377,7337560314072131282273987432954143667871338382238002,141217595707098494471431046961210846774254489838113,8061825719221926859676300997867106671799581304050274,0,324912366345434684538966377630789787999477737472143938,12879483178978581966669972588312244110717914525972,116612126140945036979672130269668913573323544335912235572121994286971,1187470080331358621040493926581979953470445355348,1187470080331358621040493926581979953470445326676,0,0,11729007358842161825746509434058395071182501304365517,12031172822360326004085121273222486585496365832950070,938870204666861698738397727952074972877679477452182048,15540969004410489362151270398990640257200087263097426,141217595707098494471431046961210846774254491673121,141217595707098494471431046961210846774254489838113,730750818665451459101842416358141509827966443782,730750818665451459101842416358141509827966415110,15884436277808088666375464544427575905586770763033336844232588,3197034831661350133570560571566869105497352515940,149712573974084367683489965051374241826004594340402,149712573974084367683489965051374241826004594340402,0,126602579333789465289394198634048016577695159968357,1153672854968081491057033714825415908640902074507526,416801998196306875985213368230274963668126634742117]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part8_ok : Works false short part8 :=
  run_ok (rs := part8_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part12 : List Path := [(2803077239382,2790442160730),(2803077239382,2776240533654),(2804145267294,2804031709794),(2804145267294,2777301693873)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part12_codes : List (List Nat) := [
  [137837873170770781473085025785554442291300141896208,114088471564143609052275147253914843221891245175366,9904322564634529532369208920412115721142069462102288,8327199825903428934691441498166566214442717122763322630501363005929232,913438523331814323877303020447676887284957966797,26672404881288978257217248197072165108720772985142,480600472451451115166396883581328642486723085053493840,11303436350821869532252073956831822409396439666209364,0,529128355505091082025296810227444193406756098553831938,3871335149584895467456785661261344183691108952601037,3871335149584895467456785661261344183691108952601037,0,0,3562410240994075863121481779745939860411335614770,2740315569995442971631909061343030661854873551120,1516764667992477684798261665453367471336672804008225,1896115686732180173504505609845287682626115811996089,129342894903784908261026107695391047239550039257606,2855865543196917483602387893429661788096420921827904,153731703476744350708550098341344020130058412769859,129342894903784908261026107695391047239550039257606,3379722536327712998346021175656404482954344038672,2740315569995442971631909061343030661854873551120,1516764667992477684798261665453367471336672899014966,3277668477522593877382620795511125575761274199678846179833801,0,137198466204438511446370913671241068470200671408656],
  [451969381344581727454489534517510523828597517779537,6966430242042415122482639215746252548567459629920818,12033091043259322814165263609565426706959663903543585,7585650217009052052639062933307732710457932897726806,913438523331814323877303020447676887284957966797,226163109808923901696270983152023500754936036294668740562495788054429,0,770008762208910841476305921031545856625076666095927841,493901416165094996262103843783275444713234264929464899,6945786531415116118763012167484135050914819831902726,6956839137547431072081927534031551941250967573946678,6956839137547431072081927534031551941250967573946678,0,0,3562410240994075863121481779745939860411335614770,2740315569995442971631909061343030661854873551120,2252996117797920029843367899934195042488349006274866,12033091043259322814165263609565426706959663903543585,188716398920352839313050804024490044913072293044789,11658124529431613034213630719671655344729189032944161,0,36263509376273028657928929911772772425212831072851,3379722536327712998346021175656404482954344038672,2740315569995442971631909061343030661854873551120,33432427952197771616695711315845661476864602160357436698023962452,1644189341997265782979145436805818397112924234033,21009086036631729449177969470296568407554037940768,155649924375741160788692434684284141593356820562499],
  [15068224506646566517416736420406906786716216646576852672022490,3014347126994987268795099967477333728040360939842,137837873170770781473085025785554442291300141896208,137837873170770781473085025785554442291300141896208,0,114727878530475879078989259368228217042990707524163,11009765865570691227125521035757894290134325469401515,11271648690209922393781143811720243253718923357270292,394148722817677880753056253323172576863459596992852,2275649393176549025075525014841297429293015921193283,0,278880728088355899864358344678953648477017027042873888,1004782375664995756265033322492444576013453750578,1004782375664995756265033322492444576013453779250,0,0,890219555475685936034368691780011254183995335790322181,14780805465293753481820578825374083551601545315095088,6825943397153982079470310011201399843303033034387718,6578036181921727671970009971451900336093895904751888,41926828220930277465968208638548369126379573285218,102918187832759334938879150908921961153579810228852797737025124710345,129342894903784908261026107695391047239550039257606,129342894903784908261026107695391047239550041092614,7302301587071523249372323536364863340022138826564160,129342894903784908261026107695391047239550039257606,1187470080331358621040493926581979953470445326676,1187470080331358621040493926581979953470445355348],
  [1895567623618181084910179228033019076493744935567680,58506869574435915251181673209735063361048292292942712185380681573,10218910792070006385512552080654295641123009231880785,11734396646129819530257385521879036364817482438181392,155649924375741160788692434684284141593356818727491,155649924375741160788692434684284141593356818727491,11010405272537023497152235147872207663955424939889067,11271648690209922393781143811720243253718923357298964,7718281490596831492466047331876735394491708826726723,2655639818882583783808483071347531014403558517109211,814922260369579152237055747356051994869811876884177488,4983081176332046681047851167448211723205630576308818,1461501637330902918203684832716283019655932690704,1461501637330902918203684832716283019655932662032,0,0,0,266040522765880585913615096120520654472452369562837557,14020883983443351201065003688255451104062625762686232915163489813481222,12481954733624576372918570313813415129371492152066373,3105690979328168701182830269522101416768856736137,3745097945660438727896942383835475237868327223689,88420849058519626551322932379335122689183928054278,0,6076649776464894789593758343528170492663182061904390,88420849058519626551322932379335122689183928054278,1187470080331358621040493926581979953470445326676,1187470080331358621040493926581979953470445355348]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part12_ok : Works false short part12 :=
  run_ok (rs := part12_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part16 : List Path := [(3724231912128,3728526848172),(3724231912128,316168809201),(934850407680,1209530891520),(934850407680,934431080625)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part16_codes : List (List Nat) := [
  [30052127417616691255563269372728569591675120841024,136404153336703418644618396139300135115775562890240234113113325311911,159029646912068873787038455859940546076311170339412,159029646912068873787038455859940546076311168504404,6542138047954787369041631962748306634423596997837349,159029646912068873787038455859940546076311168504404,822094670998632891489572718402909198556462174480,822094670998632891489572718402909198556462203152,1004782375664995756265033322492444576013453750578,1004782375664995756265033322492444576013453779250,0,102853177727162292868584320102408417508286255079969,1515485854059813144744833441224740723694473973190945,2252996117797920029843367899934195042488348767838514,230230078897180137160329308506889929783332885381014021,0,0,0,17064143585429208650555500437871093106893490011467606163810232,2831659422328624404019639363387798350583369363744,12868613260550933376215832682368916755759214755852681,13171418131035429824581158633647321643894178754924898,14021281333143349871516601363871840219824102956884501,1009227167519528364765020278989942971746982258713313875,167524625179054746999097373950103941128061273006693,167524625179054746999097373950103941128061273006693,5858794688650257073349021573151399555045720069788005,6106701903882511480849321612900899062254857197588820],
  [2923003274661805836407369665432566039311865160151,3562410240994075863121481779745939860411335647703,0,118107601066803592077335280543884621525945057301076,7977058624256734490420487277569562256659536930046548,118107601066803592077335280543884621525945057301076,1918220898996810080142336342940121463298411630949,1918220898996810080142336342940121463298411602277,1004782375664995756265033322492444576013453750578,1004782375664995756265033322492444576013453779250,143775223572427574578287495418464342058652366283297,143775223572427574578287495418464342058652366283297,1895476279765847903477791497730974308805016569106873,6958117951480095612135355758260178688893166878724385,4222917637215310800717159593831655017607088628306480,768890622112500367562447714404215855347351173972935221,0,0,1136043491467777474606201766530775744716302459916581,55163622230606013033859588064259714775507923305953700638662858563,12869252667517265646242546794483230129580314226340233,13171418131035429824581158633647321643894178754953570,217389873574704823209586059948456935778768227899114003,0,11015794559824681201663111235692848957590406073733733,9459386659919602775208574619152052309345566873670198,11763352647319438044324296027627227722144415905030435,13145220636337684587057762293522018867039034699066993058487723953039188],
  [672460652737555059837936201411293456942763985322005089,0,3532175425871792809001143049769121755442204091638204,3532175425871792809001143049769121755442204091638204,1516673324140144503365873935151322703647944308511144,1137322305400442014659629990759402492358501300523280,164966997313725666892240925492850445843663394726501,2475783773638549543437042106621383435297149949690422,164966997313725666892240925492850445843663394726501,147794353075087557603347628708434120362706186547762,3288378683994531565958290873611636794225848279302,2648971717662261539244178759298262973126377791750,131900522769113988367882556152644542523947917537798,108151121162486815947072677621004943454539018953269,9524240795076161592203863133603837368342798488129798,7888993708646885202196824939166501835384609990201298805377005634070278,5681698805640211731568053500028378956999681751723225896282040,1137322305400442014659629990759402492358501397336357,0,0,131261115802781718341168444038331168702848447050246,0,822094670998632891489572718402909198556462178748,21374461445964455178728890678475639162468019085605,2648971717662261539244178759298262973126377791750,3471066388660894430733751477701172171682839826721,10923354581263501592086728170023544056597168692208195,456275147855863233814382365495296783139881014339101254],
  [6607266214668345730334083668106225996487014439592549,469576091569507114910089325697243585366392194097603122,6577396774955395401943295859337586962272796072268069,6577396774955395401943295859337586962272796072268069,11653648680667287144026631934871461727981492400058640,1913836394084817371387725288441972614239444260917537,182779048518696046207848334391580145145720066822692,11278042759873245094048284932863376991929918058942992,30326158974616235552726460278862872657860604850754,0,3288378683994531565958290873611636794225848279302,2648971717662261539244178759298262973126377791750,2690898545883191816710146967936811342252757778231872,6586348472484047182317293428937974195768188655919649,11653648680667287144026631934871461727981492400058640,7205568447450684112473717146499454357658661923725637,1552845489664084350591415134761050708384428445984,31760804285646554901065279747362201779120499809529503014726145859,0,0,149712573974084367683489965051374241826004594340402,15071735634974936343975499837386668640201813582358,822094670998632891489572718402909198556462178748,219316319203851362923876933210359824711948828470728812575521982932876,2648971717662261539244178759298262973126377791750,3471066388660894430733751477701172171682839826721,745684077020289292394318117057628310652055694734582288,0]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part16_ok : Works false short part16 :=
  run_ok (rs := part16_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part20 : List Path := [(3738310325568,2776240533654),(3738310325568,1209530891520),(1766922433920,1759499042112),(1766922433920,2777301693873)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part20_codes : List (List Nat) := [
  [385918824410162900057786528569543097644399339949044243,12402120206685375801011694029826288169422787004658192,2657009976667581505294299025878202529734485726011732,417350061310305964579539750042543569800497499545980,6575124244284674855654044939587739937593208618703971000473594641905475,8424917532246323053417528948495058234495351677329731,599484678950791415781892647153197878902237772943888949,0,1335538464963445722941004746196548376899337027686915,147154946108755287576633516594120746541606716060210,2657009976667581505294299025878202529734485820989794,4501991498019091747388017606584861755692962503288956576704396,155010517409408890761978322569970767772257350074947,0,44484456086259357572824657095801864410777451622754,1187470080331358621040493926581979953470445330825,5010941051293667017926108909571865868267822404088201,5010941051293667017926108909571865868267822404088201,129982301870117178287740219809704421060649509745158,147154946108755287576633516594120746541606716060210,0,0,3014347126994987268795099967477333728040360915267,3836441797993620160284672685880242926596822978917,3653754093327257295509212081790707549139831402819,3014347126994987268795099967477333728040360915267,90339069957516436631465268722275244152482340286978,155649924375741160788692434684284141593356820562499],
  [0,842984735995674485532349475289641434665602878591513172,774230492376045820918402040131450929662730809430373,13173336351934426634661300969990261765357476825547092,6106884591587177843714097073504988597632314702688530,13173336351934426634661300969990261765357476825547092,8086031840090219939259049527908970109312632752042546,396600757189709803124072485551262320699687081191809542,12797730431140384584682953967982177029305902484431444,206528450125323218628658212923219744215128969847393,26745933940536117403690734154808947485164779229199695754210596624,1918220898996810080142336342940121463298411598180,131900522769113988367882556152644542523947917537798,38821137241602108764785378369026267709610716607059,198775410313532165062217590396597302302589116589043700044504540919753,1187470080331358621040493926581979953470445330825,8097084446222534892577964894456386999648780495921506,8097084446222534892577964894456386999648780495921506,0,12514107769645856237119051380133173355803928048150,0,0,3014347126994987268795099967477333728040360915267,3836441797993620160284672685880242926596822978917,3653754093327257295509212081790707549139831402819,3014347126994987268795099967477333728040360915267,8106036143751186672951962464056774233144173081408101,1550653237208087996214109607511976283854944858092052],
  [12109089128400529765911855220866673423981772278338007,12411254591918693944250467060030764938295636806951232,0,336396846211580919670210933046274339967934043835425377,12874641954804923350753422882303871423215295360184899,8699223120802866894877883045535495603747024925667860,1135952147615444293173814036228730977027574091620759,6198593819329692001831378296757935357115724403073286,11003189108202702163993604454010671016545873957028097,15335502335212982398630058049979842534629639398890119262922037978269490,7216895085139998610089795703953005551060994982044210,106232900263490005866930341278064821991240604856882,822094670998632891489572718402909198556462203152,822094670998632891489572718402909198556462174480,131900522769113988367882556152644542523947915702790,131900522769113988367882556152644542523947915702790,3463393505064907190413182132329411685829646270095893,720239972921324604858418678232152136653667032309211667,2740315569995442971631909061343030661854873584060,3379722536327712998346021175656404482954344071612,1735533194330447215366875738850586085841420054851,1735533194330447215366875738850586085841420026179,0,0,106232900263490005866930341278064821991240604856882,0,51820375562774261038176696048698349369348469361784971241567315745,416801998196306875985213368230274963668126740558083],
  [12108449721434197495885141108752360050160672807850455,12411254591918693944250467060030764938295636806922560,963195529262449580090412246038106832224521548284043825,15921050773968857302316616185798918609999358237098595,155649924375741160788692434684284141593356820562499,155649924375741160788692434684284141593356820562499,755961721909409534440855979722497391917031497539846,1533754624526449431222379501633694261440173048480016,7717642083630499222439333219762422020670609356239171,7965549298862753629939633259511921527879746368434482,5781974508838051488710940389131749928825055049835011,147154946108755287576633516594120746541606716060210,822094670998632891489572718402909198556462203152,822094670998632891489572718402909198556462174480,90978476923848706658179380836588617973581804499462,0,349237690941022565890980895716821647346319808304005715,0,18816833580635375071872442221222143878070140748069,123459096723078532800538493722684483562939522110537910268042566723468,1278813932664540053428224228626747642198941114725,1278813932664540053428224228626747642198941143397,0,0,147154946108755287576633516594120746541606716060210,147154946108755287576633516594120746541606717895218,2648971717662261539244178759298262973126377816325,16292547527143703794388465501507357078762218450108852105754525]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part20_ok : Works false short part20 :=
  run_ok (rs := part20_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part24 : List Path := [(1484623135296,2789873762445),(1484623135296,1759499042112),(2385641595456,2790442160730),(2385641595456,2384886543921)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def part24_codes : List (List Nat) := [
  [2275558049324215843643137284539252661604287543108042,7338199721038463552300701545068457041692437852725554,4602999406773678740882505380639933370406359602307649,790596935773991270885041229270020135522969813685948998,241715198170292704561600578034488795125610298730975780,0,13582678049020647170844120387389284933327077862092644653663394083714917,12102512371032540702779938639119450150393320650387764,3653754093327257295509212081790707549139831435640,3014347126994987268795099967477333728040360948088,124044951468460385182537750176794521293297283523173,0,1515485854059813144744833441224740723694473961595190,56835245897157229749490019632743174473252025656781634321960675156,9839468429477970715373920405960330662144837728395840,11354314876571451590092039735070758012018211466043910,124044951468460385182537750176794521293297283523173,5738129459718124401164829844150261438235376669594213,1370157784997721485815954530671515330927436931334,1370157784997721485815954530671515330927436902662,1096126227998177188652763624537212264741949567299,1096126227998177188652763624537212264741949538627,149712573974084367683489965051374241826004592505394,149712573974084367683489965051374241826004592505394,0,0,10932488966496819735325501200228020825470018611941635,13249334437075633586407892581291508482379585200341402],
  [1895567623618181084910179228033019076493744947192114,2633077887356287970008713686742473395287619741839683,254555403492768018512343826592921789130174956212875798,0,14400723695735385541655233038565805198802274342957606,865935792332909652234090590981409764135524730540151396,6486783673440879421014667399709177415054128171589989,6197954412363359731804664184643621983294624932585734,143251123918139458758680063858190744842828835193673124883035987650488,35989477819273484360765739005638469359027347063121,164966997313725666892240925492850445843663394726501,164966997313725666892240925492850445843663396561509,14660113257311590796370067733353839725655082459423226447361993,2923003274661805836407369665432566039311865151793,131900522769113988367882556152644542523947917537798,131900522769113988367882556152644542523947917537798,164966997313725666892240925492850445843663394726501,6922219817513155309206977749556584987222867971838518,913438523331814323877303020447676887284957962529,913438523331814323877303020447676887284957991201,1096126227998177188652763624537212264741949567299,1096126227998177188652763624537212264741949538627,0,108790528128819085973786789735318317275638481302066,0,0,10932488966496819735325501200228020825470018611912963,13248695030109301316381178469177195108558485729853850],
  [137837873170770781473085025785554442291300141896208,44758487643258901869987848001936167476962942829156,205622380895665660883083953849612872292205094363669374740425113356250,1278813932664540053428224228626747642198941118874,3105690979328168701182830269522101416768856703316,3288378683994531565958290873611636794225848279302,1930735006766455936379455394320254636654215832093221,5826184933367311301986601855321417490169646827192838,699693360809055773001419787281108227054145350418350693,0,10934407187395816545405643536570960946933316565094757,1153672854968081491057033714825415908640902312943878,0,18451458171302649342321521013043073123156152406560,3105690979328168701182830269522101416768856703316,3745097945660438727896942383835475237868327190868,10934407187395816545405643536570960946933316565094757,6486966361145545783879442860313266950431585676689699,5847102675551609850003392094489669290888472491590211,420926081785297684476087003637294180046529151904395792,170904347715382459997443395125760345611015614378498,13177812200698752524848299754790455382105173458432613,28417557617814802905382387731800836372961045865360773617630603041,1370157784997721485815954530671515330927436898565,5858155281683924803322307461037086181224620352909571,5858155281683924803322307461037086181224620352909571,0,0],
  [160947867811065683867180792202880667539609576297044,0,9499760642650868968323951412655839627763566641411,1278813932664540053428224228626747642198941118874,3105690979328168701182830269522101416768856703316,3288378683994531565958290873611636794225848279302,161587274777397953893894904317194041360709046784596,96276420359173229736667738355185143919834566509075,12782201976243743741177039816634566522222057978659361,407625138071653803380380043435347377820017972147700260,756509785023408623035182361534765998049402360508813,418080812128971416038641592458901711310325465559397,135919652271773971392942689442614320828001734103568,153092296510412080681835986227030646308958942282307,3105690979328168701182830269522101416768856703316,3745097945660438727896942383835475237868327190868,8804999301804690993582874735303336587294622651330900,7013330361541218588189583544433069598361018926582058948701239773628244,623810003546379297133907165239229738249079843775750726,0,153092296510412080681835986227030646308958942282307,1715620234521813663106350533004826729698608001688084,418080812128971416038641592458901711310325677977859,4910102747354706875401018563664642928868410190364471838226333,5391022820852034958091454696380144221067093378089370,5391022820852034958091454696380144221067093378089370,0,0]]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem part24_ok : Works false short part24 :=
  run_ok (rs := part24_codes) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem all_ok : Works false short short :=
  combine (combine (combine (combine (combine (combine (part0_ok) part4_ok) part8_ok) part12_ok) part16_ok) part20_ok) part24_ok
end PathsB
end AwayCycle
end
-- === END W30AwayLightSumB.lean ===

-- === BEGIN W30AwayLightChords.lean ===
section
namespace AwayCycle
open AwayRoute

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def Simple (s : Bool) (c : Circle) : Prop :=
  c.1 ∈ chain s ∧ c.2 ∈ chain s ∧ c.1.1 ≠ c.2.1 ∧ c.1.2 ≠ c.2.2

variable {s : Bool} {c : Circle}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem clauses (b : Bool) : Works b (chain b) (chain b) := by
  cases b
  · rw [PathsB.short_ok]; exact PathsB.all_ok
  rw [PathsA.short_ok]; exact PathsA.all_ok

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem force {V : Type} (m : Simple s c) (G : Distinct s c V) : Conditions s c := by
  have k := clauses s c.1 m.1 c.2 m.2.1 V G
  simp only [acceptable,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at k
  exact ⟨m.1,m.2.1,k.resolve_left (fun x => x.elim m.2.2.1 m.2.2.2)⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def ValidWord (m : Nat) : Prop := ∀ i : Index, cy m i.val < 7 ∧ cz m i.val < 7
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
instance (m : Nat) : Decidable (ValidWord m) := by unfold ValidWord; infer_instance
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def valid (p : Path) := decide (ValidWord p.1 ∧ ValidWord p.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem shapes (b : Bool) : (chain b).all valid = true := by
  cases b
  · rw [PathsB.short_ok]; decide +kernel
  rw [PathsA.short_ok]; decide +kernel

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem validWord (m : Simple s c) (h : U) : ValidWord (word s c h) := by
  have a : ValidWord c.1.1 ∧ ValidWord c.1.2 :=
    of_decide_eq_true (List.all_eq_true.mp (shapes s) _ m.1)
  have b : ValidWord c.2.1 ∧ ValidWord c.2.2 :=
    of_decide_eq_true (List.all_eq_true.mp (shapes s) _ m.2.1)
  unfold word
  split
  · decide +kernel
  · exact a.1
  · exact a.2
  · cases s <;> decide +kernel
  · exact b.2
  exact b.1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem cellOf (m : Simple s c) (h : U) (i : Index) :
    fits s c h i (idx (cy (word s c h) i.val)) (idx (cz (word s c h) i.val)) := by
  have p := validWord m h i
  exact ⟨(Nat.mod_eq_of_lt p.1).symm,(Nat.mod_eq_of_lt p.2).symm⟩

end AwayCycle
end
-- === END W30AwayLightChords.lean ===

-- === BEGIN W30AwayLightHex.lean ===
section
namespace AwayHex
open AwayRoute AwayCycle

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
abbrev Tail := Nat × Nat × Nat

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def sndM := 3759776740881
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def trdM := 3713193657873
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def step (t : Tail) (h : U) : Nat :=
  match h.val with
  | 0 => initial
  | 1 => sndM
  | 2 => trdM
  | 3 => t.1
  | 4 => t.2.1
  | _ => t.2.2

/- Compare rows and labels independently. The masks give agreement
positions on the two axes. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def sameSlots (code : Nat) : Nat :=
  let r := 69810262081
  let b := code ||| code >>> 1 ||| code >>> 2
  (b &&& r) ^^^ r
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def one (x y : Nat) : Bool :=
  let z := x ^^^ y
  let r := sameSlots z
  r != 0 && (r &&& (r-1)) == 0 && r == sameSlots (z >>> 3)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def noneAt (x y : Nat) : Bool :=
  let z := x ^^^ y
  sameSlots z == 0 && sameSlots (z >>> 3) == 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def leftCheck (a : Nat) := noneAt a initial && one a sndM
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def midCheck (b : Nat) := one b initial && noneAt b sndM && one b trdM
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def lastCheck (a c : Nat) := close c initial && noneAt c trdM && one c sndM && one c a
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def first := (around trdM).filter leftCheck
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def next (a : Nat) := (around a).filter midCheck
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def last (a b : Nat) := (around b).filter (lastCheck a)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def test (t : Tail) := t.1 ∈ first ∧ t.2.1 ∈ next t.1 ∧ t.2.2 ∈ last t.1 t.2.1

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem size : first.length = 32 := by decide +kernel
end AwayHex
end
-- === END W30AwayLightHex.lean ===

-- === BEGIN W30AwayLightGeneral.lean ===
section
namespace AwayMoves
open AwayRoute AwayCycle

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def coords (f : U → Nat) (code : Nat) :=
  let i := code % 7
  let t := f (uid (code/7))
  [i,7 + cy t i,14 + cz t i]

structure Additive (f : U → Nat) (V : Type) where
  act : Nat → V → V
  seed : V
  swap : ∀ i j v, act i (act j v) = act j (act i v)
  zero : ∀ code v, (coords f code).foldr act v = v
  free : ∀ a b n, AwayRoute.diff a b → 0 < n → ∀ v, power act a n v ≠ power act b n v

variable {V : Type} {f : U → Nat} (G : Additive f V)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem exchange {x y : List Nat} (p : List.Perm x y) (v : V) :
    x.foldr G.act v = y.foldr G.act v := by
  induction p with
  | nil => rfl
  | cons i _ ih => exact congrArg (G.act i) ih
  | swap i j l => exact G.swap j i _
  | trans _ _ h k => exact h.trans k

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem vanish (r : List Nat) (v : V) :
    (r.flatMap (coords f)).foldr G.act v = v := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [List.flatMap_cons,List.foldr_append,ih,G.zero]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def read : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,m => if m == 0 then [] else (m%64-1) :: read n (m/64)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def proofOK (f : U → Nat) (p : Nat) :=
  let i := p%16
  let j := (p/16)%16
  let n := (p/256)%16
  let r := (p/4096)%(2^144)
  let t := p/(2^156)
  decide (i < 14 ∧ j < 14 ∧ i / 7 = j / 7 ∧ i ≠ j ∧ 0 < n) &&
    AwayRoute.perm (List.replicate n j ++ (read 24 r).flatMap (coords f))
         (List.replicate n i ++ (read 24 t).flatMap (coords f))

include G in
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem contradict {p : Nat} (h : proofOK f p = true) : False := by
  simp only [proofOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨u,v,e,d,n⟩,m⟩ := h
  have k := exchange G (perm_ok m) G.seed
  rw [List.foldr_append,List.foldr_append,vanish G,vanish G] at k
  exact G.free _ _ _ ⟨u,v,e,d⟩ n G.seed k.symm

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def fits (f : U → Nat) (h : U) (i j k : Index) : Prop :=
  cy (f h) i.val = j.val ∧ cz (f h) i.val = k.val
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
instance (f : U → Nat) (h : U) (i j k : Index) : Decidable (fits f h i j k) := by
  unfold fits
  infer_instance

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
def check (b : Bool) (f : U → Nat) (w : Key) : Bool :=
  decide (∀ h, ∃ u, renameU w u = h) &&
  decide (∀ i, ∃ a, renameX w a = i) &&
  decide (∀ j, ∃ b, renameY w b = j) &&
  (entries b).all fun a => users.all fun h =>
    !(owns a h) || decide (fits f (renameU w h)
      (renameX w (row a)) (renameY w (col a)) (renameZ w (lab a)))

structure Isomorphism (b : Bool) (f : U → Nat) (w : Key) : Prop where
  users : ∀ h, ∃ u, renameU w u = h
  rows : ∀ i, ∃ a, renameX w a = i
  cols : ∀ j, ∃ b, renameY w b = j
  hit : ∀ a ∈ entries b, ∀ h, owns a h = true →
    fits f (renameU w h) (renameX w (row a)) (renameY w (col a)) (renameZ w (lab a))

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
theorem certify {b : Bool} {f : U → Nat} {w : Key} (ok : check b f w = true) :
    Isomorphism b f w := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,ok.1.2,?_⟩
  intro a m h g
  have p := List.all_eq_true.mp (List.all_eq_true.mp ok.2 a m) h (indexed h)
  simpa [g] using p


end AwayMoves
end
-- === END W30AwayLightGeneral.lean ===

-- === BEGIN W30AwayLightList.lean ===
section
namespace AwayHex
open AwayCycle
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
def rows : List Nat := [3094714455588,2957463983628,1445453239860,1308599031348,2407711294989,1376732472885,1277937763893,896328713763,1377234642483,1252009625139,396401231394,259150759434,1478728795698,1315444278834,2819836040742,123792180750,2918624723217,1995209051409,1858354842897,2476245904209,2368871776593,1926488026449,1827693317457,827596335825,720222208209,1926973680849,1801748663505,326611888785,2027410869393,1864126352529,2201369041809,579595583889]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem rows_ok : first = rows := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
def extend (a : Nat) : List Tail := (next a).flatMap fun b => (last a b).map (fun c => (a,b,c))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step0 : extend 3094714455588 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step1 : extend 2957463983628 = [(2957463983628,2970415994112,1458752658048),(2957463983628,2957467845213,323572597362),(2957463983628,2957467845213,3007082734173),(2957463983628,1445934864780,1458752658048),(2957463983628,2982596125068,2982399255360)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step2 : extend 1445453239860 = [(1445453239860,2226063483252,2247449453172)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step3 : extend 1308599031348 = [(1308599031348,1364098063104,3150969607296),(1308599031348,3094799489460,3150969607296)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step4 : extend 2407711294989 = [(2407711294989,2420663305536,2008514112192),(2407711294989,2407708971612,2454307021404),(2407711294989,2820022340877,323572597362),(2407711294989,2820022340877,2869649285517),(2407711294989,103455575181,873328417920)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step5 : extend 1376732472885 = [(1376732472885,2231430881589,926180256960)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step6 : extend 1277937763893 = [(1277937763893,1277951056704,1247225539392),(1277937763893,247401202293,232544346741)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step7 : extend 896328713763 = [(896328713763,929228836032,926180256960),(896328713763,896329975086,2385609811200),(896328713763,1926969905763,1972577051235)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step8 : extend 1377234642483 = [(1377234642483,1427448851136,2939442488640),(1377234642483,1377232161165,1422815855202),(1377234642483,582665707827,376424178291)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step9 : extend 1252009625139 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step10 : extend 396401231394 = [(396401231394,396405844380,376424178291),(396401231394,378399277683,376424178291),(396401231394,602477086050,2939442488640),(396401231394,602477086050,1422815855202)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step11 : extend 259150759434 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step12 : extend 1478728795698 = [(1478728795698,1478740798080,1458752658048),(1478728795698,2784398749020,2454307021404),(1478728795698,1495086580323,3007082734173),(1478728795698,2422849847922,2454307021404),(1478728795698,585565651314,323572597362)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step13 : extend 1315444278834 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step14 : extend 2819836040742 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step15 : extend 123792180750 = [(123792180750,879706348416,873261329472)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step16 : extend 2918624723217 = [(2918624723217,2906729677404,1422815855202),(2918624723217,2918628595008,2939442488640),(2918624723217,2231430881589,2248170873102),(2918624723217,2231430881589,926180256960),(2918624723217,582665707827,376424178291)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step17 : extend 1995209051409 = [(1995209051409,2820022340877,323572597362)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step18 : extend 1858354842897 = [(1858354842897,1858349519460,1903758484068),(1858354842897,708377419008,735805598976)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step19 : extend 2476245904209 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step20 : extend 2368871776593 = [(2368871776593,2356976730717,1972577051235),(2368871776593,2368869979392,926180256960),(2368871776593,2368869979392,2385609811200),(2368871776593,1959776035182,1972577051235),(2368871776593,2389351252302,2385056326212)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step21 : extend 1926488026449 = [(1926488026449,2819921702220,2833142066496)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step22 : extend 1827693317457 = [(1827693317457,1808013640293,2523125588571),(1827693317457,2500929334638,2523125588571)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step23 : extend 827596335825 = [(827596335825,827593725294,873328417920),(827596335825,845732506752,873328417920),(827596335825,84566944476,2008514112192),(827596335825,84566944476,2454307021404)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step24 : extend 720222208209 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step25 : extend 1926973680849 = [(1926973680849,1926969905763,1972577051235),(1926973680849,1945378286208,2385609811200),(1926973680849,2908122049728,2939442488640),(1926973680849,2270568441204,2939442488640),(1926973680849,101612596428,926180256960)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step26 : extend 1801748663505 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step27 : extend 326611888785 = [(326611888785,295959913074,323572597362),(326611888785,326612887965,3007082734173),(326611888785,1478740798080,1458752658048)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step28 : extend 2027410869393 = [(2027410869393,2014072980066,2454307021404),(2027410869393,2027422032174,2008514112192),(2027410869393,103455575181,873328417920)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step29 : extend 1864126352529 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step30 : extend 2201369041809 = [] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem step31 : extend 579595583889 = [(579595583889,373431648870,373204525680)] := by apply eq_of_beq; decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
def tails : List Tail := [(2957463983628,2970415994112,1458752658048),(2957463983628,2957467845213,323572597362),(2957463983628,2957467845213,3007082734173),(2957463983628,1445934864780,1458752658048),(2957463983628,2982596125068,2982399255360),(1445453239860,2226063483252,2247449453172),(1308599031348,1364098063104,3150969607296),(1308599031348,3094799489460,3150969607296),(2407711294989,2420663305536,2008514112192),(2407711294989,2407708971612,2454307021404),(2407711294989,2820022340877,323572597362),(2407711294989,2820022340877,2869649285517),(2407711294989,103455575181,873328417920),(1376732472885,2231430881589,926180256960),(1277937763893,1277951056704,1247225539392),(1277937763893,247401202293,232544346741),(896328713763,929228836032,926180256960),(896328713763,896329975086,2385609811200),(896328713763,1926969905763,1972577051235),(1377234642483,1427448851136,2939442488640),(1377234642483,1377232161165,1422815855202),(1377234642483,582665707827,376424178291),(396401231394,396405844380,376424178291),(396401231394,378399277683,376424178291),(396401231394,602477086050,2939442488640),(396401231394,602477086050,1422815855202),(1478728795698,1478740798080,1458752658048),(1478728795698,2784398749020,2454307021404),(1478728795698,1495086580323,3007082734173),(1478728795698,2422849847922,2454307021404),(1478728795698,585565651314,323572597362),(123792180750,879706348416,873261329472),(2918624723217,2906729677404,1422815855202),(2918624723217,2918628595008,2939442488640),(2918624723217,2231430881589,2248170873102),(2918624723217,2231430881589,926180256960),(2918624723217,582665707827,376424178291),(1995209051409,2820022340877,323572597362),(1858354842897,1858349519460,1903758484068),(1858354842897,708377419008,735805598976),(2368871776593,2356976730717,1972577051235),(2368871776593,2368869979392,926180256960),(2368871776593,2368869979392,2385609811200),(2368871776593,1959776035182,1972577051235),(2368871776593,2389351252302,2385056326212),(1926488026449,2819921702220,2833142066496),(1827693317457,1808013640293,2523125588571),(1827693317457,2500929334638,2523125588571),(827596335825,827593725294,873328417920),(827596335825,845732506752,873328417920),(827596335825,84566944476,2008514112192),(827596335825,84566944476,2454307021404),(1926973680849,1926969905763,1972577051235),(1926973680849,1945378286208,2385609811200),(1926973680849,2908122049728,2939442488640),(1926973680849,2270568441204,2939442488640),(1926973680849,101612596428,926180256960),(326611888785,295959913074,323572597362),(326611888785,326612887965,3007082734173),(326611888785,1478740798080,1458752658048),(2027410869393,2014072980066,2454307021404),(2027410869393,2027422032174,2008514112192),(2027410869393,103455575181,873328417920),(579595583889,373431648870,373204525680)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem sum_ok : first.flatMap extend = tails := by
  rw [rows_ok]
  simp only [rows,List.flatMap_cons,List.flatMap_nil,step0,step1,step2,step3,step4,step5,step6,step7,step8,step9,step10,step11,step12,step13,step14,step15,step16,step17,step18,step19,step20,step21,step22,step23,step24,step25,step26,step27,step28,step29,step30,step31]
  rfl
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem classified {t : Tail} (h : test t) : t ∈ tails := by
  rw [←sum_ok]
  exact List.mem_flatMap.mpr ⟨_,h.1,List.mem_flatMap.mpr ⟨_,h.2.1,List.mem_map.mpr ⟨_,h.2.2,rfl⟩⟩⟩
end AwayHex
end
-- === END W30AwayLightList.lean ===

-- === BEGIN W30AwayLightHexResult.lean ===
section
namespace AwayHex
open AwayRoute

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def value (t : Tail) (w : Bool × AwayCycle.Key) :=
  AwayMoves.check w.1 (step t) w.2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def keys : List (Bool × AwayCycle.Key) := [(true,116040,1416324,584388,581917),(false,117384,924560,1747144,1659147),(true,116040,1117389,813197,811860),(false,117384,690585,1718913,1688386)]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def proofs : List Nat := [175562884184374713049217640530043497736168902525456,19730272103967189395749745241669820765355098800672,12037658235875981885784650124667665091396088446935602,6378175833016726697905656070577948633155947235672608,3379722536327712998346021175656404482954344014280,15072557729645934976866989410105071549400360902058273,2192252455996354377305527249074424529483898822945,2192252455996354377305527249074424529483898822945,175562884184374713049217640530043497736168902525456,0,129985274400624683160708753114101609617509111625101598981513145255728,9786397651272392303156649100472320634993581627834656,66589668350889264210655390190635645083073434362417,7251788436731273917261908679334106808155280373195224,3745097945660438727896942383835475237868327149905,3745097945660438727896942383835475237868327178577,113449064597811339025561035139601469400791771521601,61291724915564741132167032672039119136820676792864,6963507238767753316646231846080819982528148118442544,113449064597811339025561035139601469400791771521601,61291724915564741132167032672039119136820676792864,7263480449829921140607538157995837072312528034865730,10160633414281436631649180147949733855714228871135776,120025821965800402157477616886824742989243465863760,147154946108755287576633516594120746541606717895218,6799636367682025826942643684212506748949226660127281,21009086036631729449177969470296568407554036105760,10168945704843756141996463605435807715388521945063760,120025821965800402157477616886824742989243465863760,232796225606747873393650150368220974066325969719141188751561710638928,0,2374940160662717242080987853163959906940890394946,135280245305441701366228577328300947006902263616016,0,15072557729645934976866989410105071549400360903889184,41102509835791726945825258422913264381525656113891107378573444401097,60652317949232471105452920557725745315721208140320,12453546795548956947445986189877492378176929784934857,3653754093327257295509212081790707549139831361856,3653754093327257295509212081790707549139831390528,135280245305441701366228577328300947006902263616016,182139641552363776181134222277266771324620599349793,7344685134554119434000230396513635547592161021665858,2402800035624337578959245595287614052003082085429841,3288378683994531565958290873611636794225848226231,12411985342737359395709568902447123079805464432349488,2283596308329535809693257551119192218212394602800,2283596308329535809693257551119192218212394602800,7210957734738341816984593234320095651293642761183777,114088471564143609052275147253914843221891240174145,6419737285828324249642073358008317931527412584288800,200591099723666425523455743290309844447776751792723,6963507238767753316646231846080819982528148120277552,99656142895500942735013759530841548402788910096929,561488023939160134630916892543444049159432317219438585258198468278081,9788863935285388201831117818627529362589250976747841,0,32244379873613045632868796621802994121159016342082,67229075317221534237369502304949018904172903014961,4218441788450984910530160809031461400859392836641313,119386414999468132130763504772511369168143997211216,100295549861833212761727871645154922223888378778145,6799636367682025826942643684212506748949226216608306,120208509670466765022253077490914278366700458479956]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def audit : List Tail → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | t::ts,n::ns =>
    (AwayMoves.proofOK (step t) n || keys.any (value t)) && audit ts ns

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem passed : audit tails proofs = true := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem bounded {t : Tail} (m : test t) (u : U) : AwayCycle.ValidWord (step t u) := by
  have ok : tails.all (fun x => users.all fun h =>
      decide (AwayCycle.ValidWord (step x h))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok _ (classified m)) u (indexed u))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem extract {ts : List Tail} {ps : List Nat} {t : Tail} {V : Type}
    (a : audit ts ps = true) (m : t ∈ ts) (d : AwayMoves.Additive (step t) V) :
    ∃ b w, AwayMoves.Isomorphism b (step t) w := by
  induction ts generalizing ps with
  | nil => simp at m
  | cons x xs ih =>
    cases ps with
    | nil => simp [audit] at a
    | cons n ns =>
      rw [audit,Bool.and_eq_true,Bool.or_eq_true] at a
      rcases List.mem_cons.mp m with e|u
      · subst x
        obtain ⟨w,_,h⟩ := List.any_eq_true.mp
          (a.1.resolve_left (fun r => AwayMoves.contradict d r))
        exact ⟨w.1,w.2,AwayMoves.certify h⟩
      exact ih a.2 u

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem iso {t : Tail} {V : Type} (m : test t) (d : AwayMoves.Additive (step t) V) :
    ∃ b w, AwayMoves.Isomorphism b (step t) w := extract passed (classified m) d
end AwayHex
end
-- === END W30AwayLightHexResult.lean ===

-- === BEGIN W30AwayLightOrbit.lean ===
section
namespace AwayOrbit
open AwayRoute AwayCycle
open AwayHex (Tail sndM one noneAt leftCheck)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def step (m : Nat) (t : Tail) (h : U) : Nat :=
  match h.val with
  | 0 => initial
  | 1 => sndM
  | 2 => m
  | 3 => t.1
  | 4 => t.2.1
  | _ => t.2.2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def midCheck (m b : Nat) := one b initial && noneAt b sndM && one b m
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def lastCheck (m a c : Nat) := close c initial && noneAt c m && one c sndM && one c a
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def first (m : Nat) := (around m).filter leftCheck
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def next (m a : Nat) := (around a).filter (midCheck m)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def last (m a b : Nat) := (around b).filter (lastCheck m a)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def test (m : Nat) (t : Tail) :=
  t.1 ∈ first m ∧ t.2.1 ∈ next m t.1 ∧ t.2.2 ∈ last m t.1 t.2.1
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def extend (m a : Nat) : List Tail :=
  (next m a).flatMap fun b => (last m a b).map (fun c => (a,b,c))
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def allTails (m : Nat) := (first m).flatMap (extend m)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem includeAll {m : Nat} {t : Tail} (h : test m t) : t ∈ allTails m :=
  List.mem_flatMap.mpr ⟨_,h.1,List.mem_flatMap.mpr ⟨_,h.2.1,List.mem_map.mpr ⟨_,h.2.2,rfl⟩⟩⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def switch (b : Bool) (f : U → Nat) (w : Key) : Bool :=
  decide (∀ h, ∃ u, renameU w u = h) &&
  decide (∀ i, ∃ a, renameX w a = i) &&
  decide (∀ j, ∃ a, renameY w a = j) &&
  (entries b).all fun a => users.all fun h =>
    !(owns a h) || decide (AwayMoves.fits f (renameU w h)
      (renameY w (col a)) (renameX w (row a)) (renameZ w (lab a)))

structure Flipped (b : Bool) (f : U → Nat) (w : Key) : Prop where
  users : ∀ h, ∃ u, renameU w u = h
  rows : ∀ i, ∃ a, renameX w a = i
  cols : ∀ j, ∃ a, renameY w a = j
  hit : ∀ a ∈ entries b, ∀ h, owns a h = true →
    AwayMoves.fits f (renameU w h) (renameY w (col a)) (renameX w (row a)) (renameZ w (lab a))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem switched {b : Bool} {f : U → Nat} {w : Key} (ok : switch b f w = true) :
    Flipped b f w := by
  simp only [switch,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,ok.1.2,?_⟩
  intro a m h g
  have p := List.all_eq_true.mp (List.all_eq_true.mp ok.2 a m) h (indexed h)
  simpa [g] using p

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
abbrev Keys := List (Bool × Key)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def audit (m : Nat) (keys : Keys) : List Tail → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | t::ts,n::ns =>
    (AwayMoves.proofOK (step m t) n || keys.any (fun w =>
      AwayMoves.check w.1 (step m t) w.2 || switch w.1 (step m t) w.2)) && audit m keys ts ns

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Classified (m : Nat) := ∀ t, test m t →
    (∀ h, ValidWord (step m t h)) ∧
    ∀ V : Type, AwayMoves.Additive (step m t) V →
    ∃ b w, AwayMoves.Isomorphism b (step m t) w ∨ Flipped b (step m t) w

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem extract {m : Nat} {K : Keys} {ts : List Tail} {ps : List Nat} {t : Tail} {V : Type}
    (a : audit m K ts ps = true) (mem : t ∈ ts) (d : AwayMoves.Additive (step m t) V) :
    ∃ b w, AwayMoves.Isomorphism b (step m t) w ∨ Flipped b (step m t) w := by
  induction ts generalizing ps with
  | nil => simp at mem
  | cons x xs ih =>
    cases ps with
    | nil => simp [audit] at a
    | cons n ns =>
      rw [audit,Bool.and_eq_true,Bool.or_eq_true] at a
      rcases List.mem_cons.mp mem with e|u
      · subst x
        obtain ⟨w,_,h⟩ := List.any_eq_true.mp
          (a.1.resolve_left (fun r => AwayMoves.contradict d r))
        rw [Bool.or_eq_true] at h
        exact ⟨w.1,w.2,h.imp AwayMoves.certify switched⟩
      exact ih a.2 u

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem classify {m : Nat} {ts : List Tail} {ps : List Nat} {K : Keys}
    (eq : allTails m = ts) (a : audit m K ts ps = true)
    (v : ts.all (fun x => users.all fun h => decide (ValidWord (step m x h))) = true) :
    Classified m := by
  intro t test
  have p : t ∈ ts := eq ▸ includeAll test
  exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp v t p) h (indexed h)),
    fun _ g => extract a p g⟩

end AwayOrbit
end
-- === END W30AwayLightOrbit.lean ===

-- === BEGIN W30AwayLightOrbit0.lean ===
section
namespace AwayOrbit.Section0
open AwayHex (Tail)
open AwayCycle
open AwayRoute
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def pivot := 3748081747473
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def rows : List Nat := [792792077868,711540020772,1342413641268,1252705834548,243047646765,161795589669,1342288741941,1244123153973,2910663788067,1411049252403,1479645120051,2458165495338,1384776099378,1444914185778,2322806916654,2838739863078,792926292753,720129952017,1892169452817,1802461646097,243181603665,170385262929,1892044295505,1793878707537,2919236946129,1960788290769,2029384158417,2457225972369,1933458173073,1993596259473,2254221659025,2778610321809]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem rows_ok : first pivot = rows := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e0 : extend pivot 792792077868 = [(792792077868,792801434880,804662095104),(792792077868,792920265984,783373905216),(792792077868,1841837769324,323572597362),(792792077868,1479757730220,1458752658048),(792792077868,783564482988,783373905216)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e1 : extend pivot 711540020772 = [(711540020772,711547280640,735805598976),(711540020772,1879888527972,1903758484068)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e2 : extend pivot 1342413641268 = [(1342413641268,1342425127680,1972711532736),(1342413641268,930136101300,917586746496),(1342413641268,930136101300,186033005172),(1342413641268,2775858882804,1972711532736)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e3 : extend pivot 1252705834548 = [(1252705834548,1252717353216,1285427259648)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e4 : extend pivot 243047646765 = [(243047646765,243045356148,254889501300),(243047646765,2268118961325,1237561860717)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e5 : extend pivot 161795589669 = [(161795589669,161791201908,186033005172),(161795589669,1933469622693,1972711532736),(161795589669,2772425297061,917586746496)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e6 : extend pivot 1342288741941 = [(1342288741941,1338731972928,926180256960),(1342288741941,1342290645612,1972577051235),(1342288741941,2285030394549,155230069365)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e7 : extend pivot 1244123153973 = [(1244123153973,1292223433536,1247225539392),(1244123153973,1244127154788,1285276263012)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e8 : extend pivot 2910663788067 = [(2910663788067,1933558754211,1972577051235)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e9 : extend pivot 1411049252403 = [(1411049252403,1411062028992,1903909480704),(1411049252403,2781143705907,1903909480704)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e10 : extend pivot 1479645120051 = [(1479645120051,1470803527872,783373905216),(1479645120051,1479640288014,1450162717290),(1479645120051,1494672525990,1458752658048),(1479645120051,1494672525990,598098128166),(1479645120051,311665742451,323708068467)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e11 : extend pivot 2458165495338 = [(2458165495338,2457930640284,946577681280)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e12 : extend pivot 1384776099378 = [(1384776099378,1384788908160,1865707760448),(1384776099378,1384788908160,1422950078592)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e13 : extend pivot 1444914185778 = [(1444914185778,1498299288192,804662095104),(1444914185778,1498299288192,1458752658048),(1444914185778,292789277298,323572597362),(1444914185778,2750229039474,323572597362)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e14 : extend pivot 2322806916654 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e15 : extend pivot 2838739863078 = [(2838739863078,2014113483648,2013884228160)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e16 : extend pivot 792926292753 = [(792926292753,792930196800,783373905216),(792926292753,1479640288014,1450162717290),(792926292753,2276837370675,323708068467)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e17 : extend pivot 720129952017 = [(720129952017,720133823808,706059627840),(720129952017,2781143705907,1903909480704)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e18 : extend pivot 1892169452817 = [(1892169452817,1879888527972,1903758484068),(1892169452817,1892173421376,1865707760448)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e19 : extend pivot 1802461646097 = [(1802461646097,1841837769324,323572597362),(1802461646097,1802465646912,1458752658048),(1802461646097,2764232273187,804662095104)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e20 : extend pivot 243181603665 = [(243181603665,243174376053,232544346741),(243181603665,1292223433536,1247225539392)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e21 : extend pivot 170385262929 = [(170385262929,170378003061,155230069365),(170385262929,159647949405,186033005172),(170385262929,1338731972928,926180256960),(170385262929,1925953169742,1972577051235),(170385262929,190327867758,186033005172)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e22 : extend pivot 1892044295505 = [(1892044295505,1892039197293,1856044081773)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e23 : extend pivot 1793878707537 = [(1793878707537,1793875706469,1450162717290),(1793878707537,302451338574,783373905216),(1793878707537,302451338574,323708068467),(1793878707537,2274460749162,1450162717290)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e24 : extend pivot 2919236946129 = [(2919236946129,2888104199526,324008747622)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e25 : extend pivot 1960788290769 = [(1960788290769,1942165578339,155230069365),(1960788290769,1942165578339,1972577051235),(1960788290769,930285284544,926180256960),(1960788290769,2300090592492,926180256960)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e26 : extend pivot 2029384158417 = [(2029384158417,2029377512043,1285276263012),(2029384158417,2029377512043,1999923913323)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e27 : extend pivot 2457225972369 = [(2457225972369,1494672525990,1458752658048)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e28 : extend pivot 1933458173073 = [(1933458173073,1979176084074,186033005172),(1933458173073,1933469622693,1972711532736),(1933458173073,1933558754211,77920545717),(1933458173073,1933558754211,1972577051235),(1933458173073,920923565184,917586746496)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e29 : extend pivot 1993596259473 = [(1993596259473,1993591710306,1237561860717),(1993596259473,2268118961325,1237561860717)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e30 : extend pivot 2254221659025 = [(2254221659025,1429588050534,1423153521216)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e31 : extend pivot 2778610321809 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def tails : List Tail := [(792792077868,792801434880,804662095104),(792792077868,792920265984,783373905216),(792792077868,1841837769324,323572597362),(792792077868,1479757730220,1458752658048),(792792077868,783564482988,783373905216),(711540020772,711547280640,735805598976),(711540020772,1879888527972,1903758484068),(1342413641268,1342425127680,1972711532736),(1342413641268,930136101300,917586746496),(1342413641268,930136101300,186033005172),(1342413641268,2775858882804,1972711532736),(1252705834548,1252717353216,1285427259648),(243047646765,243045356148,254889501300),(243047646765,2268118961325,1237561860717),(161795589669,161791201908,186033005172),(161795589669,1933469622693,1972711532736),(161795589669,2772425297061,917586746496),(1342288741941,1338731972928,926180256960),(1342288741941,1342290645612,1972577051235),(1342288741941,2285030394549,155230069365),(1244123153973,1292223433536,1247225539392),(1244123153973,1244127154788,1285276263012),(2910663788067,1933558754211,1972577051235),(1411049252403,1411062028992,1903909480704),(1411049252403,2781143705907,1903909480704),(1479645120051,1470803527872,783373905216),(1479645120051,1479640288014,1450162717290),(1479645120051,1494672525990,1458752658048),(1479645120051,1494672525990,598098128166),(1479645120051,311665742451,323708068467),(2458165495338,2457930640284,946577681280),(1384776099378,1384788908160,1865707760448),(1384776099378,1384788908160,1422950078592),(1444914185778,1498299288192,804662095104),(1444914185778,1498299288192,1458752658048),(1444914185778,292789277298,323572597362),(1444914185778,2750229039474,323572597362),(2838739863078,2014113483648,2013884228160),(792926292753,792930196800,783373905216),(792926292753,1479640288014,1450162717290),(792926292753,2276837370675,323708068467),(720129952017,720133823808,706059627840),(720129952017,2781143705907,1903909480704),(1892169452817,1879888527972,1903758484068),(1892169452817,1892173421376,1865707760448),(1802461646097,1841837769324,323572597362),(1802461646097,1802465646912,1458752658048),(1802461646097,2764232273187,804662095104),(243181603665,243174376053,232544346741),(243181603665,1292223433536,1247225539392),(170385262929,170378003061,155230069365),(170385262929,159647949405,186033005172),(170385262929,1338731972928,926180256960),(170385262929,1925953169742,1972577051235),(170385262929,190327867758,186033005172),(1892044295505,1892039197293,1856044081773),(1793878707537,1793875706469,1450162717290),(1793878707537,302451338574,783373905216),(1793878707537,302451338574,323708068467),(1793878707537,2274460749162,1450162717290),(2919236946129,2888104199526,324008747622),(1960788290769,1942165578339,155230069365),(1960788290769,1942165578339,1972577051235),(1960788290769,930285284544,926180256960),(1960788290769,2300090592492,926180256960),(2029384158417,2029377512043,1285276263012),(2029384158417,2029377512043,1999923913323),(2457225972369,1494672525990,1458752658048),(1933458173073,1979176084074,186033005172),(1933458173073,1933469622693,1972711532736),(1933458173073,1933558754211,77920545717),(1933458173073,1933558754211,1972577051235),(1933458173073,920923565184,917586746496),(1993596259473,1993591710306,1237561860717),(1993596259473,2268118961325,1237561860717),(2254221659025,1429588050534,1423153521216)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sum_ok : allTails pivot = tails := by
  rw [allTails,rows_ok]
  simp only [rows,List.flatMap_cons,List.flatMap_nil,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31]
  rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def keys : Keys := [(false,117384,952721,1714881,1655619),(true,116040,1150093,551117,549724),(false,117384,662424,1751176,1691914),(true,116040,1383620,846468,844053)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def proofs : List Nat := [101574363794497752815156095873781669866087319609889,22787567597808924509155257590983963331052829936307049645688382445345,19730272103967189395749745241669820765355098800672,0,12407235462416033961225406926740795159991582657089976,3653754093327257295509212081790707549139831390528,3653754093327257295509212081790707549139831361856,101574363794497752815156095873781669866087319609889,12522328716355842566033947107317202447789487458095632,152452889544079810655121874112717272487859473420866,14691288490007235678080603129370211216647619599696416,3653754093327257295509212081790707549139831365953,3653754093327257295509212081790707549139831394625,3105690979328168701182830269522101416768856658256,108151121162486815947072677621004943454539013952048,14995920237538395755093683686689511458557153142002241,66589668350889264210655390190635645083073434362417,7301844867809857342210384884854639501578496167531075,108151121162486815947072677621004943454539013952048,66589668350889264210655390190635645083073434362417,3745097945660438727896942383835475237868327149905,3653754093327257295509212081790707549139831361856,12955481264119788918416564199613490827740014480724289,2374940160662717242080987853163959906940890390849,2374940160662717242080987853163959906940890390849,0,61291724915564741132167032672039119136820676792864,2287505000712779182287735036988013990595924993608947330070499947480864,2018881824267976018633615135793455456277214145138993,155010517409408890761978322569970767772257347441216,7173141379872404703976072889273561828160045973070130,2466284012995898674468718155208727595669386174801,2466284012995898674468718155208727595669386174801,1338918187499773435939350767372204781382291491947024,21009086036631729449177969470296568407554036105760,160947867811065683867180792202880667539609573397072,12377000647293750907105068196763977055022450651443778,163962214938060671135975892170358001267649942159712,102213770760830022841870207988095043687186788262433,1257074095809242872519944416740092932281559273210384,60652317949232471105452920557725745315721208140320,3745097945660438727896942383835475237868327174480,3014347126994987268795099967477333728040360878401,3653754093327257295509212081790707549139831361856,3745097945660438727896942383835475237868327149905,1257074095809242872519944416740092932281559273210384,102213770760830022841870207988095043687186788262433,60652317949232471105452920557725745315721208140320,3745097945660438727896942383835475237868327178577,3745097945660438727896942383835475237868327149905,107511714196154545920358565506691569633439545299504,4523172962618310612223504258890008820467352775288353501087995003746132,7301844867809857342210384884854639501578496169366083,0,1931831132994454113568108157944791848918957663195575,3745097945660438727896942383835475237868327145808,107511714196154545920358565506691569633439545299504,10114413425000846826860988615115081405217610237481488,10114413425000846826860988615115081405217610237481488,2064645094286899916259868017117884068330190628205122,12740549179579813008008234798902152456161863785808144,12500406191795879022260891834826458202494648225632832,195293156288341902444967385771713318501523989099075,195293156288341902444967385771713318501523986616897,14691288490007235678080603129370211216647619601531424,2374940160662717242080987853163959906940890386752,2374940160662717242080987853163959906940890386752,10670514798005255387237490693963627094196692078567777,0,141217595707098494471431046961210846774254489981473,15734252595947501273083707718117368686549584608526693,130127545049753308059045630474697358529917620395973083257325703665474,201230506689998695550169855404623218268876212572753,2466284012995898674468718155208727595669386170704,2466284012995898674468718155208727595669386170704,639406966332270026714112114313373821099470643554]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem verified : Classified pivot :=
  classify (K := keys) (ps := proofs) sum_ok (by decide +kernel) (by decide +kernel)
end AwayOrbit.Section0
end
-- === END W30AwayLightOrbit0.lean ===

-- === BEGIN W30AwayLightOrbit1.lean ===
section
namespace AwayOrbit.Section1
def pivot := 3713193657873
theorem verified : Classified pivot := by
  intro t h
  have m : AwayHex.test t := h
  refine ⟨AwayHex.bounded m,?_⟩
  intro V G
  obtain ⟨b,w,iso⟩ := AwayHex.iso m G
  exact ⟨b,w,Or.inl iso⟩
end AwayOrbit.Section1
end
-- === END W30AwayLightOrbit1.lean ===

-- === BEGIN W30AwayLightOrbit2.lean ===
section
namespace AwayOrbit.Section2
open AwayHex (Tail)
open AwayCycle
open AwayRoute
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def pivot := 926182029969
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def rows : List Nat := [930292446636,2368838055276,928138148532,2231392025268,913381013916,911365126812,1269863299404,1132555680396,929235481902,929194588854,1934173944486,1410322152078,2300135355693,2300094462645,1731253516965,2289465047709,931383140625,2437574480145,930326167953,896234801553,2368871776593,170385262929,928167709329,2231421586065,894218914449,33077643921,931338087057,1936053136017,312958053009,2437529426577,1868424174225,2409724238481]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem rows_ok : first pivot = rows := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e0 : extend pivot 930292446636 = [(930292446636,930285284544,3748085748288),(930292446636,1342290645612,3748085748288),(930292446636,895273010604,2316907103616),(930292446636,895273010604,3712066857324)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e1 : extend pivot 2368838055276 = [(2368838055276,2368830889152,3730337356032)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e2 : extend pivot 928138148532 = [(928138148532,928133491950,3745934025309),(928138148532,2418492004992,2454344811072),(928138148532,103438674612,117179230644)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e3 : extend pivot 2231392025268 = [(2231392025268,2231387630829,3711009892653),(2231392025268,1961883036288,1285427259648)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e4 : extend pivot 913381013916 = [(913381013916,913377979584,3730641703488),(913381013916,2424622469724,3730641703488)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e5 : extend pivot 911365126812 = [(911365126812,911362416930,2248170873102),(911365126812,1319387126400,1354434822720),(911365126812,292886997669,2385609811200),(911365126812,292886997669,3728072426085),(911365126812,895108066524,3749105181276)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e6 : extend pivot 1269863299404 = [(1269863299404,1269860195520,3748053964032),(1269863299404,1269860195520,1285731607104)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e7 : extend pivot 1132555680396 = [(1132555680396,1945378286208,3731698926144),(1132555680396,1945378286208,2385609811200),(1132555680396,101612596428,3746963464524),(1132555680396,1135053068940,3746963464524)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e8 : extend pivot 929235481902 = [(929235481902,929228836032,3731698926144),(929235481902,948560368896,1354434822720),(929235481902,1310413967982,1354434822720),(929235481902,1959776035182,3746963464524),(929235481902,896329975086,2385609811200)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e9 : extend pivot 929194588854 = [(929194588854,929190980844,3714485396076),(929194588854,35792931510,48476530998)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e10 : extend pivot 1934173944486 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e11 : extend pivot 1410322152078 = [(1410322152078,1377036296811,1423554011712)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e12 : extend pivot 2300135355693 = [(2300135355693,2300128447680,3729280387392),(2300135355693,2281093276077,3711314240109)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e13 : extend pivot 2300094462645 = [(2300094462645,2300090592492,3712066857324),(2300094462645,170378003061,3748085748288),(2300094462645,2285030394549,2316907103616)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e14 : extend pivot 1731253516965 = [(1731253516965,1731733121664,1767170450304)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e15 : extend pivot 2289465047709 = [(2289465047709,159647949405,3745934025309)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e16 : extend pivot 931383140625 = [(931383140625,175385010780,3749105181276),(931383140625,931381331328,1354434822720),(931383140625,911362416930,2248170873102)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e17 : extend pivot 2437574480145 = [(2437574480145,2424622469724,3730641703488),(2437574480145,2437572674880,1216724552064)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e18 : extend pivot 930326167953 = [(930326167953,930324374784,1285731607104),(930326167953,2281093276077,3711314240109)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e19 : extend pivot 896234801553 = [(896234801553,2407694189166,2454344811072),(896234801553,914604018048,2454344811072),(896234801553,82338458013,117179230644),(896234801553,82338458013,3745934025309)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e20 : extend pivot 2368871776593 = [(2368871776593,2356976730717,3731698926144),(2368871776593,2368869979392,2385609811200),(2368871776593,1959776035182,3746963464524)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e21 : extend pivot 170385262929 = [(170385262929,170378003061,3748085748288),(170385262929,159647949405,186033005172),(170385262929,159647949405,3745934025309),(170385262929,1338731972928,2316907103616),(170385262929,1925953169742,3712066857324)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e22 : extend pivot 928167709329 = [(928167709329,928176742710,48780878454)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e23 : extend pivot 2231421586065 = [(2231421586065,1338554925666,3749105181276),(2231421586065,1338554925666,1354434822720),(2231421586065,2231430881589,2248170873102),(2231421586065,2200456612494,2248170873102)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e24 : extend pivot 894218914449 = [(894218914449,894219659550,3711009892653),(894218914449,894219659550,2248198398558)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e25 : extend pivot 33077643921 = [(33077643921,33078716685,48476530998),(33077643921,35792931510,48476530998)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e26 : extend pivot 931338087057 = [(931338087057,931347636660,254889501300),(931338087057,1961883036288,1285427259648)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e27 : extend pivot 1936053136017 = [(1936053136017,1936657031589,3723358447872)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e28 : extend pivot 312958053009 = [(312958053009,292886997669,2385609811200)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e29 : extend pivot 2437529426577 = [(2437529426577,1132446569058,3745934025309),(2437529426577,2437538980212,117179230644),(2437529426577,2418492004992,2454344811072),(2437529426577,1375604791974,3712066857324),(2437529426577,2849846143347,3712066857324)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e30 : extend pivot 1868424174225 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e31 : extend pivot 2409724238481 = [(2409724238481,1104048757413,3715824951909)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def tails : List Tail := [(930292446636,930285284544,3748085748288),(930292446636,1342290645612,3748085748288),(930292446636,895273010604,2316907103616),(930292446636,895273010604,3712066857324),(2368838055276,2368830889152,3730337356032),(928138148532,928133491950,3745934025309),(928138148532,2418492004992,2454344811072),(928138148532,103438674612,117179230644),(2231392025268,2231387630829,3711009892653),(2231392025268,1961883036288,1285427259648),(913381013916,913377979584,3730641703488),(913381013916,2424622469724,3730641703488),(911365126812,911362416930,2248170873102),(911365126812,1319387126400,1354434822720),(911365126812,292886997669,2385609811200),(911365126812,292886997669,3728072426085),(911365126812,895108066524,3749105181276),(1269863299404,1269860195520,3748053964032),(1269863299404,1269860195520,1285731607104),(1132555680396,1945378286208,3731698926144),(1132555680396,1945378286208,2385609811200),(1132555680396,101612596428,3746963464524),(1132555680396,1135053068940,3746963464524),(929235481902,929228836032,3731698926144),(929235481902,948560368896,1354434822720),(929235481902,1310413967982,1354434822720),(929235481902,1959776035182,3746963464524),(929235481902,896329975086,2385609811200),(929194588854,929190980844,3714485396076),(929194588854,35792931510,48476530998),(1410322152078,1377036296811,1423554011712),(2300135355693,2300128447680,3729280387392),(2300135355693,2281093276077,3711314240109),(2300094462645,2300090592492,3712066857324),(2300094462645,170378003061,3748085748288),(2300094462645,2285030394549,2316907103616),(1731253516965,1731733121664,1767170450304),(2289465047709,159647949405,3745934025309),(931383140625,175385010780,3749105181276),(931383140625,931381331328,1354434822720),(931383140625,911362416930,2248170873102),(2437574480145,2424622469724,3730641703488),(2437574480145,2437572674880,1216724552064),(930326167953,930324374784,1285731607104),(930326167953,2281093276077,3711314240109),(896234801553,2407694189166,2454344811072),(896234801553,914604018048,2454344811072),(896234801553,82338458013,117179230644),(896234801553,82338458013,3745934025309),(2368871776593,2356976730717,3731698926144),(2368871776593,2368869979392,2385609811200),(2368871776593,1959776035182,3746963464524),(170385262929,170378003061,3748085748288),(170385262929,159647949405,186033005172),(170385262929,159647949405,3745934025309),(170385262929,1338731972928,2316907103616),(170385262929,1925953169742,3712066857324),(928167709329,928176742710,48780878454),(2231421586065,1338554925666,3749105181276),(2231421586065,1338554925666,1354434822720),(2231421586065,2231430881589,2248170873102),(2231421586065,2200456612494,2248170873102),(894218914449,894219659550,3711009892653),(894218914449,894219659550,2248198398558),(33077643921,33078716685,48476530998),(33077643921,35792931510,48476530998),(931338087057,931347636660,254889501300),(931338087057,1961883036288,1285427259648),(1936053136017,1936657031589,3723358447872),(312958053009,292886997669,2385609811200),(2437529426577,1132446569058,3745934025309),(2437529426577,2437538980212,117179230644),(2437529426577,2418492004992,2454344811072),(2437529426577,1375604791974,3712066857324),(2437529426577,2849846143347,3712066857324),(2409724238481,1104048757413,3715824951909)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sum_ok : allTails pivot = tails := by
  rw [allTails,rows_ok]
  simp only [rows,List.flatMap_cons,List.flatMap_nil,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31]
  rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def keys : Keys := [(false,107304,1108499,172851,87668),(true,108648,1394568,1718920,1716757),(false,107304,1170561,722729,549612),(true,108648,1590106,1448986,1447558)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def proofs : List Nat := [181500234586031506154420110162953397503521128776225,14685351139605578884975400659737301316880267373740560,9793705159459046817747667524635902050091861516259889,155649924375741160788692434684284141593356816388673,2374940160662717242080987853163959906940890390849,188716398920352839313050804024490044913072295383600,12881127368320579232452951733749049929115018543534673,155649924375741160788692434684284141593356816388673,3745097945660438727896942383835475237868327145808,2374940160662717242080987853163959906940890390849,2466284012995898674468718155208727595669386178898,2466284012995898674468718155208727595669386178898,176202291150706983075931752644356871557268372984336,0,175508517027543676469929923804102128096967338675506029448041610888976,15071187571860937255381173455574400034069433813831952,9921677896577834004522877677800621582000483861537345,2557627865329080106856448457253495284397881962850,2557627865329080106856448457253495284397881962850,14235208635307660786168665731260686146826240234390048,216484930029639994758920815846099422286535013728784,9921677896577834004522877677800621582000483861537345,9962599942423099286232580853116677506550849972740673,181500234586031506154420110162953397503521128776225,34877447335131210391206167968851859049167727260122829433416895203105,9911082009707184958365900962763428530107978129117639,134640838339109431339514465213987573185802794992144,0,2374940160662717242080987853163959906940890419521,3197034831661350133570560571566869105497352442208,10121446901630501797154843848372528517249704027521363,3745097945660438727896942383835475237868327174480,3745097945660438727896942383835475237868327145808,9447329271411622826133394219282142974433405141549584,2022992297622969183091062999385470002269996549272131,147154946108755287576633516594120746541606716060210,456719261665907161938651510223838443642479079747,10633977257071982814282398573145720018705294376599907,135280245305441701366228577328300947006902263616016,140578188740766224444716934846897472953155019407905,8997186767113704727326659290805527804379378004034080,3105690979328168701182830269522101416768856666450,3836441797993620160284672685880242926596822958432,3836441797993620160284672685880242926596822937954,3745097945660438727896942383835475237868327145808,14685351139605578884975400659737301316880267375575568,67229075317221534237369502304949018904172901179953,12880396617501913780993849891332691787605190686806608,201230506689998695550169855404623218268876222280275,135280245305441701366228577328300947006902263616016,140578188740766224444716934846897472953155019407905,8997186767113704727326659290805527804379378004034080,224979908296625867970979733936262817338285121901089,15025698333399012902052083765156105725082642911334672,162401949219911270456658511396121720398610621949229138745510286071633,67229075317221534237369502304949018904172901179953,0,3836441797993620160284672685880242926596822929760,1965080295243732154957241987889087287616130363019792,236854609099939454181384673202082616872989571977793,67229075317221534237369502304949018904172901179953,9964974882583762003474661840969841466457790962213442,2466284012995898674468718155208727595669386170704,2466284012995898674468718155208727595669386170704,2557627865329080106856448457253495284397881954656,2557627865329080106856448457253495284397881954656,2374940160662717242080987853163959906940890419521,2374940160662717242080987853163959906940890419521,456719261665907161938651510223838443642479071553,12874367923247923806456259691397737120149109872562498,0,67229075317221534237369502304949018904172901179953,195293156288341902444967385771713318501523986616897,7699281969311529754529399429051423715236181705085384,123245473336132985092281289280580357519613271552671252278813414135600,13162192401949778499909997873140800107332600289042785]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem verified : Classified pivot :=
  classify (K := keys) (ps := proofs) sum_ok (by decide +kernel) (by decide +kernel)
end AwayOrbit.Section2
end
-- === END W30AwayLightOrbit2.lean ===

-- === BEGIN W30AwayLightOrbit3.lean ===
section
namespace AwayOrbit.Section3
open AwayHex (Tail)
open AwayCycle
open AwayRoute
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def pivot := 376416438993
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def rows : List Nat := [381600597420,2437413537132,364689164700,361602116316,379486668078,396481907430,1925574232806,2300008138029,2850032386341,1722653805285,2289321052893,2918624723217,788832389457,380521466577,2368688409297,397428771537,378407021265,2231282752209,582808132305,1926521096913,861629254353,1791246142161]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem rows_ok : first pivot = rows := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e0 : extend pivot 381600597420 = [(381600597420,381608340750,804662095104),(381600597420,1824393724524,3749142970944),(381600597420,397425907116,3712066857324),(381600597420,2270115595692,2316907103616),(381600597420,2270115595692,3713274892908)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e1 : extend pivot 2437413537132 = [(2437413537132,2437421280525,598098128166),(2437413537132,2899126977894,598098128166),(2437413537132,2407821673068,2454344811072),(2437413537132,2407821673068,3713274892908)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e2 : extend pivot 364689164700 = [(364689164700,1377232161165,3745906499853),(364689164700,2906729677404,3731698926144),(364689164700,396405844380,1766503557504)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e3 : extend pivot 361602116316 = [(361602116316,361606596750,3728072426085),(361602116316,361606596750,2248170873102),(361602116316,1800419044032,1835357332032),(361602116316,397613883996,1835357332032)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e4 : extend pivot 379486668078 = [(379486668078,379494411660,667256171904),(379486668078,2341215863406,2385247298112)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e5 : extend pivot 396481907430 = [(396481907430,396486305964,3713274892908),(396481907430,381458956914,3749142970944),(396481907430,2389316061888,3749142970944),(396481907430,364847940198,2454344811072),(396481907430,602856827622,598098128166)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e6 : extend pivot 1925574232806 = [(1925574232806,1961017797312,3747718545984)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e7 : extend pivot 2300008138029 = [(2300008138029,2300015881548,2316873572748),(2300008138029,2280936898989,3711160959597)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e8 : extend pivot 2850032386341 = [(2850032386341,2850043254912,1835357332032),(2850032386341,2830424278437,3728072426085),(2850032386341,788959142181,2248170873102)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e9 : extend pivot 1722653805285 = [(1722653805285,1754876926656,1766503557504)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e10 : extend pivot 2289321052893 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e11 : extend pivot 2918624723217 = [(2918624723217,2906729677404,3731698926144),(2918624723217,2918628595008,1766503557504),(2918624723217,2231430881589,2248170873102),(2918624723217,582665707827,3745906499853),(2918624723217,2922011099406,2248170873102)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e12 : extend pivot 788832389457 = [(788832389457,788836785408,3749142970944),(788832389457,788836785408,804662095104),(788832389457,1376175196494,3712066857324),(788832389457,2849846143347,3712066857324)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e13 : extend pivot 380521466577 = [(380521466577,380512690803,3748085748288),(380521466577,1411062028992,1903909480704)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e14 : extend pivot 2368688409297 = [(2368688409297,2368679891571,3730186359396),(2368688409297,1959592798926,3746292376428)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e15 : extend pivot 397428771537 = [(397428771537,361491972723,3749142970944),(397428771537,397425907116,3712066857324),(397428771537,1428506073792,804662095104)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e16 : extend pivot 378407021265 = [(378407021265,378399277683,3731698926144),(378407021265,1427448851136,3731698926144),(378407021265,1752461028045,1766503557504),(378407021265,1752461028045,3745906499853)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e17 : extend pivot 2231282752209 = [(2231282752209,2231274750579,3728072426085),(2231282752209,2200597244622,2248170873102),(2231282752209,2850043254912,1835357332032),(2231282752209,1754876926656,3748053964032),(2231282752209,1754876926656,1766503557504)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e18 : extend pivot 582808132305 = [(582808132305,2918699913843,3713274892908),(582808132305,602856827622,598098128166),(582808132305,1731716602560,2454344811072)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e19 : extend pivot 1926521096913 = [(1926521096913,2270115595692,3713274892908)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e20 : extend pivot 861629254353 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e21 : extend pivot 1791246142161 = [(1791246142161,2272279856490,2316303150336)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def tails : List Tail := [(381600597420,381608340750,804662095104),(381600597420,1824393724524,3749142970944),(381600597420,397425907116,3712066857324),(381600597420,2270115595692,2316907103616),(381600597420,2270115595692,3713274892908),(2437413537132,2437421280525,598098128166),(2437413537132,2899126977894,598098128166),(2437413537132,2407821673068,2454344811072),(2437413537132,2407821673068,3713274892908),(364689164700,1377232161165,3745906499853),(364689164700,2906729677404,3731698926144),(364689164700,396405844380,1766503557504),(361602116316,361606596750,3728072426085),(361602116316,361606596750,2248170873102),(361602116316,1800419044032,1835357332032),(361602116316,397613883996,1835357332032),(379486668078,379494411660,667256171904),(379486668078,2341215863406,2385247298112),(396481907430,396486305964,3713274892908),(396481907430,381458956914,3749142970944),(396481907430,2389316061888,3749142970944),(396481907430,364847940198,2454344811072),(396481907430,602856827622,598098128166),(1925574232806,1961017797312,3747718545984),(2300008138029,2300015881548,2316873572748),(2300008138029,2280936898989,3711160959597),(2850032386341,2850043254912,1835357332032),(2850032386341,2830424278437,3728072426085),(2850032386341,788959142181,2248170873102),(1722653805285,1754876926656,1766503557504),(2918624723217,2906729677404,3731698926144),(2918624723217,2918628595008,1766503557504),(2918624723217,2231430881589,2248170873102),(2918624723217,582665707827,3745906499853),(2918624723217,2922011099406,2248170873102),(788832389457,788836785408,3749142970944),(788832389457,788836785408,804662095104),(788832389457,1376175196494,3712066857324),(788832389457,2849846143347,3712066857324),(380521466577,380512690803,3748085748288),(380521466577,1411062028992,1903909480704),(2368688409297,2368679891571,3730186359396),(2368688409297,1959592798926,3746292376428),(397428771537,361491972723,3749142970944),(397428771537,397425907116,3712066857324),(397428771537,1428506073792,804662095104),(378407021265,378399277683,3731698926144),(378407021265,1427448851136,3731698926144),(378407021265,1752461028045,1766503557504),(378407021265,1752461028045,3745906499853),(2231282752209,2231274750579,3728072426085),(2231282752209,2200597244622,2248170873102),(2231282752209,2850043254912,1835357332032),(2231282752209,1754876926656,3748053964032),(2231282752209,1754876926656,1766503557504),(582808132305,2918699913843,3713274892908),(582808132305,602856827622,598098128166),(582808132305,1731716602560,2454344811072),(1926521096913,2270115595692,3713274892908),(1791246142161,2272279856490,2316303150336)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sum_ok : allTails pivot = tails := by
  rw [allTails,rows_ok]
  simp only [rows,List.flatMap_cons,List.flatMap_nil,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21]
  rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def keys : Keys := [(false,144705,694680,1714881,1591121),(true,108648,1656641,1457281,1454166),(true,108648,1360282,1706586,1705613),(false,144705,469315,1448986,1425802)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def proofs : List Nat := [134640838339109431339514465213987573185802793157136,0,155010517409408890761978322569970767772257345901121,3755145769417088685459592717060399683628462319341959,269820852168363892953899213194675970375460653674031801858096980694866,134640838339109431339514465213987573185802793157136,3842835867656942860551813807023376664807818255143457,9863035143379931524929954823887880725836789817807376,155649924375741160788692434684284141593356817928768,217124336995972264785634927960412796107634484187664,14276770088119258337905083018691055445197705816052256,195293156288341902444967385771713318501523990258241,11657759154022280308484079798463476273974274699039264,217124336995972264785634927960412796107634484187664,15117864280403192967331303639919276323009694892589634,12498853346306214937910300419691697151786263775576642,3836441797993620160284672685880242926596822933857,3471066388660894430733751477701172171682839802329,0,2429781906756967248403771366778243752302268278739108284897910153549600,13249243093223300404975504850989463714690856553058657,195293156288341902444967385771713318501523986911810,236215202133607184154670561087769243051890099360320,10283947614931231565372616055710170235497698170507552,548063113999088594326381812268606132370974794064,3745097945660438727896942383835475237868327145808,1929456192833791396326027170091627889012016886440481,223061687397629057890837397593322695874986710467105,9920764458054502190199000374780173905113198769766978,12902867205175876413361231545635704639032400506610001,135280245305441701366228577328300947006902263616016,0,27393387343523032920356988768928177261130100316753813554604177631025,60012910982900201078738808443412371494621737652768,12875007330214256076482973803512050493970209328079186,223701094363961327917551509707636069696086182760993,2106115203246164286563897574246208599012927818207809,9963878756355763826286009077345304254193048801514048,60012910982900201078738808443412371494621737652768,2374940160662717242080987853163959906940890419521,2374940160662717242080987853163959906940890419521,2374940160662717242080987853163959906940890386752,2374940160662717242080987853163959906940890386752,60012910982900201078738808443412371494621737652768,15359012050562791948834911637317463021252924045005344,141857002673430764498145159075524220595353962189345,60012910982900201078738808443412371494621737652768,2393482962686353072855697104479047747752775567958610,196571970221006442498395610000340066143722933363266,15106994361975544376877163733975948968051004279890465,60012910982900201078738808443412371494621737652768,0,195293156288341902444967385771713318501523988689474,9371331186270415874386802607980896257411296646287751,49740837405994266854564581035587047994437102520887358761798218426209,60012910982900201078738808443412371494621737652768,12377548710407749995699394578576245661154821614637633,7681926637368225282375730671662917854377767473144403,9874179093364579659681257920737342383861665942331713,13162101058097445318477610142838755339643871910699362]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem verified : Classified pivot :=
  classify (K := keys) (ps := proofs) sum_ok (by decide +kernel) (by decide +kernel)
end AwayOrbit.Section3
end
-- === END W30AwayLightOrbit3.lean ===

-- === BEGIN W30AwayLightOrbit4.lean ===
section
namespace AwayOrbit.Section4
open AwayHex (Tail)
open AwayCycle
open AwayRoute
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def pivot := 3738912963345
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def rows : List Nat := [2501965526445,2227322501901,2360231607069,1402451802549,1976902628778,2045618174754,1702259604234,1109688335154,2295807882606,1773965423790,2845555309926,647285979942,2296024939278,1769838230286,2839117315230,636503735070,371661162705,3120429681873,2776806771921,2892804508881,2433247011153,2982990212433,1911404552337,2959376510097,853416509841,922127829777,694502656785,152934222609,784720882449,2433195502353,1907008793361,756762929937]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem rows_ok : first pivot = rows := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e0 : extend pivot 2501965526445 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e1 : extend pivot 2227322501901 = [(2227322501901,2227310908011,2248198398558),(2227322501901,2210931223326,2248198398558),(2227322501901,189354875661,873328417920),(2227322501901,189354875661,2869649285517)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e2 : extend pivot 2360231607069 = [(2360231607069,2360225993076,917586746496),(2360231607069,2348638661376,2385641595456),(2360231607069,2959379605917,3007082734173)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e3 : extend pivot 1402451802549 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e4 : extend pivot 1976902628778 = [(1976902628778,1976905048419,2802003550542),(1976902628778,1976905048419,1972577051235),(1976902628778,1936805238144,2316907103616),(1976902628778,1930916463210,1972796793408),(1976902628778,2272179213738,2316907103616)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e5 : extend pivot 2045618174754 = [(2045618174754,2045613517227,1999923913323),(2045618174754,2005520751360,2454344811072),(2045618174754,1427144368482,2802003550542),(2045618174754,1427144368482,1422815855202),(2045618174754,1152216001314,2939442488640)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e6 : extend pivot 1702259604234 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e7 : extend pivot 1109688335154 = [(1109688335154,2896394929344,2896492850496)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e8 : extend pivot 2295807882606 = [(2295807882606,371847201390,395748123246)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e9 : extend pivot 1773965423790 = [(1773965423790,1730713928832,2523132630144),(1773965423790,2475116418222,2523132630144)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e10 : extend pivot 2845555309926 = [(2845555309926,372375716454,2385641595456)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e11 : extend pivot 647285979942 = [(647285979942,647293977792,667102891392),(647285979942,1661968132902,1697649861222)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e12 : extend pivot 2296024939278 = [(2296024939278,303160255083,1999923913323),(2296024939278,2296024452288,2316907103616),(2296024939278,2279667215133,1972577051235),(2296024939278,190411836174,2802003550542),(2296024939278,2030475225870,1999923913323)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e13 : extend pivot 1769838230286 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e14 : extend pivot 2839117315230 = [(2839117315230,2839114895778,2869649285517),(2839117315230,2829688622208,873328417920),(2839117315230,159779291742,2248198398558)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e15 : extend pivot 636503735070 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e16 : extend pivot 371661162705 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e17 : extend pivot 3120429681873 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e18 : extend pivot 2776806771921 = [(2776806771921,2776802480739,1972577051235),(2776806771921,2753503243470,2802003550542),(2776806771921,2296024452288,2316907103616)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e19 : extend pivot 2892804508881 = [(2892804508881,1106802754155,2454344811072),(2892804508881,1106802754155,1999923913323),(2892804508881,2892801906036,2939442488640),(2892804508881,2908122049728,2939442488640)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e20 : extend pivot 2433247011153 = [(2433247011153,1427144368482,2802003550542)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e21 : extend pivot 2982990212433 = [(2982990212433,1375604731242,1423554011712)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e22 : extend pivot 1911404552337 = [(1911404552337,1911395002797,1856044081773),(1911404552337,743458661568,706059627840)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e23 : extend pivot 2959376510097 = [(2959376510097,1104672055914,2385641595456),(2959376510097,1447545412782,873328417920),(2959376510097,2959379605917,3007082734173),(2959376510097,2978989001856,917586746496),(2959376510097,845732506752,873328417920)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e24 : extend pivot 853416509841 = [(853416509841,372375716454,2385641595456),(853416509841,372375716454,367830925938),(853416509841,159779291742,2248198398558),(853416509841,853418841408,873328417920),(853416509841,876602532267,2869649285517)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e25 : extend pivot 922127829777 = [(922127829777,2983208813172,3007082734173),(922127829777,922131536256,2385641595456),(922127829777,922131536256,917586746496),(922127829777,945313884963,3007082734173),(922127829777,894803249970,895038074280)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e26 : extend pivot 694502656785 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e27 : extend pivot 152934222609 = [(152934222609,2214508964661,2247808328262)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e28 : extend pivot 784720882449 = [(784720882449,3120612663924,3150962565723),(784720882449,814315809573,3150962565723)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e29 : extend pivot 2433195502353 = [(2433195502353,2433188790900,2454344811072),(2433195502353,2412056226573,1999923913323),(2433195502353,1152216001314,2939442488640)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e30 : extend pivot 1907008793361 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e31 : extend pivot 756762929937 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def tails : List Tail := [(2227322501901,2227310908011,2248198398558),(2227322501901,2210931223326,2248198398558),(2227322501901,189354875661,873328417920),(2227322501901,189354875661,2869649285517),(2360231607069,2360225993076,917586746496),(2360231607069,2348638661376,2385641595456),(2360231607069,2959379605917,3007082734173),(1976902628778,1976905048419,2802003550542),(1976902628778,1976905048419,1972577051235),(1976902628778,1936805238144,2316907103616),(1976902628778,1930916463210,1972796793408),(1976902628778,2272179213738,2316907103616),(2045618174754,2045613517227,1999923913323),(2045618174754,2005520751360,2454344811072),(2045618174754,1427144368482,2802003550542),(2045618174754,1427144368482,1422815855202),(2045618174754,1152216001314,2939442488640),(1109688335154,2896394929344,2896492850496),(2295807882606,371847201390,395748123246),(1773965423790,1730713928832,2523132630144),(1773965423790,2475116418222,2523132630144),(2845555309926,372375716454,2385641595456),(647285979942,647293977792,667102891392),(647285979942,1661968132902,1697649861222),(2296024939278,303160255083,1999923913323),(2296024939278,2296024452288,2316907103616),(2296024939278,2279667215133,1972577051235),(2296024939278,190411836174,2802003550542),(2296024939278,2030475225870,1999923913323),(2839117315230,2839114895778,2869649285517),(2839117315230,2829688622208,873328417920),(2839117315230,159779291742,2248198398558),(2776806771921,2776802480739,1972577051235),(2776806771921,2753503243470,2802003550542),(2776806771921,2296024452288,2316907103616),(2892804508881,1106802754155,2454344811072),(2892804508881,1106802754155,1999923913323),(2892804508881,2892801906036,2939442488640),(2892804508881,2908122049728,2939442488640),(2433247011153,1427144368482,2802003550542),(2982990212433,1375604731242,1423554011712),(1911404552337,1911395002797,1856044081773),(1911404552337,743458661568,706059627840),(2959376510097,1104672055914,2385641595456),(2959376510097,1447545412782,873328417920),(2959376510097,2959379605917,3007082734173),(2959376510097,2978989001856,917586746496),(2959376510097,845732506752,873328417920),(853416509841,372375716454,2385641595456),(853416509841,372375716454,367830925938),(853416509841,159779291742,2248198398558),(853416509841,853418841408,873328417920),(853416509841,876602532267,2869649285517),(922127829777,2983208813172,3007082734173),(922127829777,922131536256,2385641595456),(922127829777,922131536256,917586746496),(922127829777,945313884963,3007082734173),(922127829777,894803249970,895038074280),(152934222609,2214508964661,2247808328262),(784720882449,3120612663924,3150962565723),(784720882449,814315809573,3150962565723),(2433195502353,2433188790900,2454344811072),(2433195502353,2412056226573,1999923913323),(2433195502353,1152216001314,2939442488640)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sum_ok : allTails pivot = tails := by
  rw [allTails,rows_ok]
  simp only [rows,List.flatMap_cons,List.flatMap_nil,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31]
  rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def keys : Keys := [(true,78597,649257,967729,1425522),(true,146049,1587285,85085,541534),(true,146049,1645252,548044,87822),(true,78597,60067,413875,1103088)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def proofs : List Nat := [7290883605529875570323857248609267378931077159064096,194653749322009632418253273657399944680424521339456,66589668350889264210655390190635645083073436197425,6799636367682025826942643684212506748949226214744626,176202291150706983075931752644356871557268372984336,193374935389345092364825049428773197038225579471427,14697682559670558378347744250513344954858614623310384,134640838339109431339514465213987573185802794992144,7518055766282497792672142509794604620798845868434001,20369679070299459422463857355983194586454565618208,29504064303617602661236887560459963459304147018170,1216152049963977590810241241424037007731193510658576,0,20369679070299459422463857355983194586454565618208,36374528316168758786974451619334952915258023188674787080353706182448,13330539121799831879800584819809306957659217806614881,147154946108755287576633516594120746541606716060210,2466284012995898674468718155208727595669386174801,7167934780289413362329972262057010069902521711202593,3471066388660894430733751477701172171682839798049,3471066388660894430733751477701172171682839798049,1288131005602524559531772719435313946449247690420695,2557627865329080106856448457253495284397881958753,3197034831661350133570560571566869105497352474977,9794892629539378176368708018562484030045331710107968,216484930029639994758920815846099422286535013728784,194653749322009632418253273657399944680424521339456,0,128725045587370947367462901289228034560884484531422836125946478610259,176202291150706983075931752644356871557268372984336,12359279939941113709221848518167292123409122370028048,10221651107640001828484183989715638671784863764353617,188076991954020569286336691910176671091972825428530,153731703476744350708550098341344020130058411971136,12113199601755522930369303084458687969974554597851681,3835802391027287890257958573765929552775723865084432,194653749322009632418253273657399944680424518611523,1159701549222071465594623914760370576096982812713505,194653749322009632418253273657399944680424516129345,7629221234571979595888010287383086897981425439248823,15072466385793601795434601679803026781711632405745968,3745097945660438727896942383835475237868327145808,3745097945660438727896942383835475237868327174480,0,10616439237424011979263954355153124622469422658212193,67229075317221534237369502304949018904172903014961,184697269417692856287990670734520266609018479321633,27388274009136366717895591152776758381009546646934276903005508241321,199203636140990930592966758026693695141301595805271227106240235702115,9792152313969382733397076109501140999383476855259442,135280245305441701366228577328300947006902263616016,0,60652317949232471105452920557725745315721208140320,2022809609918302820226287538781380466892539309445698,224340501330293597944265621821949443517185653248545,12039759144479645058729567921614694748236843847787057,60652317949232471105452920557725745315721208140320,12788596045907066441444180937777700260433052650033488,3288378683994531565958290873611636794225848226263,2283596308329535809693257551119192218212394602800,2283596308329535809693257551119192218212394602800,224979908296625867970979733936262817338285120066081,153731703476744350708550098341344020130058411971136,6799636367682025826942643684212506748949226777596465]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem verified : Classified pivot :=
  classify (K := keys) (ps := proofs) sum_ok (by decide +kernel) (by decide +kernel)
end AwayOrbit.Section4
end
-- === END W30AwayLightOrbit4.lean ===

-- === BEGIN W30AwayLightOrbit5.lean ===
section
namespace AwayOrbit.Section5
open AwayHex (Tail)
open AwayCycle
open AwayRoute
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def pivot := 3749106536721
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def rows : List Nat := [1687220326701,1879722103077,1137598697781,1338556158261,2252008444203,1376137107891,1470626423091,1755923022126,2319603847470,90868145382,2835536793894,587451194001,763041536145,37827501201,221871463569,151005027537,862260943761,1824517718289,931383140625,2970817253649,2388198543633,2895673676049]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem rows_ok : first pivot = rows := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e0 : extend pivot 1687220326701 = [(1687220326701,1687218995826,323572597362),(1687220326701,672538689837,619086425517)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e1 : extend pivot 1879722103077 = [(1879722103077,1879720739442,1904060547648),(1879722103077,1907211182373,1903992842304)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e2 : extend pivot 1137598697781 = [(1137598697781,1137597432426,1147870855782),(1137598697781,1153424068902,1147870855782),(1137598697781,2964039475509,873464147136),(1137598697781,2964039475509,77920545717)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e3 : extend pivot 1338556158261 = [(1338556158261,1338554925666,1354434822720),(1338556158261,151002158517,155230069365),(1338556158261,2231430881589,926180256960),(1338556158261,2895184269621,873328417920),(1338556158261,2895184269621,77920545717)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e4 : extend pivot 2252008444203 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e5 : extend pivot 1376137107891 = [(1376137107891,1376141503842,551440690542),(1376137107891,1376141503842,1422815855202),(1376137107891,1428272044416,1766503557504),(1376137107891,1731544295859,1766503557504)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e6 : extend pivot 1470626423091 = [(1470626423091,1452528263466,1450162717290),(1470626423091,1808853787251,1835357332032),(1470626423091,2226097037619,783373905216)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e7 : extend pivot 1755923022126 = [(1755923022126,1755933895296,1766503557504),(1755923022126,1412408214126,1422815855202),(1755923022126,603802439982,551440690542)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e8 : extend pivot 2319603847470 = [(2319603847470,2283107637888,1835357332032)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e9 : extend pivot 90868145382 = [(90868145382,90872539317,77920545717),(90868145382,2358182796480,926180256960),(90868145382,101612596428,926180256960),(90868145382,2976458592870,1147870855782),(90868145382,852149742822,873464147136)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e10 : extend pivot 2835536793894 = [(2835536793894,2833391933568,2833142066496)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e11 : extend pivot 587451194001 = [(587451194001,2972231783010,1422815855202),(587451194001,587448266076,551440690542),(587451194001,1755933895296,1766503557504),(587451194001,2283107637888,1835357332032),(587451194001,2283107637888,1458752658048)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e12 : extend pivot 763041536145 = [(763041536145,2205798224490,1835357332032),(763041536145,2205798224490,1450162717290),(763041536145,763036511580,783373905216),(763041536145,778223343744,783373905216)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e13 : extend pivot 37827501201 = [(37827501201,24489611874,24233550453),(37827501201,37828766556,10274810742)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e14 : extend pivot 221871463569 = [(221871463569,221874825564,2008514112192),(221871463569,1252814609088,1285731607104)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e15 : extend pivot 151005027537 = [(151005027537,151002158517,155230069365),(151005027537,1319387126400,1354434822720),(151005027537,895108066524,926180256960)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e16 : extend pivot 862260943761 = [(862260943761,2976458592870,1147870855782),(862260943761,878648351616,873464147136),(862260943761,106531203996,77920545717)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e17 : extend pivot 1824517718289 = [(1824517718289,1824393724524,1422815855202),(1824517718289,1480735785564,1450162717290),(1824517718289,1824519263616,1835357332032),(1824517718289,2226097037619,783373905216),(1824517718289,2841346244898,1422815855202)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e18 : extend pivot 931383140625 = [(931383140625,175385010780,155230069365),(931383140625,931381331328,1354434822720),(931383140625,931381331328,926180256960),(931383140625,911362416930,155230069365)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e19 : extend pivot 2970817253649 = [] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e20 : extend pivot 2388198543633 = [(2388198543633,2388378161421,2385156981312)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem e21 : extend pivot 2895673676049 = [(2895673676049,2895184269621,77920545717)] := by apply eq_of_beq; decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def tails : List Tail := [(1687220326701,1687218995826,323572597362),(1687220326701,672538689837,619086425517),(1879722103077,1879720739442,1904060547648),(1879722103077,1907211182373,1903992842304),(1137598697781,1137597432426,1147870855782),(1137598697781,1153424068902,1147870855782),(1137598697781,2964039475509,873464147136),(1137598697781,2964039475509,77920545717),(1338556158261,1338554925666,1354434822720),(1338556158261,151002158517,155230069365),(1338556158261,2231430881589,926180256960),(1338556158261,2895184269621,873328417920),(1338556158261,2895184269621,77920545717),(1376137107891,1376141503842,551440690542),(1376137107891,1376141503842,1422815855202),(1376137107891,1428272044416,1766503557504),(1376137107891,1731544295859,1766503557504),(1470626423091,1452528263466,1450162717290),(1470626423091,1808853787251,1835357332032),(1470626423091,2226097037619,783373905216),(1755923022126,1755933895296,1766503557504),(1755923022126,1412408214126,1422815855202),(1755923022126,603802439982,551440690542),(2319603847470,2283107637888,1835357332032),(90868145382,90872539317,77920545717),(90868145382,2358182796480,926180256960),(90868145382,101612596428,926180256960),(90868145382,2976458592870,1147870855782),(90868145382,852149742822,873464147136),(2835536793894,2833391933568,2833142066496),(587451194001,2972231783010,1422815855202),(587451194001,587448266076,551440690542),(587451194001,1755933895296,1766503557504),(587451194001,2283107637888,1835357332032),(587451194001,2283107637888,1458752658048),(763041536145,2205798224490,1835357332032),(763041536145,2205798224490,1450162717290),(763041536145,763036511580,783373905216),(763041536145,778223343744,783373905216),(37827501201,24489611874,24233550453),(37827501201,37828766556,10274810742),(221871463569,221874825564,2008514112192),(221871463569,1252814609088,1285731607104),(151005027537,151002158517,155230069365),(151005027537,1319387126400,1354434822720),(151005027537,895108066524,926180256960),(862260943761,2976458592870,1147870855782),(862260943761,878648351616,873464147136),(862260943761,106531203996,77920545717),(1824517718289,1824393724524,1422815855202),(1824517718289,1480735785564,1450162717290),(1824517718289,1824519263616,1835357332032),(1824517718289,2226097037619,783373905216),(1824517718289,2841346244898,1422815855202),(931383140625,175385010780,155230069365),(931383140625,931381331328,1354434822720),(931383140625,931381331328,926180256960),(931383140625,911362416930,155230069365),(2388198543633,2388378161421,2385156981312),(2895673676049,2895184269621,77920545717)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem sum_ok : allTails pivot = tails := by
  rw [allTails,rows_ok]
  simp only [rows,List.flatMap_cons,List.flatMap_nil,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21]
  rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def keys : Keys := [(true,78597,649320,967792,1425970),(true,146049,1619989,347165,573790),(true,78597,289443,152243,1070321),(true,146049,1641164,580804,349958)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
def proofs : List Nat := [2557627865329080106856448457253495284397881987425,3745097945660438727896942383835475237868327145808,3653754093327257295509212081790707549139831370050,196297938664006898201232419094205763077537440997851,19730272103967189395749745241669820765355096965664,6582694718390719925021784216856183488219048940233249,6503864973827184348871172966191548972846356910842401,153731703476744350708550098341344020130058414101057,19730272103967189395749745241669820765355096965664,161587274777397953893894904317194041360709049684561,0,6577488118807728583375683589639631729961524462444935,14275950667183937335167051437560279652759648722069103667878485538658130,3917646482717818453677364924398041401876455968215568,61931131881897011158881144786352492957920147280416,12505064728264871275312666080230741354619801590309441,10134783104071146286283452472471064599804064559014465,61931131881897011158881144786352492957920147280416,26307029471956252527666326988893094353806790271538,3958568528563083735387068099714097326426822079418896,7326507707939816328955072066406726777535189927596560,155010517409408890761978322569970767772257349808706,101574363794497752815156095873781669866087321473569,10495591320787212944214987165547896970281623211245921,0,15451177997566972014114131512080633619179976397984083,182310804327798163583331664625670403804683169195026121561672840931088,223061687397629057890837397593322695874986708660769,14995098142867397122202194113971108549358596657603137,10163099698294432530323648866104942583309898248622352,0,94358199460176419656525402012245022456536152412688,152452889544079810655121874112717272487859473154625,137581315000877015020945708948062911663427891322582766151282181834562,9412253232115681156096505783296952181961662762910121,159669053878401143813752567974253919897410640323154,7204380977370352753852676652572872377705191066309136,94358199460176419656525402012245022456536152412688,2064645094286899916259868017117884068330190629773889,2557627865329080106856448457253495284397881954656,2557627865329080106856448457253495284397881954656,2557627865329080106856448457253495284397881991522,3197034831661350133570560571566869105497352450402,15401212910340721770598043036862145693445488979743264,223061687397629057890837397593322695874986708660769,94358199460176419656525402012245022456536152412688,6232025669283636406085287587306320331190353378968080,195293156288341902444967385771713318501523988689474,94358199460176419656525402012245022456536152412688,8327306266624772463524409794389463510537389324220878562000276199577360,94358199460176419656525402012245022456536152412688,0,60652317949232471105452920557725745315721208140320,7717002676664166952412619107648108646849509887430976,94358199460176419656525402012245022456536152412688,9841569338081633888318838202907360318985593156309570,182139641552363776181134222277266771324620597514785,9757076274673441063360187673515950206911734641656385,7167386717175414273735645880244741463770150626660624,7256355629347932988881295194436345192591705169465648]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem verified : Classified pivot :=
  classify (K := keys) (ps := proofs) sum_ok (by decide +kernel) (by decide +kernel)
end AwayOrbit.Section5
end
-- === END W30AwayLightOrbit5.lean ===

-- === BEGIN W30AwayNarrow.lean ===
section
namespace AwayIndependent
open Finset AwayRoute
open scoped Classical
noncomputable section
variable {α : Type}
structure Grid (α : Type) where
  A : Finset α
  B : Finset ℝ
  C : Finset ℝ
  D : Finset ℝ
  s : α → ℝ
  na : A.card = 7
  nb : B.card = 7
  nc : C.card = 6
  nd : D.card = 6
  si : Set.InjOn s ↑A
  ns : 0 ∉ A.image s
  nt : 0 ∉ B
  nz : 0 ∉ C
  ou : 1 ∉ D
  nu : 0 ∉ D

namespace Grid
variable (g : Grid α)
def P (f : α → ℝ) (p : α) := f p - g.s p
def Q (f : α → ℝ) (p : α) := f p / g.s p
def away (f : α → ℝ) := 0 ∉ g.A.image (g.P f)
def valid (f : α → ℝ) := g.A.image f = g.B
def omC (x : ℝ) (f : α → ℝ) :=
  g.valid f ∧ g.C.erase x ⊆ g.A.image (g.P f) ∧ x ∉ g.A.image (g.P f) ∧ g.D ⊆ g.A.image (g.Q f)
def omD (y : ℝ) (f : α → ℝ) :=
  g.valid f ∧ g.D.erase y ⊆ g.A.image (g.Q f) ∧ y ∉ g.A.image (g.Q f) ∧ g.C ⊆ g.A.image (g.P f)
def ready (f : ℝ → α → ℝ) : Prop := ∀ y ∈ g.D, g.omD y (f y) ∧ g.away (f y)
structure Labelling (g : Grid α) (f : ℝ → α → ℝ) (base : ℝ) where
  row : Fin 7 ≃ ↥g.A
  P : ℝ → Equiv.Perm (Fin 7)
  S : ℝ → Equiv.Perm (Fin 7)
  col : ∀ y ∈ g.D, ∀ i, f base (row (P y i)) = f y (row i)
  sym : ∀ y ∈ g.D, ∀ i, g.P (f base) (row (S y i)) = g.P (f y) (row i)
  own : ∀ y ∈ g.D, ∀ i, f y (row i) = f base (row i) → S y i = i
  inj : Set.InjOn (f base) ↑g.A


end Grid
variable {b : Bool} {g : Grid ℝ} {f : ℝ → ℝ → ℝ}

structure Layout (b : Bool) (g : Grid ℝ) (f : ℝ → ℝ → ℝ) where
  X : Index → ℝ
  Y : Index → ℝ
  Z : Index → ℝ
  D : U → ℝ
  idrow : g.s = id
  A : univ.image X = g.A
  B : univ.image Y = g.B
  R : univ.image D = g.D
  additive : ∀ c ∈ entries b, X (row c) + Z (lab c) = Y (col c)
  hits : ∀ c ∈ entries b, ∀ h, owns c h = true → f (D h) (X (row c)) = Y (col c)

namespace Layout
variable (L : Layout b g f)

theorem inj {n : ℕ} {F : Fin n → ℝ} (card : (univ.image F).card = n) :
    Function.Injective F := by
  have eq := card_image_iff.mp (show (univ.image F).card = univ.card by rw [card];simp)
  exact fun _ _ e => eq (mem_univ _) (mem_univ _) e

end Layout
open AwayCycle (cy cz uid Key renameX renameY renameZ renameU ValidWord)
open AwayMoves
variable {W : U → Nat} {g : Grid ℝ} {f : ℝ → ℝ → ℝ}

/-- Orient the two opposite users as the identity and the pole.
The remaining users need only satisfy the short path tests. -/
structure Record (W : U → Nat) (g : Grid ℝ) (f : ℝ → ℝ → ℝ) where
  X : Index → ℝ
  Y : Index → ℝ
  Z : Index → ℝ
  D : U → ℝ
  idrow : g.s = id
  A : univ.image X = g.A
  B : univ.image Y = g.B
  R : univ.image D = g.D
  add : ∀ h i j k, AwayMoves.fits W h i j k → X i + Z k = Y j
  played : ∀ h i j k, AwayMoves.fits W h i j k → f (D h) (X i) = Y j

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem image_remap {n : ℕ} (p : Fin n → Fin n) (hp : ∀ i, ∃ j, p j = i) (F : Fin n → ℝ) :
    univ.image (F ∘ p) = univ.image F := by
  ext a
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨p j,rfl⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := hp i
  exact ⟨j,rfl⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
def canonical {b : Bool} (M : Record W g f) (w : Key) (iso : AwayMoves.Isomorphism b W w) :
    Layout b g f where
  X := M.X ∘ renameX w
  Y := M.Y ∘ renameY w
  Z := M.Z ∘ renameZ w
  D := M.D ∘ renameU w
  idrow := M.idrow
  A := (image_remap _ iso.rows _).trans M.A
  B := (image_remap _ iso.cols _).trans M.B
  R := (image_remap _ iso.users _).trans M.R
  additive := by
    intro a m
    obtain ⟨h,hv⟩ := (bounds m).2.2.2
    exact M.add _ _ _ _ (iso.hit a m h hv)
  hits := fun a m h hv => M.played _ _ _ _ (iso.hit a m h hv)

namespace Record
variable (M : Record W g f)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
def valAt (n : Nat) : ℝ :=
  if n < 7 then M.X (idx n)
  else if n < 14 then -M.Y (idx (n-7)) else M.Z (idx (n-14))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem separate {a d : Nat} (r : AwayRoute.diff a d) : M.valAt a ≠ M.valAt d := by
  obtain ⟨a14,d14,div,ne⟩ := r
  by_cases a7 : a < 7
  · have d7 : d < 7 := by omega
    rw [valAt,valAt,if_pos a7,if_pos d7]
    have inj : Function.Injective M.X := Layout.inj (by rw [M.A,g.na])
    intro eq
    have e := congrArg Fin.val (inj eq)
    change a%7 = d%7 at e
    omega
  have d7 : ¬ d < 7 := by omega
  rw [valAt,valAt,if_neg a7,if_neg d7,if_pos a14,if_pos d14]
  have inj : Function.Injective M.Y := Layout.inj (by rw [M.B,g.nb])
  intro eq
  have e := congrArg Fin.val (inj (neg_injective eq))
  change (a-7)%7 = (d-7)%7 at e
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem held (m : ∀ h, ValidWord (W h)) (n : Nat) (v : ℝ) :
    (AwayMoves.coords W n).foldr (fun a x => M.valAt a + x) v = v := by
  let h := uid (n/7)
  let i := idx n
  let j := cy (W h) i.val
  let k := cz (W h) i.val
  have hi : i.val < 7 := i.isLt
  have hj : j < 7 := (m h i).1
  have cell : M.X i + M.Z (idx k) = M.Y (idx j) := M.add h i _ _ ⟨(Nat.mod_eq_of_lt hj).symm,(Nat.mod_eq_of_lt (m h i).2).symm⟩
  change M.valAt i.val + (M.valAt (7+j) + (M.valAt (14+k)+v)) = v
  rw [valAt,if_pos hi,valAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,
    valAt,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  have ix : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [ix,← cell]
  ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem repeated_add (a n : Nat) (v : ℝ) :
    power (fun k x => M.valAt k + x) a n v = n * M.valAt a + v := by
  unfold power
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.foldr_cons,ih,Nat.cast_succ]; ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
def frame (m : ∀ h, ValidWord (W h)) : AwayMoves.Additive W ℝ where
  act := fun a x => M.valAt a + x
  seed := 0
  swap := fun i j v => add_left_comm _ _ _
  zero := M.held m
  free := by
    intro a d n r p v h
    rw [M.repeated_add,M.repeated_add,add_left_inj] at h
    exact M.separate r (mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity) h)
end Record


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem two_paths {s : Bool} {c : AwayCycle.Circle} (M : Record (AwayCycle.word s c) g f)
    (_data : g.ready f) (shape : AwayCycle.Simple s c) : ∃ b, Nonempty (Layout b g f) := by
  have a := M.frame (AwayCycle.validWord shape)
  have distinct : AwayCycle.Distinct s c ℝ := ⟨a.act,a.seed,a.swap,a.zero,a.free⟩
  obtain ⟨w,i⟩ := AwayCycle.normalise (AwayCycle.force shape distinct)
  exact ⟨!s,⟨canonical (b := !s) M w ⟨i.users,i.rows,i.cols,i.hit⟩⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem six_cycle {t : AwayHex.Tail} (M : Record (AwayHex.step t) g f)
    (_data : g.ready f) (shape : AwayHex.test t) : ∃ b, Nonempty (Layout b g f) := by
  obtain ⟨b,w,i⟩ := AwayHex.iso shape (M.frame (AwayHex.bounded shape))
  exact ⟨b,⟨canonical M w i⟩⟩

variable {p : ℝ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
def Matches (T : Grid.Labelling g f p) (D : U ≃ ↥g.D) (W : U → Nat) : Prop :=
  ∀ h (i : Index), cy (W h) i.val = (T.P (D h) i).val ∧ cz (W h) i.val = (T.S (D h) i).val

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem onto {n : ℕ} {A : Finset ℝ} (e : Fin n ≃ ↥A) : univ.image (fun i => (e i).val) = A := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (e i).property
  intro h
  exact mem_image.mpr ⟨e.symm ⟨x,h⟩,mem_univ _,by rw [e.apply_symm_apply]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
def assigned (T : Grid.Labelling g f p) (D : U ≃ ↥g.D)
    (m : Matches T D W) (data : g.ready f) (hp : p ∈ g.D) (r : g.s = id) : Record W g f where
  X := fun i => (T.row i).val
  Y := fun i => f p (T.row i)
  Z := fun i => g.P (f p) (T.row i)
  D := fun h => (D h).val
  idrow := r
  A := onto T.row
  B := by
    have b := (data p hp).1.1
    have e := congrArg (Finset.image (f p)) (onto T.row)
    rw [image_image] at e
    exact e.trans b
  R := onto D
  add := by
    intro h i j k q
    have ej : j = T.P (D h) i := Fin.ext (q.1.symm.trans (m h i).1)
    have ek : k = T.S (D h) i := Fin.ext (q.2.symm.trans (m h i).2)
    rw [ej,ek,T.col _ (D h).property,T.sym _ (D h).property,Grid.P,r,id_eq]
    ring
  played := by
    intro h i j k q
    have ej : j = T.P (D h) i := Fin.ext (q.1.symm.trans (m h i).1)
    rw [ej,T.col _ (D h).property]


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem arranged {t : AwayHex.Tail} (T : Grid.Labelling g f p) (D : U ≃ ↥g.D)
    (m : Matches T D (AwayHex.step t)) (data : g.ready f) (hp : p ∈ g.D) (r : g.s = id)
    (shape : AwayHex.test t) : ∃ b, Nonempty (Layout b g f) :=
  six_cycle (assigned T D m data hp r) data shape

end
end AwayIndependent
end
-- === END W30AwayNarrow.lean ===

-- === BEGIN W30AwayDual.lean ===
section
namespace AwayIndependent
open Finset AwayRoute
open AwayCycle (Key renameX renameY renameZ renameU ValidWord)
open scoped Classical
noncomputable section
variable {b : Bool} {g : Grid ℝ} {f : ℝ → ℝ → ℝ} {W : U → Nat}

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
def reflected (g : Grid ℝ) (r : g.s = id) : Grid ℝ where
  A := g.B
  B := g.A
  C := g.C.image Neg.neg
  D := g.D.image Inv.inv
  s := id
  na := g.nb
  nb := g.na
  nc := by rw [card_image_of_injective _ neg_injective,g.nc]
  nd := by rw [card_image_of_injective _ inv_injective,g.nd]
  si := Set.injOn_id _
  ns := by simpa using g.nt
  nt := by simpa [r] using g.ns
  nz := by simpa using g.nz
  ou := by simpa using g.ou
  nu := by simpa using g.nu

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
def back (g : Grid ℝ) (f : ℝ → ℝ → ℝ) (d y : ℝ) :=
  if h : ∃ x ∈ g.A, f d⁻¹ x = y then h.choose else 0

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
theorem back_at (data : g.ready f) {d x : ℝ} (hd : d ∈ g.D) (hx : x ∈ g.A) :
    back g f d⁻¹ (f d x) = x := by
  have eq : g.A.image (f d) = g.B := (data d hd).1.1
  have inj : Set.InjOn (f d) ↑g.A := card_image_iff.mp (by rw [eq,g.na,g.nb])
  unfold back
  rw [inv_inv]
  have h : ∃ a ∈ g.A, f d a = f d x := ⟨x,hx,rfl⟩
  rw [dif_pos h]
  exact inj h.choose_spec.1 hx h.choose_spec.2

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
theorem reflected_ready (data : g.ready f) (r : g.s = id) :
    (reflected g r).ready (back g f) := by
  intro y0 hy0
  change y0 ∈ g.D.image Inv.inv at hy0
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hy0
  obtain ⟨⟨cover,ratio,avoid,offset⟩,away⟩ := data d hd
  have eq : g.A.image (f d) = g.B := cover
  have q (x : ℝ) (hx : x ∈ g.A) :
      (reflected g r).Q (back g f d⁻¹) (f d x) = (g.Q (f d) x)⁻¹ := by
    change back g f d⁻¹ (f d x) / f d x = (f d x / g.s x)⁻¹
    rw [back_at data hd hx,r,id_eq,inv_div]
  have p (x : ℝ) (hx : x ∈ g.A) :
      (reflected g r).P (back g f d⁻¹) (f d x) = -(g.P (f d) x) := by
    change back g f d⁻¹ (f d x) - f d x = -(f d x - g.s x)
    rw [back_at data hd hx,r,id_eq,neg_sub]
  have fromB {y : ℝ} (hy : y ∈ (reflected g r).A) : ∃ x ∈ g.A, f d x = y :=
    mem_image.mp (show y ∈ g.A.image (f d) by rw [eq]; exact hy)
  have toB {x : ℝ} (hx : x ∈ g.A) : f d x ∈ (reflected g r).A :=
    show f d x ∈ g.B by rw [← eq]; exact mem_image_of_mem _ hx
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · change g.B.image (back g f d⁻¹) = g.A
    ext x
    constructor
    · intro m
      obtain ⟨y,hy,rfl⟩ := mem_image.mp m
      obtain ⟨a,ha,rfl⟩ := fromB hy
      rw [back_at data hd ha]
      exact ha
    intro hx
    exact mem_image.mpr ⟨_,toB hx,back_at data hd hx⟩
  · intro y hy
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    change y ∈ g.D.image Inv.inv at h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have zd : z ≠ d := fun e => ne (congrArg Inv.inv e)
    obtain ⟨a,ha,ea⟩ := mem_image.mp (ratio (mem_erase.mpr ⟨zd,hz⟩))
    exact mem_image.mpr ⟨_,toB ha,(q a ha).trans (congrArg Inv.inv ea)⟩
  · intro m
    obtain ⟨y,hy,e⟩ := mem_image.mp m
    obtain ⟨a,ha,rfl⟩ := fromB hy
    exact avoid (mem_image.mpr ⟨a,ha,inv_injective ((q a ha).symm.trans e)⟩)
  · intro y hy
    change y ∈ g.C.image Neg.neg at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,ea⟩ := mem_image.mp (offset hz)
    exact mem_image.mpr ⟨_,toB ha,(p a ha).trans (congrArg Neg.neg ea)⟩
  intro m
  obtain ⟨y,hy,e⟩ := mem_image.mp m
  obtain ⟨a,ha,rfl⟩ := fromB hy
  exact away (mem_image.mpr ⟨a,ha,neg_eq_zero.mp ((p a ha).symm.trans e)⟩)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
def flippedLayout (M : Record W g f) (data : g.ready f) (w : Key)
    (i : AwayOrbit.Flipped b W w) : Layout b (reflected g M.idrow) (back g f) where
  X := M.Y ∘ renameX w
  Y := M.X ∘ renameY w
  Z := fun a => -M.Z (renameZ w a)
  D := fun h => (M.D (renameU w h))⁻¹
  idrow := rfl
  A := (image_remap _ i.rows _).trans M.B
  B := (image_remap _ i.cols _).trans M.A
  R := by
    have e := congrArg (Finset.image Inv.inv) ((image_remap _ i.users _).trans M.R)
    rw [image_image] at e
    exact e
  additive := by
    intro a m
    obtain ⟨h,hv⟩ := (bounds m).2.2.2
    have e := M.add _ _ _ _ (i.hit a m h hv)
    simp only [Function.comp_apply]
    rw [← e]
    ring
  hits := by
    intro a m h hv
    simp only [Function.comp_apply]
    rw [← M.played _ _ _ _ (i.hit a m h hv)]
    apply back_at data
    · rw [← M.R]
      exact mem_image_of_mem _ (mem_univ _)
    rw [← M.A]
    exact mem_image_of_mem _ (mem_univ _)

end
end AwayIndependent
end
-- === END W30AwayDual.lean ===

-- === BEGIN W30AwayFourGrid.lean ===
section
namespace AwayDiameter
open Finset Function
open scoped Classical
noncomputable section
variable {I H : Type}

/-- If low and high each have m distinct labelled values, then more than one
    label occurs at both ends when the label count is below 2m - 1. -/
theorem gap (F : Finset H) (S : Finset ℝ) (many : S.card + 1 < 2 * F.card)
    (x y lo hi : ℝ) (L R : H → ℝ)
    (injL : Set.InjOn L ↑F) (injR : Set.InjOn R ↑F)
    (left : ∀ h ∈ F, lo ≤ L h ∧ L h - x ∈ S)
    (right : ∀ h ∈ F, R h ≤ hi ∧ R h - y ∈ S) : y - x < hi - lo := by
  let U := F.image fun h => L h - x
  let V := F.image fun h => R h - y
  have ue : U.card = F.card := card_image_iff.mpr
    (fun _ ha _ hb e => injL ha hb (sub_left_inj.mp e))
  have ve : V.card = F.card := card_image_iff.mpr
    (fun _ ha _ hb e => injR ha hb (sub_left_inj.mp e))
  have sub : U ∪ V ⊆ S :=
    union_subset (image_subset_iff.mpr fun h hh => (left h hh).2)
      (image_subset_iff.mpr fun h hh => (right h hh).2)
  have large : 1 < (U ∩ V).card := by
    have h := card_union_add_card_inter U V
    have a := card_le_card sub
    omega
  have bounds (p : ℝ) (hp : p ∈ U ∩ V) : lo ≤ p + x ∧ p + y ≤ hi := by
    obtain ⟨h,hh,a⟩ := mem_image.mp (mem_inter.mp hp).1
    obtain ⟨k,hk,b⟩ := mem_image.mp (mem_inter.mp hp).2
    exact ⟨by rw [← a,sub_add_cancel];exact (left h hh).1,
      by rw [← b,sub_add_cancel];exact (right k hk).1⟩
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp large
  obtain ⟨pl,pr⟩ := bounds p hp
  obtain ⟨ql,qr⟩ := bounds q hq
  rcases lt_or_gt_of_ne ne with lt|lt <;> linarith

/-- A partial packing bound for matchings on any finite real additive grid.
    The number of rows does not enter the numerical hypothesis. -/
theorem meeting [Fintype I] [Nonempty I] (X Y : I → ℝ)
    (xi : Injective X) (yi : Injective Y) (P : H → Equiv.Perm I)
    (F : Finset H) (S : Finset ℝ) (many : S.card + 1 < 2 * F.card)
    (labels : ∀ h ∈ F, ∀ i, Y (P h i) - X i ∈ S) :
    ∃ h ∈ F, ∃ k ∈ F, h ≠ k ∧ ∃ i, P h i = P k i := by
  by_contra! bad
  obtain ⟨a,_,xmin⟩ := exists_min_image univ X univ_nonempty
  obtain ⟨b,_,xmax⟩ := exists_max_image univ X univ_nonempty
  obtain ⟨c,_,ymin⟩ := exists_min_image univ Y univ_nonempty
  obtain ⟨d,_,ymax⟩ := exists_max_image univ Y univ_nonempty
  have rows (i : I) : Set.InjOn (fun h => Y (P h i)) ↑F := by
    intro h hh k hk e
    by_contra ne
    exact bad h hh k hk ne i (yi e)
  have cols (i : I) : Set.InjOn (fun h => X ((P h).symm i)) ↑F := by
    intro h hh k hk e
    by_contra ne
    apply bad h hh k hk ne ((P h).symm i)
    rw [(P h).apply_symm_apply,xi e,(P k).apply_symm_apply]
  have first := gap F S many (X a) (X b) (Y c) (Y d) _ _ (rows a) (rows b)
    (fun h hh => ⟨ymin _ (mem_univ _),labels h hh a⟩)
    (fun h hh => ⟨ymax _ (mem_univ _),labels h hh b⟩)
  have reverse (h : H) (hh : h ∈ F) (i : I) :
      X ((P h).symm i) - Y i ∈ S.image Neg.neg := by
    have t := labels h hh ((P h).symm i)
    rw [(P h).apply_symm_apply] at t
    exact mem_image.mpr ⟨_,t,neg_sub _ _⟩
  have second := gap F (S.image Neg.neg)
    (lt_of_le_of_lt (Nat.add_le_add_right card_image_le 1) many)
    (Y c) (Y d) (X a) (X b) _ _ (cols c) (cols d)
    (fun h hh => ⟨xmin _ (mem_univ _),reverse h hh c⟩)
    (fun h hh => ⟨xmax _ (mem_univ _),reverse h hh d⟩)
  exact lt_asymm first second

end
end AwayDiameter
namespace AwayPitch
open Finset
open scoped Classical
noncomputable section

def hits (u v d : ℝ) (x y : Index) := (y.val:ℝ) - v = d * ((x.val:ℝ) - u)
def shadow (u v d : ℝ) := univ.filter fun x => ∃ y, hits u v d x y

structure Accepted (u v d : ℝ) (i : Dir) : Prop where
  slope : q i * d = (p i : ℝ)
  one : ∃ x y, hits u v d x y
  left : q i = 3 → ∀ x : Index, x.val = 0 ∨ x.val = 6 → ∃ y, hits u v d x y
  right : (p i).natAbs = 3 → ∀ y : Index, y.val = 0 ∨ y.val = 6 → ∃ x, hits u v d x y

theorem ordered (A : Finset Index) (n : 3 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a < b ∧ b < c := by
  have np := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨a,ha,lo⟩ := exists_min_image A id np
  obtain ⟨c,hc,hi⟩ := exists_max_image A id np
  have mid : ∃ b ∈ A, b ≠ a ∧ b ≠ c := by
    by_contra h
    have sub : A ⊆ {a,c} := by
      intro b hb
      by_cases e : b = a
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by
        by_contra g
        exact h ⟨b,hb,e,g⟩)))
    have w := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_singleton] at w
    omega
  obtain ⟨b,hb,l,r⟩ := mid
  exact ⟨a,ha,b,hb,c,hc,lt_of_le_of_ne (lo b hb) l.symm,lt_of_le_of_ne (hi b hb) r⟩

variable {u v d : ℝ} {i j : Dir}
theorem rich (nz : d ≠ 0) (nu : d ≠ 1) (size : 3 ≤ (shadow u v d).card) :
    ∃ i, Accepted u v d i := by
  obtain ⟨a,ha,b,hb,c,hc,ab,bc⟩ := ordered _ size
  obtain ⟨x,hx⟩ := (mem_filter.mp ha).2
  obtain ⟨y,hy⟩ := (mem_filter.mp hb).2
  obtain ⟨z,hz⟩ := (mem_filter.mp hc).2
  have diff {l r s t : Index} (h : hits u v d l s) (g : hits u v d r t) :
      (distance s t : ℝ) = d * (distance l r : ℝ) := by
    unfold hits at h g
    unfold distance
    push_cast
    linear_combination g - h
  have dab : (distance a b : ℝ) ≠ 0 := by
    unfold distance
    push_cast
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt (show a.val < b.val from ab)).symm)
  have e := diff hx hy
  have e' := diff hx hz
  have xy : distance x y ≠ 0 := by
    intro g
    rw [g,Int.cast_zero] at e
    exact mul_ne_zero nz dab e.symm
  have no : distance x y ≠ distance a b := by
    intro g
    rw [g] at e
    exact nu (mul_right_cancel₀ dab (e.symm.trans (one_mul _).symm))
  have line : distance x y * distance a c = distance x z * distance a b := by
    have k : (distance x y : ℝ) * distance a c = (distance x z : ℝ) * distance a b := by
      rw [e,e']
      ring
    exact_mod_cast k
  obtain ⟨i,hq,l,r⟩ := slopes a b c ab bc x y z xy no line
  refine ⟨i,?_,⟨a,x,hx⟩,?_,?_⟩
  · apply mul_right_cancel₀ dab
    rw [mul_assoc,← e]
    exact_mod_cast hq
  · intro eq k h
    obtain ⟨ea,ec⟩ := l eq
    rcases h with h|h
    · exact ⟨x,(show a = k from Fin.ext (ea.trans h.symm)) ▸ hx⟩
    exact ⟨z,(show c = k from Fin.ext (ec.trans h.symm)) ▸ hz⟩
  intro eq k h
  rcases r eq with ⟨ex,ez⟩|⟨ex,ez⟩ <;> rcases h with h|h
  · exact ⟨a,(show x = k from Fin.ext (ex.trans h.symm)) ▸ hx⟩
  · exact ⟨c,(show z = k from Fin.ext (ez.trans h.symm)) ▸ hz⟩
  · exact ⟨c,(show z = k from Fin.ext (ez.trans h.symm)) ▸ hz⟩
  exact ⟨a,(show x = k from Fin.ext (ex.trans h.symm)) ▸ hx⟩

def integral (x : ℝ) := ∃ k : ℤ, (k:ℝ) = x

theorem scaled (a : Accepted u v d i) {x y : Index} (h : hits u v d x y) :
    (q i:ℝ)*((y.val:ℝ)-v) = (p i:ℝ)*((x.val:ℝ)-u) := by
  unfold hits at h
  rw [h,← mul_assoc,a.slope]

theorem phase (a : Accepted u v d i) : integral (q i*v-p i*u) := by
  obtain ⟨x,y,h⟩ := a.one
  refine ⟨q i * y.val - p i * x.val,?_⟩
  push_cast
  linear_combination scaled a h

theorem absolute {z : ℤ} (h : integral ((z:ℝ)*u)) : integral ((z.natAbs:ℝ)*u) := by
  obtain ⟨n,e⟩ := h
  rcases Int.natAbs_eq z with g|g
  · refine ⟨n,?_⟩
    rw [e]
    have w := congrArg (fun t : ℤ => (t:ℝ)) g
    rw [Int.cast_natCast] at w
    rw [w]
  refine ⟨-n,?_⟩
  rw [Int.cast_neg,e,← neg_mul]
  have a : -z = (z.natAbs:ℤ) := by omega
  rw [← Int.cast_neg,a,Int.cast_natCast]

theorem pair_integral (hi : integral (q i*v-p i*u)) (hj : integral (q j*v-p j*u)) :
    integral (((det i j).natAbs:ℝ)*u) ∧ integral (((det i j).natAbs:ℝ)*v) := by
  obtain ⟨a,ea⟩ := hi
  obtain ⟨b,eb⟩ := hj
  constructor
  · apply absolute
    refine ⟨q i*b-q j*a,?_⟩
    unfold det
    push_cast
    rw [ea,eb]
    ring
  apply absolute
  refine ⟨p i*b-p j*a,?_⟩
  unfold det
  push_cast
  rw [ea,eb]
  ring

theorem period {S : Finset Dir} (size : 6 ≤ S.card)
    (all : ∀ i ∈ S, ∀ j ∈ S, integral (((det i j).natAbs:ℝ)*u)) : integral u := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let P := fun n : ℕ => 0 < n ∧ integral ((n:ℝ)*u)
  have has : ∃ n, P n := ⟨(det a b).natAbs,(sep a b ne).1,all a ha b hb⟩
  let n := Nat.find has
  have spec : P n := Nat.find_spec has
  have bound : n ≤ 18 := (Nat.find_min' has
    (show P (det a b).natAbs from ⟨(sep a b ne).1,all a ha b hb⟩)).trans (sep a b ne).2
  have divides (m : ℕ) (hm : integral ((m:ℝ)*u)) : m%n = 0 := by
    by_contra bad
    apply Nat.find_min has (Nat.mod_lt m spec.1)
    refine ⟨Nat.pos_of_ne_zero bad,?_⟩
    obtain ⟨c,ec⟩ := hm
    obtain ⟨d,ed⟩ := spec.2
    refine ⟨c-(m/n:ℕ)*d,?_⟩
    have e : (↑(m%n:ℕ):ℝ) + n*↑(m/n:ℕ) = m := by exact_mod_cast Nat.mod_add_div m n
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    rw [ec,ed]
    linear_combination -u*e
  by_cases one : n = 1
  · have h := spec.2
    rwa [one,Nat.cast_one,one_mul] at h
  have positive := spec.1
  have sub : S ⊆ (block a n).toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_finRange j,beq_iff_eq.mpr (divides _ (all a ha j hj))⟩)
  have bad := (card_le_card sub).trans ((List.toFinset_card_le _).trans
    (periods a ⟨n,by omega⟩ (by exact show 2 ≤ n by omega)))
  omega



def external (x : ℝ) := x < 0 ∨ 6 < x

theorem ext_of_int (h : integral u) (m : ∀ i : Index, (i.val:ℝ) ≠ u) : external u := by
  obtain ⟨z,rfl⟩ := h
  by_cases lo : z < 0
  · exact Or.inl (by exact_mod_cast lo)
  by_cases hi : 6 < z
  · exact Or.inr (by exact_mod_cast hi)
  exact (m ⟨z.toNat,by omega⟩ (by
    change ((z.toNat:ℕ):ℝ) = z
    exact_mod_cast (Int.toNat_of_nonneg (le_of_not_gt lo)))).elim

def margin (x : ℝ) := if x < 0 then -x else x-6
def near (x : ℝ) : Index := if x < 0 then 0 else 6

theorem near_extreme (x : ℝ) : (near x).val = 0 ∨ (near x).val = 6 := by
  unfold near
  split <;> decide

theorem edges (hu : external u) (i : Index) :
    0 < margin u ∧ margin u ≤ |(i.val:ℝ) - u| ∧ |((near u).val:ℝ) - u| = margin u := by
  have up : (i.val:ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  unfold margin near
  rcases hu with hu|hu
  · rw [if_pos hu,if_pos hu,abs_of_nonneg (by linarith : 0 ≤ (i.val:ℝ) - u)]
    change 0 < -u ∧ _ ∧ |((0:ℕ):ℝ)-u| = -u
    rw [Nat.cast_zero,zero_sub,abs_of_pos (by linarith : 0 < -u)]
    exact ⟨by linarith,by linarith,rfl⟩
  have a : ¬u < 0 := by linarith
  rw [if_neg a,if_neg a,abs_of_nonpos (by linarith : (i.val:ℝ) - u ≤ 0)]
  change _ ∧ _ ∧ |((6:ℕ):ℝ)-u| = _
  norm_num
  rw [abs_of_neg (by linarith : 6 - u < 0)]
  exact ⟨by linarith,by linarith,by ring⟩

theorem abs_slope (a : Accepted u v d i) {x y : Index} (h : hits u v d x y) :
    (q i:ℝ)*|(y.val:ℝ)-v| = ((p i).natAbs:ℝ)*|(x.val:ℝ)-u| := by
  have pos : 0 < (q i:ℝ) := by exact_mod_cast (basic i).1
  have ns : |(p i:ℝ)| = ((p i).natAbs:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have e := congrArg abs (scaled a h)
  rw [abs_mul,abs_mul,abs_of_pos pos,ns] at e
  exact e

theorem boundary (a : Accepted u v d i) (hu : external u) (hv : external v) :
    (q i = 3 → margin v < margin u) ∧
    ((p i).natAbs = 3 → margin u < margin v) := by
  constructor
  · intro eq
    obtain ⟨y,h⟩ := a.left eq (near u) (near_extreme u)
    have e := abs_slope a h
    rw [eq, (edges hu 0).2.2] at e
    have bound : ((p i).natAbs:ℝ) ≤ 2 := by exact_mod_cast (basic i).2.2.1 eq
    have upper := mul_le_mul_of_nonneg_right bound (edges hu 0).1.le
    rw [show ((3:ℤ):ℝ) = 3 by norm_num] at e
    linarith only [upper,e,(edges hv y).2.1,(edges hu 0).1]
  intro eq
  obtain ⟨x,h⟩ := a.right eq (near v) (near_extreme v)
  have e := abs_slope a h
  rw [eq, (edges hv 0).2.2] at e
  have bound : (q i:ℝ) ≤ 2 := by exact_mod_cast (basic i).2.2.2 eq
  have upper := mul_le_mul_of_nonneg_right bound (edges hv 0).1.le
  norm_num at e
  linarith only [upper,e,(edges hu x).2.1,(edges hv 0).1]

def opposite (x y : ℝ) : Bool := decide ((x < 0 ∧ 6 < y) ∨ (6 < x ∧ y < 0))

set_option maxHeartbeats 2000000 in
theorem common_sign (a : Accepted u v d i) (hu : external u) (hv : external v) :
    decide (p i < 0) = opposite u v := by
  obtain ⟨x,y,h⟩ := a.one
  have e := scaled a h
  have oq : 0 < (q i:ℝ) := by exact_mod_cast (basic i).1
  have loX : 0 ≤ (x.val:ℝ) := Nat.cast_nonneg _
  have loY : 0 ≤ (y.val:ℝ) := Nat.cast_nonneg _
  have hiX : (x.val:ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ x.isLt
  have hiY : (y.val:ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ y.isLt
  have sign : p i < 0 ↔ (u < 0 ∧ 6 < v) ∨ (6 < u ∧ v < 0) := by
    rw [← Int.cast_lt (R := ℝ),Int.cast_zero]
    have ne : ((x.val:ℝ)-u) ≠ 0 := by rcases hu with a|a <;> linarith
    have id : (p i:ℝ) = (q i:ℝ)*((y.val:ℝ)-v)/((x.val:ℝ)-u) :=
      (eq_div_iff ne).mpr e.symm
    have lt : (q i:ℝ)*((y.val:ℝ)-v) < 0 ↔ (y.val:ℝ)-v < 0 := by
      simpa only [mul_zero] using mul_lt_mul_iff_right₀ (b := (y.val:ℝ)-v) (c := 0) oq
    rw [id,div_neg_iff,mul_pos_iff_of_pos_left oq,lt]
    rcases hu with hu|hu <;> rcases hv with hv|hv <;> constructor <;>
      rintro (⟨l,r⟩|⟨l,r⟩) <;>
        first | exfalso; linarith | left; constructor <;> linarith | right; constructor <;> linarith
  unfold opposite
  exact decide_eq_decide.mpr sign

theorem no_six (S : Finset Dir) (size : 6 ≤ S.card)
    (hx : ∀ x : Index, (x.val:ℝ) ≠ u) (hy : ∀ y : Index, (y.val:ℝ) ≠ v)
    (available : ∀ i ∈ S, ∃ d, Accepted u v d i) : False := by
  have data (i : Dir) (hi : i ∈ S) : integral (q i*v-p i*u) := by
    obtain ⟨_,a⟩ := available i hi
    exact phase a
  have hu := ext_of_int (period size (fun i hi j hj => (pair_integral (data i hi) (data j hj)).1)) hx
  have hv := ext_of_int (period size (fun i hi j hj => (pair_integral (data i hi) (data j hj)).2)) hy
  let C := cone (opposite u v) (decide (margin u ≤ margin v))
  have sub : S ⊆ C.toFinset := by
    intro i hi
    obtain ⟨_,a⟩ := available i hi
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange i,?_⟩
    rw [Bool.and_eq_true]
    refine ⟨beq_iff_eq.mpr (common_sign a hu hv),?_⟩
    obtain ⟨left,right⟩ := boundary a hu hv
    by_cases h : margin u ≤ margin v
    · have ne : q i ≠ 3 := fun eq => not_lt.mpr h (left eq)
      simp [h,ne]
    have ne : (p i).natAbs ≠ 3 := fun eq => h (right eq).le
    simp [h,ne]
  have small : C.length ≤ 5 := sectors _ _
  have w := (card_le_card sub).trans ((List.toFinset_card_le _).trans small)
  omega

theorem grid (D : Finset ℝ) (size : D.card = 6) (nz : 0 ∉ D) (nu : 1 ∉ D)
    (hx : ∀ x : Index, (x.val:ℝ) ≠ u) (hy : ∀ y : Index, (y.val:ℝ) ≠ v)
    (many : ∀ d ∈ D, 3 ≤ (shadow u v d).card) : False := by
  have chooseDir (z) (hz : z ∈ D) : ∃ i, Accepted u v z i :=
    rich (fun h => nz (h ▸ hz)) (fun h => nu (h ▸ hz)) (many z hz)
  choose! pick ok using chooseDir
  have inj : Set.InjOn pick ↑D := by
    intro x xa y ya eq
    have a := (ok x xa).slope
    have b := (ok y ya).slope
    rw [eq] at a
    apply mul_left_cancel₀ (show (q (pick y):ℝ) ≠ 0 by exact_mod_cast (basic (pick y)).1.ne')
    exact a.trans b.symm
  apply no_six (D.image pick) (by rw [card_image_iff.mpr inj,size]) hx hy
  intro i hi
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
  exact ⟨d,ok d hd⟩

end
end AwayPitch

namespace AwayFour
open Finset Function
open scoped Classical
noncomputable section
theorem arithmetic_impossible {A B D : Finset ℝ} {u v r : ℝ}
    (nz : r ≠ 0) (xx : stripe A r u) (yy : stripe B r v)
    (za : 0 ∉ A) (zb : 0 ∉ B) (zd : 0 ∉ D) (ud : 1 ∉ D) (nd : D.card = 6)
    (rich : ∀ d ∈ D, 3 ≤ (A.filter fun x => d*x ∈ B).card) : False := by
  have miss (S : Finset ℝ) (o : ℝ) (rep : stripe S r o) (zero : 0 ∉ S)
      (i : I) : (i.val:ℝ) ≠ o := by
    intro e
    exact zero ((rep _).mpr ⟨i,by rw [e,sub_self,mul_zero]⟩)
  apply AwayPitch.grid D nd zd ud (miss A u xx za) (miss B v yy zb)
  intro d hd
  let real := fun i : I => r*((i.val:ℝ)-u)
  have sub : (A.filter fun x => d*x ∈ B) ⊆ (AwayPitch.shadow u v d).image real := by
    intro x hx
    obtain ⟨xa,b⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (xx _).mp xa
    obtain ⟨j,e⟩ := (yy _).mp b
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,j,?_⟩,rfl⟩
    unfold AwayPitch.hits
    apply mul_left_cancel₀ nz
    rw [← e]
    ring
  exact (rich d hd).trans ((card_le_card sub).trans card_image_le)


end
end AwayFour

namespace AwayIndependent.Grid
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {g : Grid α} {f : ℝ → α → ℝ} {base y : ℝ}
abbrev Slot := Fin 7
def common (g : Grid α) (f : ℝ → α → ℝ) (z w : ℝ) :=
  (g.A.filter fun i => f z i = f w i).card

namespace Labelling
variable (T : Labelling g f base)

def overlap (z w : ℝ) := univ.filter fun i => T.P z i = T.P w i
def X (i : Fin 7) := g.s (T.row i)
def Y (i : Fin 7) := f base (T.row i)
def C (i : Fin 7) := T.Y i - T.X i

theorem xi : Function.Injective T.X :=
  fun i j h => T.row.injective (Subtype.ext (g.si (T.row i).property (T.row j).property h))

theorem yi : Function.Injective T.Y :=
  fun i j h => T.row.injective (Subtype.ext (T.inj (T.row i).property (T.row j).property h))

theorem cell (hy : y ∈ g.D) (i : Fin 7) :
    T.X i + T.C (T.S y i) = T.Y (T.P y i) := by
  have h : T.C (T.S y i) = f y (T.row i) - T.X i := T.sym y hy i
  have w : T.Y (T.P y i) = f y (T.row i) := T.col y hy i
  rw [h,w]
  ring

theorem common_eq {z w : ℝ} (hz : z ∈ g.D) (hw : w ∈ g.D) :
    (T.overlap z w).card = common g f z w := by
  refine card_bij (fun i _ => (T.row i).val) ?_ ?_ ?_
  · intro i hi
    apply mem_filter.mpr
    exact ⟨(T.row i).property,by rw [← T.col z hz,← T.col w hw,(mem_filter.mp hi).2]⟩
  · intro i _ j _ h
    exact T.row.injective (Subtype.ext h)
  intro u hu
  obtain ⟨ua,e⟩ := mem_filter.mp hu
  obtain ⟨i,eq⟩ := T.row.surjective ⟨u,ua⟩
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [eq]⟩
  apply T.row.injective
  apply Subtype.ext
  apply T.inj (T.row _).property (T.row _).property
  rw [T.col z hz,T.col w hw,eq]
  exact e

end Labelling
end
end AwayIndependent.Grid
namespace AwayIndependent.Grid
open Finset
open scoped Classical
noncomputable section

variable {g : Grid ℝ} {f : ℝ → ℝ → ℝ}

/-- No four assignments have disjoint cell sets. The small spare-tie
    case uses the diameter inequality before ordering the three axes. -/
theorem four_meet {b : ℝ} (hb : b ∈ g.D) (T : Labelling g f b) (data : g.ready f) (idrow : g.s = id)
    (rich : ∀ d ∈ g.D, 3 ≤ (g.A.filter fun x => d*x ∈ g.B).card)
    (F : Finset ℝ) (sub : F ⊆ g.D) (size : F.card = 4) :
    ∃ z ∈ F, ∃ w ∈ F, z ≠ w ∧ 0 < common g f z w := by
  by_contra bad
  have skip (i : Slot) : Function.Injective fun z : ↥F => T.P z i := by
    intro z w e
    by_contra ne
    apply bad
    refine ⟨z,z.property,w,w.property,fun eq => ne (Subtype.ext eq),?_⟩
    rw [← T.common_eq (sub z.property) (sub w.property)]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have ci : Function.Injective T.C := by
    have same : (univ.image T.C).card = (univ : Finset Slot).card := by
      apply le_antisymm card_image_le
      by_contra h
      have many : (univ.image T.C).card + 1 < 2 * F.card := by
        rw [card_univ,Fintype.card_fin] at h
        omega
      have labels (z : ℝ) (hz : z ∈ F) (i : Slot) : T.Y (T.P z i) - T.X i ∈ univ.image T.C :=
        mem_image.mpr ⟨T.S z i,mem_univ _,by rw [← T.cell (sub hz),add_sub_cancel_left]⟩
      obtain ⟨z,hz,w,hw,ne,i,e⟩ :=
        AwayDiameter.meeting T.X T.Y T.xi T.yi T.P F (univ.image T.C) many labels
      have h : (⟨z,hz⟩ : ↥F) = ⟨w,hw⟩ := skip i e
      exact ne (congrArg Subtype.val h)
    exact fun _ _ eq => card_image_iff.mp same (mem_univ _) (mem_univ _) eq
  let W : AwayFour.Weave ↥F 0 := {
    size := by rw [Fintype.card_coe,size]
    X := T.X
    Y := fun i => -T.Y i
    Z := T.C
    P := fun z => T.P z
    Q := fun z => T.S z
    xi := T.xi
    yi := fun _ _ e => T.yi (neg_injective e)
    zi := ci
    add := by
      intro h i
      linarith [T.cell (sub h.property) i]
    apart := skip }
  obtain ⟨a,c,_,r,hr,x,y,_⟩ := W.affine_slots
  have left := AwayFour.stripe_left T.X hr.ne' x
  have right := AwayFour.stripe_right T.Y hr.ne' y
  have xa : univ.image T.X = g.A := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      simpa only [Labelling.X,idrow,id_eq] using (T.row i).property
    intro ha
    obtain ⟨i,hi⟩ := T.row.surjective ⟨a,ha⟩
    exact mem_image.mpr ⟨i,mem_univ _,by rw [Labelling.X,idrow,hi,id_eq]⟩
  have yb : univ.image T.Y = g.B := by
    rw [← show g.A.image (f b) = g.B from (data b hb).1.1]
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (T.row i).property
    intro hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi⟩ := T.row.surjective ⟨a,ha⟩
    exact mem_image.mpr ⟨i,mem_univ _,by rw [Labelling.Y,hi]⟩
  rw [xa] at left
  rw [yb] at right
  have na : 0 ∉ g.A := by simpa only [idrow,image_id] using g.ns
  exact AwayFour.arithmetic_impossible hr.ne' left right na g.nt g.nu g.ou g.nd rich

end
end AwayIndependent.Grid
end
-- === END W30AwayFourGrid.lean ===

-- === BEGIN W30AwayLightOrbitFinal.lean ===
section
namespace AwayOrbit
open AwayRoute AwayCycle
open AwayHex (Tail sndM one)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def pivots : List Nat :=
  [Section0.pivot,Section1.pivot,Section2.pivot,Section3.pivot,Section4.pivot,Section5.pivot]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem complete {m : Nat} (h : m ∈ pivots) : Classified m := by
  simp only [pivots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Section0.verified
  · exact Section1.verified
  · exact Section2.verified
  · exact Section3.verified
  · exact Section4.verified
  exact Section5.verified

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem tally : (pivots.map (fun m => (allTails m).length)) = [76,64,76,60,64,60] := by
  have mid : allTails Section1.pivot = AwayHex.tails := AwayHex.sum_ok
  simp only [pivots,List.map_cons,List.map_nil,Section0.sum_ok,mid,Section2.sum_ok,
    Section3.sum_ok,Section4.sum_ok,Section5.sum_ok]
  rfl
end AwayOrbit
end
-- === END W30AwayLightOrbitFinal.lean ===

-- === BEGIN W30AwayLightPrefix.lean ===
section
namespace AwayOrbit
open AwayRoute AwayCycle
open AwayHex (Tail sndM one)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def ren (p : Nat) (i : Nat) := (p >>> (3*i)) &&& 7
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def used (p : Nat) := (List.range 7).map (ren p)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def perm7 (p : Nat) := AwayRoute.perm (used p) (List.range 7)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def relates (p x y : Nat) := (List.range 7).all fun i =>
  cy x (ren p i) == ren p (cy y i) && cz x (ren p i) == ren p (cz y i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def proper (x : Nat) := (List.range 7).all fun i =>
  cy x i == i || cz x i != cy x i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def seconds := (around sndM).filter (fun m => one m initial && proper m)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def certifyLeft : List Nat → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | a::xs,p::ps => (perm7 p && relates p a sndM) && certifyLeft xs ps

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def certifyRight : List Nat → List (Nat × Nat) → Bool
  | [],_ => true
  | _::_,[] => false
  | b::xs,(m,p)::ps =>
    (pivots.contains m && perm7 p && relates p sndM sndM && relates p b m) && certifyRight xs ps

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def P : List Nat := [1754760,1751176,1718920,1457288,1754312,1747144,1714888,1453256,1750280,1746696,1682184,1420552,1717576,1713992,1681736,1158472,1455496,1451912,1419656,1158024,1754704,1751120,1718864,1457232,1753808,1743056,1710800,1449168,1749776,1742608,1678096,1416464,1717072,1709904,1677648,1154384,1454992,1447824,1415568,1153936,1754200,1747032,1714776,1453144,1753752,1743000,1710744,1449112,1745688,1742104,1645336,1383704,1712984,1709400,1644888,1121624,1450904,1447320,1382808,1121176,1750112,1746528,1682016,1420384,1749664,1742496,1677984,1416352,1745632,1742048,1645280,1383648,1680224,1676640,1644384,859488,1418144,1414560,1382304,859040,1717352,1713768,1681512,1158248,1716904,1709736,1677480,1154216,1712872,1709288,1644776,1121512,1680168,1676584,1644328,859432,1156008,1152424,1120168,858536,1455216,1451632,1419376,1157744,1454768,1447600,1415344,1153712,1450736,1447152,1382640,1121008,1418032,1414448,1382192,858928,1155952,1152368,1120112,858480,1738961,1706705,1445073,1738513,1674001,1412369,1705809,1673553,1150289,1443729,1411473,1149841,1738905,1706649,1445017,1738009,1641241,1379609,1705305,1640793,1117529,1443225,1378713,1117081,1738401,1673889,1412257,1737953,1641185,1379553,1672545,1640289,855393,1410465,1378209,854945,1705641,1673385,1150121,1705193,1640681,1117417,1672489,1640233,855337,1148329,1116073,854441,1443505,1411249,1149617,1443057,1378545,1116913,1410353,1378097,854833,1148273,1116017,854385,1608474,1346842,1608026,1084762,1345946,1084314,1608418,1346786,1607522,822626,1345442,822178,1607914,1084650,1607466,822570,1083306,821674,1345778,1084146,1345330,822066,1083250,821618,560483,560035,560427,559531,559923,559475]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
def Q : List (Nat × Nat) := [(926182029969, 1467585),(926182029969, 1725633),(926182029969, 1238209),(926182029969, 1754305),(926182029969, 1266881),(926182029969, 1524929),(376416438993, 1467585),(376416438993, 1725633),(376416438993, 1238209),(376416438993, 1754305),(376416438993, 1266881),(376416438993, 1524929),(3748081747473, 1753626),(3748081747473, 1524250),(3749106536721, 1754305),(3749106536721, 1524929),(3713193657873, 1753626),(3738912963345, 1754305),(3713193657873, 1524250),(3738912963345, 1524929),(3748081747473, 1724954),(3748081747473, 1266202),(3749106536721, 1725633),(3749106536721, 1266881),(3713193657873, 1724954),(3738912963345, 1725633),(3713193657873, 1266202),(3738912963345, 1266881),(3748081747473, 1466906),(3748081747473, 1237530),(3749106536721, 1467585),(3749106536721, 1238209),(3713193657873, 1466906),(3738912963345, 1467585),(3713193657873, 1237530),(3738912963345, 1238209),(376416438993, 1468040),(376416438993, 1726088),(376416438993, 1238664),(376416438993, 1754760),(376416438993, 1267336),(376416438993, 1525384),(926182029969, 1468040),(926182029969, 1726088),(926182029969, 1238664),(926182029969, 1754760),(926182029969, 1267336),(926182029969, 1525384),(3749106536721, 1754760),(3749106536721, 1525384),(3738912963345, 1754760),(3738912963345, 1525384),(3749106536721, 1726088),(3749106536721, 1267336),(3738912963345, 1726088),(3738912963345, 1267336),(3749106536721, 1468040),(3749106536721, 1238664),(3738912963345, 1468040),(3738912963345, 1238664),(3748081747473, 1754760),(3748081747473, 1525384),(3713193657873, 1754760),(3713193657873, 1525384),(3748081747473, 1726088),(3748081747473, 1267336),(3713193657873, 1726088),(3713193657873, 1267336),(3748081747473, 1468040),(3748081747473, 1238664),(3713193657873, 1468040),(3713193657873, 1238664)]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem leftOK : certifyLeft (around initial) P = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem rightOK : certifyRight seconds Q = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem number : seconds.length = 72 := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem anchor {a : Nat} (h : a ∈ around initial) :
    ∃ p, (used p).Perm (List.range 7) ∧ relates p a sndM = true := by
  have good := leftOK
  generalize P = ps at good
  generalize around initial = xs at h good
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp [certifyLeft] at good
    | cons p ps =>
      rw [certifyLeft,Bool.and_eq_true,Bool.and_eq_true] at good
      rcases List.mem_cons.mp h with e | r
      · subst x
        exact ⟨p,AwayRoute.perm_ok good.1.1,good.1.2⟩
      have u := good.2
      apply ih ps <;> assumption

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem pivot {b : Nat} (h : b ∈ seconds) :
    ∃ m ∈ pivots, ∃ p, (used p).Perm (List.range 7) ∧
      relates p sndM sndM = true ∧ relates p b m = true := by
  have good := rightOK
  generalize Q = ps at good
  generalize seconds = xs at h good
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp [certifyRight] at good
    | cons p ps =>
      obtain ⟨m,p⟩ := p
      simp only [certifyRight,Bool.and_eq_true] at good
      rcases List.mem_cons.mp h with e | r
      · subst x
        exact ⟨m,List.contains_iff_mem.mp good.1.1.1.1,p,AwayRoute.perm_ok good.1.1.1.2,
          good.1.1.2,good.1.2⟩
      have u := good.2
      apply ih ps <;> assumption

end AwayOrbit
end
-- === END W30AwayLightPrefix.lean ===

-- === BEGIN W30AwayLightSemantic.lean ===
section
namespace AwaySemantic
open AwayRoute AwayCycle AwayHex

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def slot (i : Nat) := (2:Nat)^(6*i)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def mask := 69810262081

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem at_slot (i : Index) : mask.testBit (6*i.val) = true := by
  have h : ∀ j : Index, mask.testBit (6*j.val) = true := by decide +kernel
  exact h i

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem in_slot {k : Nat} (m : mask.testBit k = true) : ∃ i : Index, 6*i.val = k := by
  have h : k < 42 := by
    apply Nat.lt_of_not_ge
    intro n
    have t : mask < 2 ^ k := Nat.lt_of_lt_of_le (show mask < 2 ^ 42 by decide)
      (Nat.pow_le_pow_right (by decide) n)
    rw [Nat.testBit_lt_two_pow t] at m
    contradiction
  have r : ∀ j : Fin 42, mask.testBit j.val = true → ∃ i : Index, 6*i.val = j.val := by decide +kernel
  exact r ⟨k,h⟩ m

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem low (x i j : Nat) : ((x >>> i) &&& 7).testBit j = (x.testBit (i+j) && decide (j<3)) := by
  rw [Nat.testBit_and,Nat.testBit_shiftRight,show 7 = (2:Nat)^3 - 1 from rfl,Nat.testBit_two_pow_sub_one]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem lane (x y i : Nat) : (x >>> i) &&& 7 = (y >>> i) &&& 7 ↔
    (x ^^^ y).testBit i = false ∧ (x ^^^ y).testBit (i+1) = false ∧ (x ^^^ y).testBit (i+2) = false := by
  have b : ∀ u v : Bool, (u ^^ v) = false ↔ u = v := by decide
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,b,b,b]
  constructor
  · intro e
    have a := congrArg (fun z : Nat => z.testBit 0) e
    have c := congrArg (fun z : Nat => z.testBit 1) e
    have d := congrArg (fun z : Nat => z.testBit 2) e
    simp only [low] at a c d
    simp at a c d
    exact ⟨a,c,d⟩
  rintro ⟨a,c,d⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [low,low]
  by_cases h : j < 3
  · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [a,c,d]
  simp [h]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem first_three (z : Nat) (i : Index) :
    (sameSlots z).testBit (6*i.val) = true ↔ z.testBit (6*i.val) = false ∧
      z.testBit (6*i.val+1) = false ∧ z.testBit (6*i.val+2) = false := by
  have b : ∀ a c d : Bool, ((((a || c || d) && true) ^^ true) = true ↔
      a = false ∧ c = false ∧ d = false) := by decide
  unfold sameSlots
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    show (69810262081:Nat).testBit (6*i.val) = true from at_slot i,
    Nat.add_comm 1 (6*i.val),Nat.add_comm 2 (6*i.val)]
  exact b _ _ _

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem cy_at (x y : Nat) (i : Index) :
    (sameSlots (x ^^^ y)).testBit (6*i.val) = true ↔ cy x i.val = cy y i.val :=
  (first_three _ i).trans (lane x y _).symm

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem cz_at (x y : Nat) (i : Index) :
    (sameSlots ((x ^^^ y) >>> 3)).testBit (6*i.val) = true ↔ cz x i.val = cz y i.val := by
  rw [first_three,cz,cz,lane]
  simp only [Nat.testBit_shiftRight,Nat.add_comm 3 (6*i.val),← Nat.add_assoc]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem off {k : Nat} (h : mask.testBit k = false) (z : Nat) : (sameSlots z).testBit k = false := by
  unfold sameSlots
  change (69810262081:Nat).testBit k = false at h
  simp only [Nat.testBit_xor,Nat.testBit_and,h,Bool.and_false]
  rfl

end AwaySemantic
end
-- === END W30AwayLightSemantic.lean ===

-- === BEGIN W30AwayShapes.lean ===
section
namespace AwayIndependent
open Finset AwayRoute
open scoped Classical
noncomputable section
variable {g : Grid ℝ} {f : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def Shaped (g : Grid ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (p : ℝ) (_ : p ∈ g.D) (T : Grid.Labelling g f p) (D : U ≃ ↥g.D),
    (∃ m ∈ AwayOrbit.pivots, ∃ t, AwayOrbit.test m t ∧ Matches T D (AwayOrbit.step m t)) ∨
    (∃ s c, AwayCycle.Simple s c ∧ Matches T D (AwayCycle.word s c))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def Conclusion (g : Grid ℝ) (f : ℝ → ℝ → ℝ) (r : g.s = id) : Prop :=
  ∃ b, Nonempty (Layout b g f) ∨ Nonempty (Layout b (reflected g r) (back g f))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem shaped (data : g.ready f) (r : g.s = id) (h : Shaped g f) : Conclusion g f r := by
  obtain ⟨p,hp,T,D,goal⟩ := h
  rcases goal with ⟨m,hm,t,ht,q⟩|⟨s,c,sc,q⟩
  · let M := assigned T D q data hp r
    obtain ⟨good,iso⟩ := AwayOrbit.complete hm t ht
    obtain ⟨b,w,u⟩ := iso _ (M.frame good)
    rcases u with u|u
    · exact ⟨b,Or.inl ⟨canonical M w u⟩⟩
    exact ⟨b,Or.inr ⟨flippedLayout M data w u⟩⟩
  obtain ⟨b,hb⟩ := two_paths (assigned T D q data hp r) data sc
  exact ⟨b,Or.inl hb⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def Four (g : Grid ℝ) (f : ℝ → ℝ → ℝ) :=
  ∀ F : Finset ℝ, F ⊆ g.D → F.card = 4 →
    ∃ z ∈ F, ∃ w ∈ F, z ≠ w ∧ 0 < Grid.common g f z w

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem enough (data : g.ready f) (r : g.s = id)
    (rich : ∀ d ∈ g.D, 3 ≤ (g.A.filter fun x => d*x ∈ g.B).card)
    {p : ℝ} (hp : p ∈ g.D) (T : Grid.Labelling g f p)
    (remaining : Four g f → Shaped g f) : Conclusion g f r :=
  shaped data r (remaining (Grid.four_meet hp T data r rich))

end
end AwayIndependent
end
-- === END W30AwayShapes.lean ===

-- === BEGIN W30AwayLightBitTests.lean ===
section
namespace AwaySemantic
open AwayRoute AwayCycle AwayHex

set_option maxHeartbeats 2000000 in
theorem bits {u v : Nat} (h : ∀ i : Index,
    u.testBit (6*i.val) = true ↔ v.testBit (6*i.val) = true)
    (a : ∀ k, mask.testBit k = false → u.testBit k = false)
    (b : ∀ k, mask.testBit k = false → v.testBit k = false) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases w : mask.testBit k with
  | false => rw [a k w,b k w]
  | true =>
    obtain ⟨i,rfl⟩ := in_slot w
    exact Bool.eq_iff_iff.mpr (h i)

set_option maxHeartbeats 2000000 in
theorem offslot (i : Index) (k : Nat) (h : mask.testBit k = false) :
    (slot i.val).testBit k = false := by
  rw [slot,Nat.testBit_two_pow]
  have ne : 6*i.val ≠ k := by
    intro e
    rw [← e,at_slot] at h
    contradiction
  simp [ne]

set_option maxHeartbeats 2000000 in
theorem bitval (r i : Index) : (slot r.val).testBit (6*i.val) = true ↔ i = r := by
  rw [slot,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · intro t
    apply Fin.ext
    omega
  rintro rfl
  rfl

set_option maxHeartbeats 2000000 in
theorem singleton {x y : Nat} (r : Index)
    (c : ∀ i : Index, cy x i.val = cy y i.val ↔ i = r)
    (d : ∀ i : Index, cz x i.val = cz y i.val ↔ i = r) : one x y = true := by
  have a : sameSlots (x ^^^ y) = slot r.val := bits
    (fun i => (cy_at _ _ i).trans ((c i).trans (bitval r i).symm)) (fun _ h => off h _) (offslot r)
  have b : sameSlots ((x ^^^ y) >>> 3) = slot r.val := bits
    (fun i => (cz_at _ _ i).trans ((d i).trans (bitval r i).symm)) (fun _ h => off h _) (offslot r)
  have ok : ∀ i : Index, (slot i.val != 0 && (slot i.val &&& (slot i.val-1)) == 0 &&
    slot i.val == slot i.val) = true := by decide +kernel
  unfold one
  simp only [a,b]
  exact ok r

set_option maxHeartbeats 2000000 in
theorem disjoint {x y : Nat} (c : ∀ i : Index, cy x i.val ≠ cy y i.val)
    (d : ∀ i : Index, cz x i.val ≠ cz y i.val) : noneAt x y = true := by
  have a : sameSlots (x ^^^ y) = 0 := bits
    (by intro i; rw [cy_at]; simp [c i]) (fun _ h => off h _) (fun k _ => Nat.zero_testBit k)
  have b : sameSlots ((x ^^^ y) >>> 3) = 0 := bits
    (by intro i; rw [cz_at]; simp [d i]) (fun _ h => off h _) (fun k _ => Nat.zero_testBit k)
  simp [noneAt,a,b]

set_option maxHeartbeats 2000000 in
def both (z : Nat) :=
  let a := z ||| z >>> 1
  let b := a ||| a >>> 2 ||| a >>> 4
  (b &&& mask) ^^^ mask

set_option maxHeartbeats 2000000 in
theorem both_eq (z : Nat) : both z = sameSlots z &&& sameSlots (z >>> 3) := by
  have eq : ∀ a b c d e f m : Bool,
    (((a || b || (c || d) || (e || f)) && m) ^^ m) =
      ((((a || b || c) && m) ^^ m) && (((d || e || f) && m) ^^ m)) := by decide
  apply Nat.eq_of_testBit_eq
  intro k
  unfold both sameSlots
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,← Nat.add_assoc]
  exact eq _ _ _ _ _ _ _

set_option maxHeartbeats 2000000 in
def three (a b c : Index) := slot a.val ||| slot b.val ||| slot c.val

set_option maxHeartbeats 2000000 in
theorem triple {x y : Nat} (a b c : Index) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ i : Index, (cy x i.val = cy y i.val ∧ cz x i.val = cz y i.val) ↔
      i = a ∨ i = b ∨ i = c) : close x y = true := by
  have same : both (x ^^^ y) = three a b c := by
    rw [both_eq]
    apply bits
    · intro i
      simp only [Nat.testBit_and,Bool.and_eq_true,cy_at,cz_at,h,three,Nat.testBit_or,
        Bool.or_eq_true,bitval,or_assoc]
    · intro k t
      rw [Nat.testBit_and,off t,Bool.false_and]
    intro k t
    simp [three,offslot a k t,offslot b k t,offslot c k t]
  let p := fun q : Nat => (q &&& (q-1)) &&& ((q &&& (q-1))-1) != 0
  have enough : ∀ i j k : Index, i ≠ j → i ≠ k → j ≠ k → p (three i j k) = true := by
    unfold p
    decide +kernel
  change p (both (x ^^^ y)) = true
  rw [same]
  exact enough a b c ab ac bc

end AwaySemantic
end
-- === END W30AwayLightBitTests.lean ===

-- === BEGIN W30AwayStrong.lean ===
section
namespace AwayIndependent
open Finset AwayRoute
open scoped Classical
noncomputable section
namespace Grid
variable {α : Type} (g : Grid α)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem spare {α : Type} [DecidableEq α] {A : Finset α} {E : Finset ℝ}
    (size : A.card = E.card + 1) {f : α → ℝ} (hit : E ⊆ A.image f) :
    ∃ e ∈ A, ∀ H : ℝ → ℝ,
      (∑ i ∈ A, H (f i)) = H (f e) + ∑ y ∈ E, H y ∧
      (∏ i ∈ A, H (f i)) = H (f e) * ∏ y ∈ E, H y := by
  have pick : ∀ y ∈ E, ∃ i ∈ A, f i = y := fun _ hy => mem_image.mp (hit hy)
  by_cases h : Nonempty α
  · let _ := h
    choose! i hi using pick
    have ii : Set.InjOn i ↑E := by
      intro x hx y hy eq
      rw [← (hi x hx).2, ← (hi y hy).2, eq]
    have sub : E.image i ⊆ A := image_subset_iff.mpr fun y hy => (hi y hy).1
    have one : (A \ E.image i).card = 1 := by
      rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,size]
      omega
    obtain ⟨e,he⟩ := card_eq_one.mp one
    obtain ⟨ea,ne⟩ := mem_sdiff.mp (show e ∈ A \ E.image i by rw [he]; simp)
    have rest : A.erase e = E.image i := by
      ext p
      simp only [mem_erase]
      constructor
      · rintro ⟨pe,pa⟩
        by_contra bad
        exact pe (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨pa,bad⟩))
      · intro hp
        exact ⟨fun h => ne (h ▸ hp),sub hp⟩
    refine ⟨e,ea,fun H => ⟨?_,?_⟩⟩
    · rw [← add_sum_erase A (fun p => H (f p)) ea,rest,sum_image ii]
      exact congrArg (_ + ·) (sum_congr rfl (fun y hy => congrArg H (hi y hy).2))
    · rw [← mul_prod_erase A (fun p => H (f p)) ea,rest,prod_image ii]
      exact congrArg (_ * ·) (prod_congr rfl (fun y hy => congrArg H (hi y hy).2))
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < A.card by omega)
  exact (h ⟨i⟩).elim

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem force_pair {x y a b : ℝ} (ne : x ≠ y)
    (s : a + y = b + x) (p : a * y = b * x) : a = x := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x - y)*(a - x) = 0 by
    linear_combination x*s - p)).resolve_left (sub_ne_zero.mpr ne)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def L := g.B.sum id - g.A.sum g.s - g.C.sum id
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def M := (g.B.prod id) / ((g.A.prod g.s) * g.D.prod id)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def K := (g.A.prod g.s) * (g.D.prod fun y => y-1) / g.C.prod id

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem row {i : α} (hi : i ∈ g.A) : g.s i ≠ 0 :=
  fun e => g.ns (e ▸ mem_image_of_mem g.s hi)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem col {f : α → ℝ} (h : g.valid f) {i : α} (hi : i ∈ g.A) : f i ≠ 0 :=
  fun e => g.nt (h ▸ e ▸ mem_image_of_mem f hi)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem link (f : α → ℝ) {i : α} (hi : i ∈ g.A) :
    g.P f i = g.s i * (g.Q f i - 1) := by
  unfold P Q
  field_simp [g.row hi]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem atCentre {f : α → ℝ} {i : α} (hi : i ∈ g.A) :
    g.Q f i = 1 ↔ g.P f i = 0 := by
  rw [g.link f hi,mul_eq_zero,or_iff_right (g.row hi),sub_eq_zero]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem s0 : g.A.prod g.s ≠ 0 := prod_ne_zero_iff.mpr fun _ hi => g.row hi
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem c0 : g.C.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => g.nz ((show x = 0 from e) ▸ hx)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem d0 : g.D.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => g.nu ((show x = 0 from e) ▸ hx)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem h0 : (g.D.prod fun y => y-1) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hx e => g.ou ((sub_eq_zero.mp e) ▸ hx)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem m0 : g.M ≠ 0 := div_ne_zero
  (prod_ne_zero_iff.mpr fun x hx e => g.nt ((show x = 0 from e) ▸ hx)) (mul_ne_zero g.s0 g.d0)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem k0 : g.K ≠ 0 := div_ne_zero (mul_ne_zero g.s0 g.h0) g.c0
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem link_prod (f : α → ℝ) :
    g.A.prod (g.P f) = g.A.prod g.s * g.A.prod (fun p => g.Q f p - 1) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ hi => g.link f hi
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem totalP {f : α → ℝ} (h : g.valid f) :
    g.A.sum (g.P f) = g.L + g.C.sum id := by
  have ii : Set.InjOn f ↑g.A := card_image_iff.mp (by rw [show g.A.image f = _ from h,g.na,g.nb])
  unfold L P
  rw [sum_sub_distrib,← show (g.A.image f).sum id = g.A.sum f from sum_image ii,
    show g.A.image f = _ from h]
  ring
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem totalQ {f : α → ℝ} (h : g.valid f) :
    g.A.prod (g.Q f) = g.M * g.D.prod id := by
  have ii : Set.InjOn f ↑g.A := card_image_iff.mp (by rw [show g.A.image f = _ from h,g.na,g.nb])
  unfold M Q
  rw [prod_div_distrib,← show (g.A.image f).prod id = g.A.prod f from prod_image ii,
    show g.A.image f = _ from h]
  have nz := g.d0
  field_simp [g.s0,nz]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem fullP {f : α → ℝ} (h : g.valid f) (hc : g.C ⊆ g.A.image (g.P f)) :
    g.L ∈ g.A.image (g.P f) ∧
    ∀ H : ℝ → ℝ, (∏ i ∈ g.A, H (g.P f i)) = H g.L * g.C.prod H := by
  obtain ⟨i,hi,p⟩ := spare (show g.A.card = g.C.card + 1 by rw [g.na,g.nc]) hc
  have eq : g.P f i = g.L := add_right_cancel (((p id).1.symm).trans (g.totalP h))
  exact ⟨mem_image.mpr ⟨i,hi,eq⟩,fun H => by rw [(p H).2,eq]⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem two_spare {A : Finset α} {C : Finset ℝ} {x : ℝ}
    (n : A.card = 7) (m : C.card = 6) (hx : x ∈ C) {f : α → ℝ}
    (part : C.erase x ⊆ A.image f) :
    ∃ p ∈ A.image f, ∃ q ∈ A.image f,
      ∀ H : ℝ → ℝ,
        (∑ i ∈ A, H (f i)) + H x = H p + H q + C.sum H ∧
        (∏ i ∈ A, H (f i)) * H x = H p * H q * C.prod H := by
  let T := C.erase x
  have nt : T.card = 5 := by unfold T; rw [card_erase_of_mem hx,m]
  have pick : ∀ y ∈ T, ∃ p ∈ A, f p = y := fun _ hy => mem_image.mp (part hy)
  obtain ⟨w,_⟩ := card_pos.mp (show 0 < A.card by omega)
  let _ : Nonempty α := ⟨w⟩
  choose! i hi using pick
  have ii : Set.InjOn i ↑T := by
    intro p hp q hq eq
    rw [← (hi p hp).2,← (hi q hq).2,eq]
  have sub : T.image i ⊆ A := image_subset_iff.mpr fun y hy => (hi y hy).1
  have two : (A \ T.image i).card = 2 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,nt,n]
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp two
  have hp := mem_sdiff.mp (show p ∈ A \ T.image i by rw [eq];simp)
  have hq := mem_sdiff.mp (show q ∈ A \ T.image i by rw [eq];simp)
  refine ⟨f p,mem_image_of_mem _ hp.1,f q,mem_image_of_mem _ hq.1,fun H => ?_⟩
  have sumt : (∑ a ∈ T.image i, H (f a)) = T.sum H :=
    (sum_image ii).trans (sum_congr rfl (fun y hy => congrArg H (hi y hy).2))
  have prodt : (∏ a ∈ T.image i, H (f a)) = T.prod H :=
    (prod_image ii).trans (prod_congr rfl (fun y hy => congrArg H (hi y hy).2))
  constructor
  · rw [← sum_sdiff sub,eq,sum_pair ne,sumt,← add_sum_erase _ H hx]
    unfold T
    ring
  rw [← prod_sdiff sub,eq,prod_pair ne,prodt,← mul_prod_erase _ H hx]
  unfold T
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def extra (y p : ℝ) : Prop := ∃ q : ℝ, q ≠ y ∧ p * q = g.M * y ∧ g.K * (p-1) * (q-1) = g.L * (y-1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- A spare ratio belongs to one omission, even with multiplicities. -/
theorem extra_unique {y z p : ℝ} (hy : y ∈ g.D) (_hz : z ∈ g.D) (hp : p ≠ 1)
    (u : g.extra y p) (v : g.extra z p) : y = z := by
  obtain ⟨q,nq,eq,eq'⟩ := u
  obtain ⟨r,_,er,er'⟩ := v
  have p0 : p ≠ 0 := by
    intro z0
    exact mul_ne_zero g.m0 (show y ≠ 0 from fun e => g.nu (e ▸ hy)) (eq.symm.trans (by rw [z0,zero_mul]))
  have a : q * z = r * y := by
    apply mul_left_cancel₀ p0
    rw [← mul_assoc,← mul_assoc,eq,er];ring
  have b : (q-1)*(z-1) = (r-1)*(y-1) := by
    apply mul_left_cancel₀ (mul_ne_zero g.k0 (sub_ne_zero.mpr hp))
    rw [← mul_assoc,← mul_assoc,eq',er'];ring
  by_contra ne
  exact nq (force_pair ne (by linarith) a)

variable {f : ℝ → α → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem spare_sum (data : g.ready f) {y : ℝ} (hy : y ∈ g.D) :
    ∃ p q, g.extra y p ∧ g.extra y q ∧ p ≠ 1 ∧ q ≠ 1 ∧
      ∀ H : ℝ → ℝ, (∑ i ∈ g.A, H (g.Q (f y) i)) + H y = H p + H q + g.D.sum H := by
  obtain ⟨h,off⟩ := data y hy
  obtain ⟨p,hp,q,hq,r⟩ := two_spare g.na g.nd hy h.2.1
  have a : (∏ i ∈ g.A, g.P (f y) i) = g.L * g.C.prod id := (g.fullP h.1 h.2.2.2).2 id
  have b := (r id).2
  change g.A.prod (g.Q (f y)) * y = p * q * g.D.prod id at b
  rw [g.totalQ h.1] at b
  have m : p * q = g.M * y := mul_right_cancel₀ g.d0 (by rw [← b]; ring)
  have k : g.K * (p-1) * (q-1) = g.L * (y-1) := by
    rw [g.link_prod] at a
    unfold K
    have nz := g.c0
    field_simp
    linear_combination (y-1)*a - (g.A.prod g.s)*(r (fun t => t-1)).2
  have away (z : ℝ) (hz : z ∈ g.A.image (g.Q (f y))) : z ≠ 1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact fun e => off (mem_image.mpr ⟨_,hi,(g.atCentre hi).mp e⟩)
  exact ⟨p,q,⟨q,fun e => h.2.2.1 (e ▸ hq),m,k⟩,
    ⟨p,fun e => h.2.2.1 (e ▸ hp),by rw [mul_comm,m],by rw [mul_right_comm,k]⟩,
    away p hp,away q hq,fun H => (r H).1⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def count (f : ℝ → α → ℝ) (y z : ℝ) :=
  (g.A.filter fun i => g.Q (f y) i = z).card

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def owned (f : ℝ → α → ℝ) (i : α) (z : ℝ) :=
  g.D.filter fun y => g.Q (f y) i = z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- Every ratio has at most one user exceeding the obligatory multiplicity.
    A non-target ratio can occur only with that single user. -/
theorem owner (data : g.ready f) (z : ℝ) :
    ∃ t ∈ g.D, ∀ y ∈ g.D,
      g.count f y z + (if y = z then 1 else 0) ≤
        (if z ∈ g.D then 1 else 0) + (if y = t then 2 else 0) := by
  have aux : ∃ t ∈ g.D, ∀ y ∈ g.D, z ≠ 1 → g.extra y z → y = t := by
    by_cases h : ∃ y ∈ g.D, g.extra y z
    · obtain ⟨t,ht,e⟩ := h
      exact ⟨t,ht,fun y hy ne h' => g.extra_unique hy ht ne h' e⟩
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < g.D.card by rw [g.nd];decide)
    exact ⟨t,ht,fun y hy _ e => False.elim (h ⟨y,hy,e⟩)⟩
  obtain ⟨t,ht,only⟩ := aux
  refine ⟨t,ht,?_⟩
  intro y hy
  obtain ⟨p,q,hp,hq,np,nq,sum⟩ := g.spare_sum data hy
  have w := sum (fun x => if x = z then 1 else 0)
  have e : (g.count f y z : ℝ) = ∑ i ∈ g.A, if g.Q (f y) i = z then 1 else 0 := by
    simp only [count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← e,sum_ite_eq'] at w
  have n : g.count f y z + (if y = z then 1 else 0) =
      (if p = z then 1 else 0) + (if q = z then 1 else 0) +
      (if z ∈ g.D then 1 else 0) := by exact_mod_cast w
  rw [n]
  by_cases et : y = t
  · rw [if_pos et]
    split_ifs <;> omega
  have pn : p ≠ z := by
    intro h
    subst z
    exact et (only y hy np hp)
  have qn : q ≠ z := by
    intro h
    subst z
    exact et (only y hy nq hq)
  simp [pn,qn,et]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem repeated (data : g.ready f) (z) {i} (hi : i ∈ g.A)
    (rep : 2 ≤ (g.owned f i z).card) : z ∈ g.D := by
  obtain ⟨t,ht,bd⟩ := g.owner data z
  by_contra bad
  have sub : g.owned f i z ⊆ {t} := by
    intro y hy
    obtain ⟨hd,h⟩ := mem_filter.mp hy
    have pos : 0 < g.count f y z := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    apply mem_singleton.mpr
    by_contra ne
    have w := bd y hd
    rw [if_neg bad,if_neg ne] at w
    omega
  have h := rep.trans (card_le_card sub)
  simp at h


end Grid
namespace Cubic
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
abbrev V := ℤ × ℤ × ℤ
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
abbrev P := ℝ × ℝ × ℝ
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
abbrev Ix := Fin 7
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
abbrev R := Fin 6

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def dot (a : V) (p : P) := (a.1 : ℝ) * p.1 + a.2.1 * p.2.1 + a.2.2 * p.2.2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def X (b : Bool) : Ix → V := if b then
  ![(-7,-4,-1),(-4,-1,-7),(-1,-7,-4),(0,0,9),(0,9,0),(3,3,3),(9,0,0)]
  else ![(-5,-1,-1),(-1,-1,0),(-1,0,-1),(0,0,1),(0,1,0),(3,0,0),(4,1,1)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def Y (b : Bool) : Ix → V := if b then
  ![(-9,-9,-9),(-5,1,-2),(-2,-5,1),(1,-2,-5),(2,5,8),(5,8,2),(8,2,5)]
  else ![(-4,-1,-1),(-3,0,0),(0,-1,0),(0,0,-1),(1,0,1),(1,1,0),(5,1,1)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def C (b : Bool) : Ix → V := if b then
  ![(-8,-2,-5),(-5,-8,-2),(-2,-5,-8),(-1,2,5),(2,5,-1),(5,-1,2),(9,9,9)]
  else ![(-4,-2,-1),(-3,-1,0),(-3,0,-1),(1,0,0),(1,1,-1),(2,1,1),(6,1,2)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def base (b : Bool) : R → Ix × Ix × Ix × Ix := if b then
  ![(1,5,3,2),(2,0,4,5),(0,0,6,6),(0,4,6,3),(2,6,4,1),(1,0,3,4)]
  else ![(4,0,5,6),(1,3,4,1),(0,4,5,3),(2,6,3,1),(3,5,5,2),(0,1,6,2)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def xa (b : Bool) (p : P) (i : Ix) := dot (X b i) p
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def ya (b : Bool) (p : P) (j : Ix) := dot (Y b j) p
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def Raw (A B S D : Finset ℝ) : Prop :=
  ∃ (b : Bool) (p : P) (u v : ℝ) (a c : Ix → ℝ) (r : R → ℝ),
    univ.image a = A ∧ univ.image c = B ∧ univ.image r = D ∧
    (∀ i, a i = xa b p i - u) ∧
    (∀ i, c i = ya b p i - v) ∧
    (∀ s ∈ S, ∃ k, s = dot (C b k) p + u - v) ∧
    (∀ t, c (base b t).2.1 = r t * a (base b t).1) ∧
    (∀ t, c (base b t).2.2.2 = r t * a (base b t).2.2.1)

end Cubic
variable {b : Bool} {g : Grid ℝ} {f : ℝ → ℝ → ℝ}
namespace Layout
variable (L : Layout b g f)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem xi : Function.Injective L.X := inj (by rw [L.A,g.na])
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem yi : Function.Injective L.Y := inj (by rw [L.B,g.nb])
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem di : Function.Injective L.D := inj (by rw [L.R,g.nd])
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem inX (i : Index) : L.X i ∈ g.A := L.A ▸ mem_image_of_mem L.X (mem_univ i)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem inD (h : U) : L.D h ∈ g.D := L.R ▸ mem_image_of_mem L.D (mem_univ h)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem nx (i : Index) : L.X i ≠ 0 := by simpa only [L.idrow,id_eq] using g.row (L.inX i)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem ny (i : Index) : L.Y i ≠ 0 := by
  intro e
  apply g.nt
  rw [← L.B]
  exact mem_image.mpr ⟨i,mem_univ _,e⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem nd (i : U) : L.D i ≠ 0 := fun e => g.nu (e ▸ L.inD i)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem od (i : U) : L.D i ≠ 1 := fun e => g.ou (e ▸ L.inD i)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem nz (data : g.ready f) (i : Index) : L.Z i ≠ 0 := by
  obtain ⟨a,m,la⟩ := labelled b i
  obtain ⟨h,own⟩ := (bounds m).2.2.2
  intro e
  apply (data _ (L.inD h)).2
  refine mem_image.mpr ⟨L.X (row a),L.inX _,?_⟩
  rw [Grid.P,L.hits a m h own,L.idrow,id_eq,← L.additive a m,la,e,add_zero,sub_self]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def aligned (h : U) (c : Cell) : Prop :=
  c ∈ entries b ∧ L.Y (col c) = L.D h * L.X (row c)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem link {c} (m : c ∈ entries b) {h} (owner : owns c h = true) :
    g.Q (f (L.D h)) (L.X (row c)) = L.Y (col c) / L.X (row c) := by
  rw [Grid.Q,L.idrow,id_eq,L.hits c m h owner]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem assigned (data : g.ready f) {c} (m : c ∈ repeated b) : ∃ h, L.aligned h c := by
  have a : c ∈ entries b := List.mem_append_left _ m
  obtain ⟨i,j,ne,oi,oj⟩ := two m
  have used : L.Y (col c) / L.X (row c) ∈ g.D := by
    apply g.repeated data _ (L.inX _)
    exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨L.inD i,L.link a oi⟩,
      _,mem_filter.mpr ⟨L.inD j,L.link a oj⟩,fun e => ne (L.di e)⟩
  rw [← L.R] at used
  obtain ⟨h,_,e⟩ := mem_image.mp used
  exact ⟨h,a,(div_eq_iff (L.nx _)).mp e.symm⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem coincide {h : U} {a c} (x : L.aligned h a) (y : L.aligned h c)
    (p : row a = row c ∨ col a = col c ∨ lab a = lab c) : a = c := by
  have r : row a = row c := by
    rcases p with t|t|t
    · exact t
    · apply L.xi
      apply mul_left_cancel₀ (L.nd h)
      rw [← x.2,← y.2,t]
    apply L.xi
    apply mul_left_cancel₀ (sub_ne_zero.mpr (L.od h))
    have e := L.additive a x.1
    rw [t] at e
    linear_combination L.additive c y.1 - e - x.2 + y.2
  exact identify x.1 y.1 r (L.yi (by rw [x.2,y.2,r]))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem taken {h t : U} {a} (x : L.aligned h a) (u : owns a t = true) :
    g.Q (f (L.D t)) (L.X (row a)) = L.D h := by
  rw [L.link x.1 u,div_eq_iff (L.nx _)]
  exact x.2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem law (data : g.ready f) : Incidence (repeated b) (unshared b) L.aligned := by
  refine ⟨fun _ m => L.assigned data m,?_,?_,?_,?_⟩
  · intro h j a x y
    exact L.di (mul_right_cancel₀ (L.nx (row a)) (x.2.symm.trans y.2))
  · intro h c x
    apply Bool.eq_false_iff.mpr
    intro owned
    exact (data _ (L.inD h)).1.2.2.1
      (mem_image.mpr ⟨_,L.inX _,L.taken x owned⟩)
  · intro h j ne
    have n : L.D h ≠ L.D j := fun e => ne (L.di e.symm)
    obtain ⟨a,m,e⟩ := mem_image.mp ((data _ (L.inD j)).1.2.1
      (mem_erase.mpr ⟨n,L.inD h⟩))
    rw [← L.A] at m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨p,mp,own,r⟩ := covered b j i
    refine ⟨p,mp,⟨mp,(div_eq_iff (L.nx _)).mp ?_⟩,own⟩
    rw [← L.link mp own,r]
    exact e
  intro h
  obtain ⟨d,m,cap⟩ := g.owner data (L.D h)
  rw [← L.R] at m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  refine ⟨i,?_⟩
  intro a c x y
  by_cases eq : a = c
  · simp [pair,eq]
  have r : row a ≠ row c := fun e => eq (L.coincide x y (.inl e))
  have s : col a ≠ col c := fun e => eq (L.coincide x y (.inr (.inl e)))
  have u : lab a ≠ lab c := fun e => eq (L.coincide x y (.inr (.inr e)))
  have apart' : apart a c = true := by
    simp [apart,show a.1 ≠ c.1 from fun e => r (congrArg idx e),
      show a.2.1 ≠ c.2.1 from fun e => s (congrArg idx e),
      show a.2.2.1 ≠ c.2.2.1 from fun e => u (congrArg idx e)]
  rw [pair,Bool.or_eq_true,Bool.and_eq_true]
  refine Or.inr ⟨apart',List.all_eq_true.mpr ?_⟩
  intro t _
  by_cases e : t = i
  · simp [e]
  have diff : L.D t ≠ L.D i := fun z => e (L.di z)
  have w := cap _ (L.inD t)
  rw [if_neg diff,if_pos (L.inD h)] at w
  have only : g.count f (L.D t) (L.D h) ≤ 1 := by omega
  have bad : ¬(owns a t = true ∧ owns c t = true) := by
    rintro ⟨aa,cc⟩
    apply r
    apply L.xi
    exact card_le_one.mp only (L.X (row a)) (mem_filter.mpr ⟨L.inX _,L.taken x aa⟩)
      (L.X (row c)) (mem_filter.mpr ⟨L.inX _,L.taken y cc⟩)
  rw [Bool.or_eq_true]
  right
  cases aa : owns a t <;> cases cc : owns c t <;> first | rfl | exact (bad ⟨aa,cc⟩).elim


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def value (n : Nat) : ℝ :=
  if n < 7 then L.X (idx n)
  else if n < 14 then L.Y (idx (n-7)) else L.Z (idx (n-14))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem nonzero (data : g.ready f) (n : Nat) : L.value n ≠ 0 := by
  unfold value
  split
  · exact L.nx _
  split
  · exact L.ny _
  exact L.nz data _
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem distinct {a c : Nat} (d : AwayRoute.diff a c) : L.value a ≠ L.value c := by
  obtain ⟨a14,b14,div,ne⟩ := d
  by_cases a7 : a < 7
  · have c7 : c < 7 := by omega
    rw [value,value,if_pos a7,if_pos c7]
    intro e
    have m := congrArg Fin.val (L.xi e)
    change a % 7 = c % 7 at m
    omega
  have c7 : ¬ c < 7 := by omega
  rw [value,value,if_neg a7,if_neg c7,if_pos a14,if_pos b14]
  intro e
  have m := congrArg Fin.val (L.yi e)
  change (a-7) % 7 = (c-7) % 7 at m
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def scale (h : U) (j : Axis) : ℝ :=
  if j.val = 0 then 1 else if j.val = 1 then L.D h else L.D h - 1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem project_eq {h : U} {a : Cell} (x : L.aligned h a) (j : Axis) :
    L.value (project a j) = L.scale h j * L.X (row a) := by
  obtain ⟨r,s,u,_⟩ := bounds x.1
  fin_cases j
  · change L.value a.1 = 1 * L.X (row a)
    rw [value,if_pos r,one_mul]
    rfl
  · change L.value (a.2.1+7) = L.D h * L.X (row a)
    rw [value,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
    exact x.2
  change L.value (a.2.2.1+14) = (L.D h-1) * L.X (row a)
  rw [value,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  change L.Z (lab a) = _
  linear_combination L.additive a x.1 + x.2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
abbrev State := {v : ℝ // v ≠ 0}
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def act (data : g.ready f) (a : Nat) (v : State) : State :=
  ⟨L.value a * v.val,mul_ne_zero (L.nonzero data _) v.property⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem powers (data : g.ready f) (a n : Nat) (v : State) :
    (power (L.act data) a n v).val = L.value a ^ n * v.val := by
  unfold power
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldr_cons]
    change L.value a * ((List.replicate n a).foldr (L.act data) v).val = _
    rw [ih,pow_succ']
    ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem transfer (data : g.ready f) {a c n : Nat} {v : State}
    (e : power (L.act data) a n v = power (L.act data) c n v) :
    L.value a ^ n = L.value c ^ n := by
  have m := congrArg Subtype.val e
  rw [L.powers,L.powers] at m
  exact mul_right_cancel₀ v.property m

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def frame (data : g.ready f) : Frame L.aligned State where
  act := L.act data
  seed := ⟨1,one_ne_zero⟩
  swap := by
    intro a c v
    apply Subtype.ext
    exact mul_left_comm (L.value a) (L.value c) v.val
  transport := by
    rintro ⟨h,a,c,i,j⟩ x y v
    apply Subtype.ext
    change L.value (project a i) * (L.value (project c j) * v.val) =
      L.value (project c i) * (L.value (project a j) * v.val)
    change L.aligned h a at x
    change L.aligned h c at y
    simp only [L.project_eq x,L.project_eq y]
    ring
  separate := by
    intro a c n ne odd v e
    have m := L.transfer data e
    rcases odd with rfl|rfl
    · exact L.distinct ne (by simpa using m)
    exact L.distinct ne ((show Odd (7:ℕ) from ⟨3,rfl⟩).pow_injective m)
  square := by
    intro a c d ac ad cd v w vc vd
    have m := (sq_eq_sq_iff_eq_or_eq_neg.mp (L.transfer data vc)).resolve_left (L.distinct ac)
    have n := (sq_eq_sq_iff_eq_or_eq_neg.mp (L.transfer data vd)).resolve_left (L.distinct ad)
    exact L.distinct cd (neg_injective (m.symm.trans n))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem must (data : g.ready f) (h : U) :
    L.Y (Cubic.base b h).2.1 = L.D h * L.X (Cubic.base b h).1 ∧
    L.Y (Cubic.base b h).2.2.2 = L.D h * L.X (Cubic.base b h).2.2.1 := by
  obtain ⟨a,c,p,q,e⟩ := AwayRoute.forced (L.frame data) (L.law data) h
  have same : ∀ t i, Cubic.base t i = AwayRoute.base t i := by decide +kernel
  rw [same,← e]
  exact ⟨p.2,q.2⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem labels (data : g.ready f) (z : ℝ) (hz : z ∈ g.C) :
    ∃ k, z = L.Z k := by
  obtain ⟨x,m,e⟩ := mem_image.mp ((data _ (L.inD 0)).1.2.2.2 hz)
  rw [← L.A] at m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  obtain ⟨a,ma,aa,ra⟩ := covered b 0 i
  refine ⟨lab a,?_⟩
  rw [← e,Grid.P,L.idrow,id_eq,← ra,L.hits a ma 0 aa,← L.additive a ma,add_sub_cancel_left]

end Layout


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem affine0 (A B Z : Index → ℝ)
    (hits : ∀ e ∈ entries true, A (row e) + Z (lab e) = B (col e)) :
    ∃ (p : Cubic.P) (u v : ℝ),
      (∀ i, A i = Cubic.xa true p i - u) ∧
      (∀ i, B i = Cubic.ya true p i - v) ∧
      (∀ i, Z i = Cubic.dot (Cubic.C true i) p + u - v) := by
  have h0 : A 0 + Z 2 = B 0 := hits (0,0,2,3) (by decide +kernel)
  have h1 : A 0 + Z 6 = B 4 := hits (0,4,6,48) (by decide +kernel)
  have h2 : A 1 + Z 1 = B 0 := hits (1,0,1,20) (by decide +kernel)
  have h3 : A 1 + Z 6 = B 5 := hits (1,5,6,10) (by decide +kernel)
  have h4 : A 2 + Z 0 = B 0 := hits (2,0,0,40) (by decide +kernel)
  have h5 : A 2 + Z 6 = B 6 := hits (2,6,6,5) (by decide +kernel)
  have h6 : A 3 + Z 2 = B 2 := hits (3,2,2,52) (by decide +kernel)
  have h7 : A 3 + Z 4 = B 4 := hits (3,4,4,11) (by decide +kernel)
  have h8 : A 4 + Z 1 = B 1 := hits (4,1,1,42) (by decide +kernel)
  have h9 : A 4 + Z 5 = B 5 := hits (4,5,5,21) (by decide +kernel)
  have h10 : A 6 + Z 0 = B 3 := hits (6,3,0,7) (by decide +kernel)
  have h11 : A 6 + Z 3 = B 6 := hits (6,6,3,56) (by decide +kernel)
  have h12 : A 0 + Z 4 = B 1 := hits (0,1,4,4) (by decide +kernel)
  have h14 : A 1 + Z 3 = B 1 := hits (1,1,3,1) (by decide +kernel)
  have h16 : A 2 + Z 3 = B 2 := hits (2,2,3,2) (by decide +kernel)
  have h18 : A 5 + Z 0 = B 1 := hits (5,1,0,16) (by decide +kernel)
  let x : ℝ := (-11 * A 0 + 2 * A 1 + 6 * A 2 + 3 * A 3) / 63
  let y : ℝ := (-4 * A 0 + 9 * A 1 - 8 * A 2 + 3 * A 3) / 63
  let z : ℝ := (3 * A 0 - 5 * A 1 - A 2 + 3 * A 3) / 63
  let u := Cubic.dot (-7,-4,-1) (x,y,z) - A 0
  let v := Cubic.dot (-9,-9,-9) (x,y,z) - B 0
  refine ⟨(x,y,z),u,v,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0 = Cubic.dot (-7,-4,-1) (x,y,z) - u
      exact (sub_sub_cancel _ _).symm
    · change A 1 = Cubic.dot (-4,-1,-7) (x,y,z) - u
      norm_num [u,x,y,z,Cubic.dot]; ring
    · change A 2 = Cubic.dot (-1,-7,-4) (x,y,z) - u
      norm_num [u,x,y,z,Cubic.dot]; ring
    · change A 3 = Cubic.dot (0,0,9) (x,y,z) - u
      norm_num [u,x,y,z,Cubic.dot]; ring
    · change A 4 = Cubic.dot (0,9,0) (x,y,z) - u
      linear_combination (norm := (norm_num [u,x,y,z,Cubic.dot]; ring)) h0 - h2 - h6 + h8 - h14 + h16
    · change A 5 = Cubic.dot (3,3,3) (x,y,z) - u
      linear_combination (norm := (norm_num [u,x,y,z,Cubic.dot]; ring)) h0 - h4 - h6 - h14 + h16 + h18
    · change A 6 = Cubic.dot (9,0,0) (x,y,z) - u
      linear_combination (norm := (norm_num [u,x,y,z,Cubic.dot]; ring)) h1 - h5 - h7 + h11 + h12 - h14
  · intro i
    fin_cases i
    · change B 0 = Cubic.dot (-9,-9,-9) (x,y,z) - v
      exact (sub_sub_cancel _ _).symm
    · change B 1 = Cubic.dot (-5,1,-2) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h0 - h6 - h14 + h16
    · change B 2 = Cubic.dot (-2,-5,1) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h0 - h6
    · change B 3 = Cubic.dot (1,-2,-5) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h1 + h4 - h5 - h7 - h10 + h11 + h12 - h14
    · change B 4 = Cubic.dot (2,5,8) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h0 - h6 - h7 + h12 - h14 + h16
    · change B 5 = Cubic.dot (5,8,2) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h0 + h1 - h3 - h6 - h7 + h12 - h14 + h16
    · change B 6 = Cubic.dot (8,2,5) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h0 + h1 - h5 - h6 - h7 + h12 - h14 + h16
  · intro i
    fin_cases i
    · change Z 0 = Cubic.dot (-8,-2,-5) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h4
    · change Z 1 = Cubic.dot (-5,-8,-2) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h2
    · change Z 2 = Cubic.dot (-2,-5,-8) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h0
    · change Z 3 = Cubic.dot (-1,2,5) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h0 - h6 + h16
    · change Z 4 = Cubic.dot (2,5,-1) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h0 - h6 + h12 - h14 + h16
    · change Z 5 = Cubic.dot (5,-1,2) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h1 + h2 - h3 - h7 - h8 + h9 + h12
    · change Z 6 = Cubic.dot (9,9,9) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h0 + h1 - h6 - h7 + h12 - h14 + h16

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem affine1 (A B Z : Index → ℝ)
    (hits : ∀ e ∈ entries false, A (row e) + Z (lab e) = B (col e)) :
    ∃ (p : Cubic.P) (u v : ℝ),
      (∀ i, A i = Cubic.xa false p i - u) ∧
      (∀ i, B i = Cubic.ya false p i - v) ∧
      (∀ i, Z i = Cubic.dot (Cubic.C false i) p + u - v) := by
  have h0 : A 0 + Z 5 = B 1 := hits (0,1,5,6) (by decide +kernel)
  have h1 : A 0 + Z 6 = B 4 := hits (0,4,6,56) (by decide +kernel)
  have h2 : A 1 + Z 4 = B 3 := hits (1,3,4,52) (by decide +kernel)
  have h3 : A 2 + Z 6 = B 6 := hits (2,6,6,7) (by decide +kernel)
  have h4 : A 3 + Z 2 = B 1 := hits (3,1,2,48) (by decide +kernel)
  have h5 : A 3 + Z 4 = B 5 := hits (3,5,4,11) (by decide +kernel)
  have h6 : A 4 + Z 0 = B 0 := hits (4,0,0,38) (by decide +kernel)
  have h7 : A 4 + Z 1 = B 1 := hits (4,1,1,9) (by decide +kernel)
  have h8 : A 5 + Z 1 = B 2 := hits (5,2,1,36) (by decide +kernel)
  have h9 : A 5 + Z 2 = B 3 := hits (5,3,2,3) (by decide +kernel)
  have h10 : A 5 + Z 5 = B 6 := hits (5,6,5,24) (by decide +kernel)
  have h11 : A 6 + Z 0 = B 2 := hits (6,2,0,25) (by decide +kernel)
  have h12 : A 0 + Z 3 = B 0 := hits (0,0,3,1) (by decide +kernel)
  have h13 : A 1 + Z 2 = B 0 := hits (1,0,2,8) (by decide +kernel)
  have h14 : A 1 + Z 3 = B 2 := hits (1,2,3,2) (by decide +kernel)
  have h15 : A 1 + Z 5 = B 4 := hits (1,4,5,1) (by decide +kernel)
  let x : ℝ := (-2 * A 0 + 2 * A 1 + A 2 - A 3) / 7
  let y : ℝ := (A 0 - 8 * A 1 + 3 * A 2 + 4 * A 3) / 7
  let z : ℝ := (A 0 - A 1 - 4 * A 2 + 4 * A 3) / 7
  let u := Cubic.dot (-5,-1,-1) (x,y,z) - A 0
  let v := Cubic.dot (-4,-1,-1) (x,y,z) - B 0
  refine ⟨(x,y,z),u,v,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change A 0 = Cubic.dot (-5,-1,-1) (x,y,z) - u
      exact (sub_sub_cancel _ _).symm
    · change A 1 = Cubic.dot (-1,-1,0) (x,y,z) - u
      norm_num [u,x,y,z,Cubic.dot]; ring
    · change A 2 = Cubic.dot (-1,0,-1) (x,y,z) - u
      norm_num [u,x,y,z,Cubic.dot]; ring
    · change A 3 = Cubic.dot (0,0,1) (x,y,z) - u
      norm_num [u,x,y,z,Cubic.dot]; ring
    · change A 4 = Cubic.dot (0,1,0) (x,y,z) - u
      linear_combination (norm := (norm_num [u,x,y,z,Cubic.dot]; ring)) h1 - h3 - h4 + h7 - h8 + h10 - h12 + h13 + h14 - h15
    · change A 5 = Cubic.dot (3,0,0) (x,y,z) - u
      linear_combination (norm := (norm_num [u,x,y,z,Cubic.dot]; ring)) h1 - h3 + h10 - h15
    · change A 6 = Cubic.dot (4,1,1) (x,y,z) - u
      linear_combination (norm := (norm_num [u,x,y,z,Cubic.dot]; ring)) h1 - h3 - h4 - h6 + h7 - h8 + h10 + h11 + h13 - h15
  · intro i
    fin_cases i
    · change B 0 = Cubic.dot (-4,-1,-1) (x,y,z) - v
      exact (sub_sub_cancel _ _).symm
    · change B 1 = Cubic.dot (-3,0,0) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) -h4 + h13
    · change B 2 = Cubic.dot (0,-1,0) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h12 - h14
    · change B 3 = Cubic.dot (0,0,-1) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h1 - h3 - h9 + h10 + h13 - h15
    · change B 4 = Cubic.dot (1,0,1) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h0 - h4 + h13 - h15
    · change B 5 = Cubic.dot (1,1,0) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h1 + h2 - h3 - h5 - h9 + h10 + h13 - h15
    · change B 6 = Cubic.dot (5,1,1) (x,y,z) - v
      linear_combination (norm := (norm_num [v,x,y,z,Cubic.dot]; ring)) h0 + h1 - h3 - h4 + h13 - h15
  · intro i
    fin_cases i
    · change Z 0 = Cubic.dot (-4,-2,-1) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) -h1 + h3 + h4 + h6 - h7 + h8 - h10 + h12 - h13 - h14 + h15
    · change Z 1 = Cubic.dot (-3,-1,0) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) -h1 + h3 + h8 - h10 + h12 - h14 + h15
    · change Z 2 = Cubic.dot (-3,0,-1) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h13
    · change Z 3 = Cubic.dot (1,0,0) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h12
    · change Z 4 = Cubic.dot (1,1,-1) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h1 + h2 - h3 - h9 + h10 + h13 - h15
    · change Z 5 = Cubic.dot (2,1,1) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h0 - h4 + h13
    · change Z 6 = Cubic.dot (6,1,2) (x,y,z) + u - v
      linear_combination (norm := (norm_num [u,v,x,y,z,Cubic.dot]; ring)) h0 + h1 - h4 + h13 - h15


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem realise (L : Layout b g f) (data : g.ready f) : Cubic.Raw g.A g.B g.C g.D := by
  have emb : ∃ (p : Cubic.P) (u v : ℝ),
      (∀ i, L.X i = Cubic.xa b p i - u) ∧
      (∀ i, L.Y i = Cubic.ya b p i - v) ∧
      (∀ i, L.Z i = Cubic.dot (Cubic.C b i) p + u - v) := by
    cases b
    · exact affine1 _ _ _ L.additive
    exact affine0 _ _ _ L.additive
  obtain ⟨p,u,v,a,c,d⟩ := emb
  refine ⟨b,p,u,v,L.X,L.Y,L.D,L.A,L.B,L.R,a,c,?_,fun h => (L.must data h).1,
    fun h => (L.must data h).2⟩
  intro z hz
  obtain ⟨j,e⟩ := L.labels data z hz
  exact ⟨j,e.trans (d j)⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem classified (r : g.s = id) (data : g.ready f) (shape : Shaped g f) :
    Cubic.Raw g.A g.B g.C g.D ∨
    Cubic.Raw g.B g.A (g.C.image Neg.neg) (g.D.image Inv.inv) := by
  obtain ⟨b,h⟩ := shaped data r shape
  rcases h with a|a
  · obtain ⟨L⟩ := a
    exact Or.inl (realise L data)
  obtain ⟨L⟩ := a
  exact Or.inr (realise L (reflected_ready data r))

end
end AwayIndependent
end
-- === END W30AwayStrong.lean ===

-- === BEGIN W30AwayLightPacked.lean ===
section
namespace AwaySemantic
open AwayRoute AwayCycle

set_option maxHeartbeats 1800000 in
theorem mono (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod (n := 3) x

set_option maxHeartbeats 1800000 in
theorem cy_eq (x i : Nat) : cy x i = (x / 64^i)%8 := by
  rw [cy,mono,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

set_option maxHeartbeats 1800000 in
theorem cz_eq (x i : Nat) : cz x i = ((x / 64^i)/8)%8 := by
  rw [cz,mono,Nat.shiftRight_eq_div_pow,Nat.pow_add,Nat.pow_mul,← Nat.div_div_eq_div_mul]

set_option maxHeartbeats 1800000 in
theorem getPacked (Y Z : Nat → Nat) (xs : List Nat)
    (h : ∀ i ∈ xs, Y i < 7 ∧ Z i < 7) (j : Nat) (k : j < xs.length) :
    let p := xs.foldr (fun i n => n*64 + Y i + 8*Z i) 0
    cy p j = Y xs[j] ∧ cz p j = Z xs[j] := by
  induction xs generalizing j with
  | nil => simp at k
  | cons a xs ih =>
    let p := xs.foldr (fun i n => n*64 + Y i + 8*Z i) 0
    have b := h a (by simp)
    have equal : (p*64+Y a+8*Z a)/64 = p := by omega
    cases j with
    | zero =>
      change cy (p*64+Y a+8*Z a) 0 = Y a ∧ cz (p*64+Y a+8*Z a) 0 = Z a
      rw [cy_eq,cz_eq,Nat.pow_zero,Nat.div_one]
      omega
    | succ j =>
      have e := ih (fun i m => h i (by simp [m])) j (by simpa using k)
      change cy p j = _ ∧ cz p j = _ at e
      rw [cy_eq,cz_eq] at e
      change cy (p*64+Y a+8*Z a) (j+1) = _ ∧ cz (p*64+Y a+8*Z a) (j+1) = _
      rw [cy_eq,cz_eq,Nat.pow_succ',← Nat.div_div_eq_div_mul,equal]
      exact e

set_option maxHeartbeats 1800000 in
theorem packed (Y Z : Nat → Nat) (h : ∀ i, i < 7 → Y i < 7 ∧ Z i < 7) (j : Index) :
    cy (pack Y Z) j.val = Y j.val ∧ cz (pack Y Z) j.val = Z j.val := by
  have e := getPacked Y Z (List.range 7) (fun i m => h i (List.mem_range.mp m)) j.val (by simp [j.isLt])
  simpa only [pack,List.getElem_range] using e

set_option maxHeartbeats 1800000 in
def coding (p s : Index → Index) :=
  pack (fun i => (p (idx i)).val) (fun i => (s (idx i)).val)

set_option maxHeartbeats 1800000 in
theorem atCode (p s : Index → Index) (i : Index) :
    cy (coding p s) i.val = (p i).val ∧ cz (coding p s) i.val = (s i).val := by
  have e := packed (fun j => (p (idx j)).val) (fun j => (s (idx j)).val)
    (fun _ _ => ⟨(p _).isLt,(s _).isLt⟩) i
  have t : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [t] at e
  exact e

end AwaySemantic
end
-- === END W30AwayLightPacked.lean ===

-- === BEGIN W30AwayGraph.lean ===
section
namespace AwaySemantic
open AwayRoute AwayCycle
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
abbrev Order := Equiv.Perm Index

structure System where
  P : U → Index → Index
  S : U → Index → Index

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def System.ren (A : System) (e : Order) : System where
  P h i := e.symm (A.P h (e i))
  S h i := e.symm (A.S h (e i))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def swap4 (a b c d i : Index) : Index :=
  if i = a then b else if i = b then a else if i = c then d else if i = d then c else i
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def apart4 (a b c d : Index) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def ordered4 (a b c d : Index) :=
  a < b ∧ a < c ∧ a < d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

namespace System
variable {A : System} {h k : U} {n m : Nat}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Step (A : System) (h k : U) (a b c d : Index) :=
  ∀ i, A.P k i = A.P h (swap4 a b c d i) ∧ A.S k i = A.S h (swap4 a c b d i)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Edge (A : System) (h k : U) := ∃ a b c d, apart4 a b c d ∧ A.Step h k a b c d
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Single (A : System) (h k : U) := ∃ r, ∀ i, (A.P h i = A.P k i ↔ i = r) ∧
  (A.S h i = A.S k i ↔ i = r)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Separate (A : System) (h k : U) := ∀ i, A.P h i ≠ A.P k i ∧ A.S h i ≠ A.S k i
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Three (A : System) (h k : U) := ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ i,
    (A.P h i = A.P k i ∧ A.S h i = A.S k i) ↔ i = a ∨ i = b ∨ i = c
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Enc (A : System) (h : U) (n : Nat) := ∀ i : Index,
    cy n i.val = (A.P h i).val ∧ cz n i.val = (A.S h i).val

structure Hex (A : System) : Prop where
  zeroP : ∀ i, A.P 0 i = i
  zeroS : ∀ i, A.S 0 i = i
  proper : ∀ i, A.P 2 i ≠ i → A.S 2 i ≠ A.P 2 i
  e01 : A.Edge 0 1
  e12 : A.Edge 1 2
  e23 : A.Edge 2 3
  e34 : A.Edge 3 4
  e45 : A.Edge 4 5
  c50 : A.Three 5 0
  s20 : A.Single 2 0
  s31 : A.Single 3 1
  s40 : A.Single 4 0
  s42 : A.Single 4 2
  s51 : A.Single 5 1
  s53 : A.Single 5 3
  d30 : A.Separate 3 0
  d41 : A.Separate 4 1
  d52 : A.Separate 5 2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem swaps (e : Order) (a b c d i : Index) :
    e (swap4 (e.symm a) (e.symm b) (e.symm c) (e.symm d) i) = swap4 a b c d (e i) := by
  have aux (x : Index) : e i = x ↔ i = e.symm x := e.eq_symm_apply.symm
  unfold swap4
  simp only [aux]
  split_ifs <;> simp

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Edge.ren (u : A.Edge h k) (e : Order) : (A.ren e).Edge h k := by
  obtain ⟨a,b,c,d,o,z⟩ := u
  refine ⟨e.symm a,e.symm b,e.symm c,e.symm d,by simpa only [apart4,ne_eq,e.symm.injective.eq_iff] using o,?_⟩
  intro i
  simpa only [System.ren,swaps,e.symm.injective.eq_iff] using z (e i)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Single.ren (u : A.Single h k) (e : Order) : (A.ren e).Single h k := by
  obtain ⟨r,z⟩ := u
  refine ⟨e.symm r,?_⟩
  intro i
  simpa only [System.ren,e.symm.injective.eq_iff,← e.eq_symm_apply] using z (e i)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Separate.ren (u : A.Separate h k) (e : Order) : (A.ren e).Separate h k := by
  intro i
  simpa only [System.ren,ne_eq,e.symm.injective.eq_iff] using u (e i)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Three.ren (u : A.Three h k) (e : Order) : (A.ren e).Three h k := by
  obtain ⟨a,b,c,x,y,z,v⟩ := u
  refine ⟨e.symm a,e.symm b,e.symm c,e.symm.injective.ne x,e.symm.injective.ne y,
    e.symm.injective.ne z,?_⟩
  intro i
  simpa only [System.ren,e.symm.injective.eq_iff,← e.eq_symm_apply] using v (e i)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Hex.ren (u : A.Hex) (e : Order) : (A.ren e).Hex := by
  refine ⟨?_,?_,?_,u.e01.ren e,u.e12.ren e,u.e23.ren e,u.e34.ren e,u.e45.ren e,u.c50.ren e,
    u.s20.ren e,u.s31.ren e,u.s40.ren e,u.s42.ren e,u.s51.ren e,u.s53.ren e,
    u.d30.ren e,u.d41.ren e,u.d52.ren e⟩
  · intro i; simp [System.ren,u.zeroP]
  · intro i; simp [System.ren,u.zeroS]
  intro i h
  apply e.symm.injective.ne
  exact u.proper _ (fun t => h ((congrArg e.symm t).trans (e.symm_apply_apply i)))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Edge.sorted (u : A.Edge h k) : ∃ a b c d, ordered4 a b c d ∧ A.Step h k a b c d := by
  obtain ⟨a,b,c,d,abc,z⟩ := u
  unfold apart4 at abc
  have p : (ordered4 a b c d ∨ ordered4 b a d c ∨ ordered4 c d a b ∨ ordered4 d c b a) := by
    have q : ∀ a b c d : Index, apart4 a b c d →
        (ordered4 a b c d ∨ ordered4 b a d c ∨ ordered4 c d a b ∨ ordered4 d c b a) := by
      unfold ordered4 apart4
      decide +kernel
    exact q a b c d abc
  rcases p with x|x|x|x
  · exact ⟨a,b,c,d,x,z⟩
  · refine ⟨b,a,d,c,x,?_⟩
    intro i
    have eq : swap4 b a d c i = swap4 a b c d i ∧ swap4 b d a c i = swap4 a c b d i := by
      unfold swap4
      split_ifs <;> grind
    rw [eq.1,eq.2]
    exact z i
  · refine ⟨c,d,a,b,x,?_⟩
    intro i
    have eq : swap4 c d a b i = swap4 a b c d i ∧ swap4 c a d b i = swap4 a c b d i := by
      unfold swap4
      split_ifs <;> grind
    rw [eq.1,eq.2]
    exact z i
  refine ⟨d,c,b,a,x,?_⟩
  intro i
  have eq : swap4 d c b a i = swap4 a b c d i ∧ swap4 d b c a i = swap4 a c b d i := by
    unfold swap4
    split_ifs <;> grind
  rw [eq.1,eq.2]
  exact z i

end System
end
end AwaySemantic
end
-- === END W30AwayGraph.lean ===

-- === BEGIN W30AwayGraph2.lean ===
section
namespace AwaySemantic
open AwayRoute AwayCycle
open scoped Classical
noncomputable section

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem swap_val (a b c d i : Index) :
    twin a.val b.val c.val d.val i.val = (swap4 a b c d i).val := by
  simp only [swap4,twin,beq_iff_eq,Fin.val_inj]
  split_ifs <;> rfl

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem mkOrder (p : Nat) (h : (AwayOrbit.used p).Perm (List.range 7)) :
    ∃ e : Order, ∀ i, (e i).val = AwayOrbit.ren p i.val := by
  let f (i : Index) := idx (AwayOrbit.ren p i.val)
  have hf (i : Index) : (f i).val = AwayOrbit.ren p i.val := by
    apply Nat.mod_eq_of_lt
    exact List.mem_range.mp (h.mem_iff.mp
      (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨i,m,e⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_range.mpr a.isLt))
    exact ⟨⟨i,List.mem_range.mp m⟩,Fin.ext ((hf _).trans e)⟩
  have inj : Function.Injective f := by
    have h : Finset.univ.image f = Finset.univ := by
      ext x
      obtain ⟨i,rfl⟩ := surj x
      exact iff_of_true (Finset.mem_image_of_mem f (Finset.mem_univ i)) (Finset.mem_univ _)
    exact fun _ _ e => Finset.card_image_iff.mp (congrArg Finset.card h)
      (Finset.mem_univ _) (Finset.mem_univ _) e
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,hf⟩

namespace System
variable {A : System} {h k : U} {n m p : Nat}

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Enc.valid (u : A.Enc h n) : ValidWord n := by
  intro i
  rw [(u i).1,(u i).2]
  exact ⟨(A.P h i).isLt,(A.S h i).isLt⟩

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Enc.ren (u : A.Enc h n) (e : Order)
    (r : ∀ i, (e i).val = AwayOrbit.ren p i.val) (v : ValidWord m)
    (w : AwayOrbit.relates p n m = true) : (A.ren e).Enc h m := by
  intro i
  have z := List.all_eq_true.mp w i.val (List.mem_range.mpr i.isLt)
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,← r i,(u (e i)).1,(u (e i)).2] at z
  have a : A.P h (e i) = e ⟨cy m i.val,(v i).1⟩ := Fin.ext (z.1.trans (r ⟨cy m i.val,(v i).1⟩).symm)
  have b : A.S h (e i) = e ⟨cz m i.val,(v i).2⟩ := Fin.ext (z.2.trans (r ⟨cz m i.val,(v i).2⟩).symm)
  simp only [System.ren,a,b,Equiv.symm_apply_apply,and_self]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Edge.encode (u : A.Edge h k) (v : A.Enc h n) :
    ∃ m ∈ around n, A.Enc k m := by
  obtain ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd⟩,step⟩ := u.sorted
  let y := cy n ∘ twin a.val b.val c.val d.val
  let z := cz n ∘ twin a.val c.val b.val d.val
  have vals (i : Index) : y i.val = (A.P k i).val ∧ z i.val = (A.S k i).val := by
    simp only [y,z,Function.comp_apply,swap_val,(step i).1,(step i).2]
    exact ⟨(v _).1,(v _).2⟩
  have good (i : Nat) (hi : i < 7) : y i < 7 ∧ z i < 7 := by
    obtain ⟨left,right⟩ := vals ⟨i,hi⟩
    exact ⟨left.trans_lt (A.P k _).isLt,right.trans_lt (A.S k _).isLt⟩
  refine ⟨pack y z,?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,?_⟩
    refine List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr b.isLt,?_⟩
    refine List.mem_flatMap.mpr ⟨c.val,List.mem_range.mpr c.isLt,?_⟩
    refine List.mem_filterMap.mpr ⟨d.val,List.mem_range.mpr d.isLt,?_⟩
    simp [show a.val < b.val from ab,show a.val < c.val from ac,show a.val < d.val from ad,
      show b.val ≠ c.val from fun e => bc (Fin.ext e),
      show b.val ≠ d.val from fun e => bd (Fin.ext e),
      show c.val ≠ d.val from fun e => cd (Fin.ext e),y,z]
  intro i
  exact ⟨(packed y z good i).1.trans (vals i).1,(packed y z good i).2.trans (vals i).2⟩

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Single.check (u : A.Single h k) (a : A.Enc h n) (b : A.Enc k m) : AwayHex.one n m = true := by
  obtain ⟨r,w⟩ := u
  apply AwaySemantic.singleton r
  · intro i; rw [(a i).1,(b i).1,Fin.val_inj,(w i).1]
  intro i; rw [(a i).2,(b i).2,Fin.val_inj,(w i).2]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Separate.check (u : A.Separate h k) (a : A.Enc h n) (b : A.Enc k m) :
    AwayHex.noneAt n m = true := by
  apply AwaySemantic.disjoint
  · intro i; rw [(a i).1,(b i).1,ne_eq,Fin.val_inj];exact (u i).1
  intro i; rw [(a i).2,(b i).2,ne_eq,Fin.val_inj];exact (u i).2

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 5000 in
theorem Three.check (u : A.Three h k) (a : A.Enc h n) (b : A.Enc k m) : close n m = true := by
  obtain ⟨x,y,z,xy,xz,yz,t⟩ := u
  apply AwaySemantic.triple x y z xy xz yz
  intro i
  rw [(a i).1,(b i).1,(a i).2,(b i).2,Fin.val_inj,Fin.val_inj]
  exact t i

end System
end
end AwaySemantic
end
-- === END W30AwayGraph2.lean ===

-- === BEGIN W30AwayGraph3.lean ===
section
namespace AwaySemantic
open AwayRoute AwayCycle
open AwayHex (sndM)
open scoped Classical
noncomputable section

namespace System
variable {A : System} {n m : Nat}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem joined {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true := by rw [Bool.and_eq_true]; exact h

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem Hex.first (u : A.Hex) : A.Enc 0 initial := by
  have p : ∀ i : Index, cy initial i.val = i.val ∧ cz initial i.val = i.val := by decide +kernel
  intro i
  rw [u.zeroP,u.zeroS]
  exact p i

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem Hex.properCode (u : A.Hex) (m : A.Enc 2 n) : AwayOrbit.proper n = true := by
  apply List.all_eq_true.mpr
  intro j r
  let i : Index := ⟨j,List.mem_range.mp r⟩
  change (cy n i.val == i.val || cz n i.val != cy n i.val) = true
  rw [(m i).1,(m i).2,Bool.or_eq_true,beq_iff_eq,Fin.val_inj]
  by_cases e : A.P 2 i = i
  · exact Or.inl e
  have ne : (A.S 2 i).val ≠ (A.P 2 i).val := fun q => u.proper i e (Fin.ext q)
  exact Or.inr (by simp [ne])

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem Hex.start (u : A.Hex) :
    ∃ e : Order, ∃ p : Order, ∃ m ∈ AwayOrbit.pivots,
      ((A.ren e).ren p).Enc 1 sndM ∧ ((A.ren e).ren p).Enc 2 m := by
  have v : ValidWord sndM := by decide +kernel
  have bound : AwayOrbit.pivots.all (fun t => decide (ValidWord t)) = true := by decide +kernel
  obtain ⟨n,eq,a⟩ := u.e01.encode u.first
  obtain ⟨p,perm,move⟩ := AwayOrbit.anchor eq
  obtain ⟨e,re⟩ := mkOrder p perm
  have e1 := a.ren e re v move
  have x := u.ren e
  obtain ⟨r,er,e2⟩ := x.e12.encode e1
  have m : r ∈ AwayOrbit.seconds := List.mem_filter.mpr
    ⟨er,joined ⟨x.s20.check e2 x.first,x.properCode e2⟩⟩
  obtain ⟨k,hk,q,qs,w,b⟩ := AwayOrbit.pivot m
  obtain ⟨g,rg⟩ := mkOrder q qs
  have vk : ValidWord k := of_decide_eq_true (List.all_eq_true.mp bound k hk)
  exact ⟨e,g,k,hk,e1.ren g rg v w,e2.ren g rg vk b⟩

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem Hex.finish (u : A.Hex) (a : A.Enc 1 sndM) (b : A.Enc 2 m) :
    ∃ t, AwayOrbit.test m t ∧ ∀ h, A.Enc h (AwayOrbit.step m t h) := by
  obtain ⟨l,hl,c⟩ := u.e23.encode b
  obtain ⟨j,hj,d⟩ := u.e34.encode c
  obtain ⟨k,hk,e⟩ := u.e45.encode d
  refine ⟨(l,j,k),⟨?_,?_,?_⟩,?_⟩
  · exact List.mem_filter.mpr ⟨hl,joined
      ⟨u.d30.check c u.first,u.s31.check c a⟩⟩
  · exact List.mem_filter.mpr ⟨hj,joined
      ⟨joined ⟨u.s40.check d u.first,u.d41.check d a⟩,u.s42.check d b⟩⟩
  · exact List.mem_filter.mpr ⟨hk,joined
      ⟨joined ⟨joined ⟨u.c50.check e u.first,u.d52.check e b⟩,
        u.s51.check e a⟩,u.s53.check e c⟩⟩
  intro h
  fin_cases h
  · exact u.first
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

end System
end
end AwaySemantic
end
-- === END W30AwayGraph3.lean ===

-- === BEGIN W30AwayGraph4.lean ===
section
namespace AwayIndependent.Grid
open AwayRoute AwaySemantic
open scoped Classical
noncomputable section
variable {α : Type} {g : Grid α} {f : ℝ → α → ℝ} {base : ℝ}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Labelling.rename (T : Labelling g f base) (e : Equiv.Perm (Fin 7)) :
    Labelling g f base where
  row := e.trans T.row
  P z := (e.trans (T.P z)).trans e.symm
  S z := (e.trans (T.S z)).trans e.symm
  col := by
    intro z hz i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact T.col z hz (e i)
  sym := by
    intro z hz i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact T.sym z hz (e i)
  own := by
    intro z hz i h
    change e.symm (T.S z (e i)) = i
    rw [T.own z hz (e i) h,Equiv.symm_apply_apply]
  inj := T.inj

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
def Labelling.system (T : Labelling g f base) (D : U ≃ ↥g.D) : AwaySemantic.System where
  P h i := T.P (D h) i
  S h i := T.S (D h) i

variable {G : Grid ℝ} {F : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem shaped_of_hex (T : Labelling G F base) (hb : base ∈ G.D) (D : U ≃ ↥G.D)
    (h : (T.system D).Hex) : Shaped G F := by
  obtain ⟨e,p,m,hm,u,v⟩ := h.start
  obtain ⟨t,ht,w⟩ := ((h.ren e).ren p).finish u v
  exact ⟨base,hb,(T.rename e).rename p,D,Or.inl ⟨m,hm,t,ht,w⟩⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem arrangement_of_hex (data : G.ready F) (r : G.s = id)
    (T : Labelling G F base) (hb : base ∈ G.D) (D : U ≃ ↥G.D)
    (h : (T.system D).Hex) : Conclusion G F r :=
  shaped data r (shaped_of_hex T hb D h)

end
end AwayIndependent.Grid
end
-- === END W30AwayGraph4.lean ===

-- === BEGIN W30AwayPath.lean ===
section
namespace AwayIndependent
open Finset AwayRoute
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- Equality of all real-valued sums gives a matching that does not disturb any
    already equal pair. Distinct indices are retained even for duplicate labels. -/
theorem align (f g : ι → ℝ)
    (mass : ∀ H : ℝ → ℝ, ∑ i, H (f i) = ∑ i, H (g i)) :
    ∃ e : Equiv.Perm ι, (∀ i, g (e i) = f i) ∧ (∀ i, f i = g i → e i = i) := by
  let tag : ι → Option ι := fun i => if f i = g i then some i else none
  let F := fun i => (f i,tag i)
  let G := fun i => (g i,tag i)
  have card (z : ℝ × Option ι) :
      Fintype.card {i // F i = z} = Fintype.card {i // G i = z} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    rcases z with ⟨a, _ | j⟩
    · let U := univ.filter fun i => f i = g i ∧ f i = a
      have left : univ.filter (fun i => f i = a) =
          (univ.filter fun i => F i = (a,none)) ∪ U := by
        ext i
        by_cases h : f i = g i <;> simp [U,F,tag,h]
      have right : univ.filter (fun i => g i = a) =
          (univ.filter fun i => G i = (a,none)) ∪ U := by
        ext i
        by_cases h : f i = g i <;> simp [U,G,tag,h]
      have dl : Disjoint (univ.filter fun i => F i = (a,none)) U := by
        apply disjoint_left.mpr
        intro i hi ht
        obtain ⟨eq,_⟩ := (mem_filter.mp ht).2
        simpa [F,tag,eq] using (mem_filter.mp hi).2
      have dr : Disjoint (univ.filter fun i => G i = (a,none)) U := by
        apply disjoint_left.mpr
        intro i hi ht
        obtain ⟨eq,_⟩ := (mem_filter.mp ht).2
        simpa [G,tag,eq] using (mem_filter.mp hi).2
      have eq := mass (fun t => if t = a then 1 else 0)
      simp only [← sum_filter, sum_const,nsmul_eq_mul,mul_one,left,right,
        card_union_of_disjoint dl,card_union_of_disjoint dr] at eq
      exact Nat.add_right_cancel (by exact_mod_cast eq :
        (univ.filter fun i => F i = (a,none)).card + U.card =
        (univ.filter fun i => G i = (a,none)).card + U.card)
    · congr 1
      ext i
      by_cases h : f i = g i <;> simp [F,G,tag,h]
  let e := Equiv.ofFiberEquiv (f := F) (g := G)
    (fun z => Fintype.equivOfCardEq (card z))
  have he (i) : G (e i) = F i :=
    Equiv.ofFiberEquiv_map (f := F) (g := G) (fun z => Fintype.equivOfCardEq (card z)) i
  refine ⟨e,fun i => congrArg Prod.fst (he i),?_⟩
  intro i hi
  have t : tag (e i) = tag i := congrArg Prod.snd (he i)
  by_cases h : f (e i) = g (e i) <;> simp [tag,hi,h] at t
  exact t

namespace Grid
variable {α : Type} (g : Grid α) {f : ℝ → α → ℝ}
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem labelling (data : g.ready f) {base} (hb : base ∈ g.D) :
    Nonempty (Labelling g f base) := by
  let row : Fin 7 ≃ ↥g.A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,g.na])).symm
  have each (H : α → ℝ) : ∑ i, H (row i) = ∑ x ∈ g.A, H x := by
    exact (Equiv.sum_comp row (fun x => H x.val)).trans (sum_attach g.A H)
  have inj {y} (hy : y ∈ g.D) : Set.InjOn (f y) ↑g.A :=
    card_image_iff.mp (by rw [show g.A.image (f y) = _ from (data y hy).1.1,g.nb,g.na])
  have cols (y) (hy : y ∈ g.D) (H : ℝ → ℝ) :
      ∑ i, H (f y (row i)) = ∑ b ∈ g.B, H b := by
    exact (each (fun i => H (f y i))).trans (by
      rw [← show g.A.image (f y) = g.B from (data y hy).1.1,sum_image (inj hy)])
  have syms (y) (hy : y ∈ g.D) (H : ℝ → ℝ) :
      ∑ i, H (g.P (f y) (row i)) = H g.L + ∑ c ∈ g.C, H c := by
    rw [each (fun i => H (g.P (f y) i))]
    obtain ⟨i,_,p⟩ := spare (show g.A.card = g.C.card + 1 by rw [g.na,g.nc])
      (data y hy).1.2.2.2
    have eq : g.P (f y) i = g.L :=
      add_right_cancel (((p id).1.symm).trans (g.totalP (data y hy).1.1))
    rw [(p H).1,eq]
  choose! P col _fix using fun y hy => align (fun i => f y (row i)) (fun i => f base (row i))
    (fun H => (cols y hy H).trans (cols base hb H).symm)
  choose! S sym fix using fun y hy =>
    align (fun i => g.P (f y) (row i)) (fun i => g.P (f base) (row i))
      (fun H => (syms y hy H).trans (syms base hb H).symm)
  refine ⟨row,P,S,col,sym,?_,inj hb⟩
  intro y hy i e
  apply fix y hy i
  simp [Grid.P,e]

namespace Labelling
variable {g : Grid α} {base y : ℝ} (T : Labelling g f base)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem fixed (hy : y ∈ g.D) (i : Fin 7) :
    T.P y i = i ↔ T.S y i = i := by
  constructor
  · intro e
    apply T.own y hy i
    rw [← T.col y hy i,e]
  intro e
  have h := T.sym y hy i
  rw [e,Grid.P,Grid.P] at h
  apply T.yi
  exact (T.col y hy i).trans (sub_left_inj.mp h).symm

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem moved (hy : y ∈ g.D) (i : Fin 7) (h : T.P y i ≠ i) :
    T.S y i ≠ i ∧ T.S y i ≠ T.P y i := by
  refine ⟨fun e => h ((T.fixed hy i).mpr e),?_⟩
  intro e
  have z := T.cell hy i
  rw [e,C] at z
  exact h (T.xi (by linarith))


end Labelling
end Grid
variable {g : Grid ℝ} {f : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem overlap_four (r : g.s = id) (data : g.ready f)
    (rich : ∀ d ∈ g.D, 3 ≤ (g.A.filter fun x => d*x ∈ g.B).card) :
    Four g f := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < g.D.card by rw [g.nd]; decide)
  obtain ⟨T⟩ := Grid.labelling g data hp
  exact Grid.four_meet hp T data r rich

end
end AwayIndependent
end
-- === END W30AwayPath.lean ===

-- === BEGIN W30AwayCircuit.lean ===
section
namespace AwayIndependent
open Finset AwayRoute AwaySemantic
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
private theorem switch {a b c d : Index} (h : apart4 a b c d) :
    Function.Involutive (swap4 a b c d) ∧
    ∀ i, swap4 a b c d i = i → swap4 a c b d i = i := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  constructor
  · intro i
    by_cases s : i = a
    · simp [s,swap4,ab.symm]
    by_cases t : i = b
    · simp [t,swap4,ab.symm]
    by_cases u : i = c
    · simp [u,swap4,ac.symm,bc.symm,ad.symm,bd.symm,cd.symm]
    by_cases v : i = d
    · simp [v,swap4,ac.symm,bc.symm,ad.symm,bd.symm,cd.symm]
    simp [swap4,s,t,u,v]
  intro i
  by_cases s : i = a
  · simp [s,swap4,ab.symm]
  by_cases t : i = b
  · simp [t,swap4,ab.symm,ab]
  by_cases u : i = c
  · simp [u,swap4,ac.symm,bc.symm,cd.symm]
  by_cases v : i = d
  · simp [v,swap4,ad.symm,bd.symm,cd.symm,cd]
  simp [swap4,s,t,u,v]

namespace Grid.Labelling
variable {g : Grid ℝ} {f : ℝ → ℝ → ℝ} {base : ℝ}
    (T : Labelling g f base) (D : U ≃ ↥g.D) {h k m : U}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem cols_of_symbols (i : Index) (s : T.S (D h) i = T.S (D k) i) :
    T.P (D h) i = T.P (D k) i := by
  apply T.yi
  rw [← T.cell (D h).property,← T.cell (D k).property,s]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem two_edges (one : (T.system D).Edge h k) (two : (T.system D).Edge k m)
    (n : common g f (D m) (D h) = 1) : (T.system D).Single m h := by
  obtain ⟨a,b,c,d,ne,step⟩ := one
  obtain ⟨e,u,v,w,nf,more⟩ := two
  obtain ⟨inv,fix⟩ := switch ne
  obtain ⟨inv',fix'⟩ := switch nf
  rw [← T.common_eq (D m).property (D h).property] at n
  obtain ⟨i,eq⟩ := card_eq_one.mp n
  have exactAt (j : Index) : (T.system D).P m j = (T.system D).P h j ↔ j = i := by
    change T.P (D m) j = T.P (D h) j ↔ j = i
    simpa [overlap] using (show j ∈ T.overlap (D m) (D h) ↔ j = i by rw [eq, mem_singleton])
  have t := (exactAt i).mpr rfl
  rw [(more i).1,(step _).1] at t
  have q : swap4 a b c d (swap4 e u v w i) = i := (T.P (D h)).injective t
  have same : swap4 a b c d i = swap4 e u v w i := by
    exact (congrArg (swap4 a b c d) q).symm.trans (inv _)
  have left : swap4 e u v w i = i := by
    apply (exactAt _).mp
    rw [(more _).1,inv' i,(step i).1,same]
  have right := same.trans left
  refine ⟨i,fun j => ⟨exactAt j,?_,?_⟩⟩
  · exact fun r => (exactAt j).mp (T.cols_of_symbols D j r)
  intro hji
  rw [hji,(more i).2,fix' i left,(step i).2,fix i right]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem disjoint_symbols (n : common g f (D h) (D k) = 0) :
    (T.system D).Separate h k := by
  rw [← T.common_eq (D h).property (D k).property, card_eq_zero] at n
  intro i
  have t : T.P (D h) i ≠ T.P (D k) i := by
    intro e
    have u : i ∈ T.overlap (D h) (D k) := mem_filter.mpr ⟨mem_univ _,e⟩
    rw [n] at u
    exact notMem_empty _ u
  exact ⟨t,fun e => t (T.cols_of_symbols D i e)⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem adjacent (edge : (T.system D).Edge h k) :
    (T.system D).Three h k := by
  obtain ⟨a,b,c,d,ne,step⟩ := edge
  obtain ⟨_,fix⟩ := switch ne
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := ne
  let s : Finset Index := {a,b,c,d}
  have size : s.card = 4 := by simp [s,ab,ac,ad,bc,bd,cd]
  have n : (univ \ s).card = 3 := by rw [card_sdiff_of_subset (subset_univ _),size]; decide
  obtain ⟨r,t,u,rt,ru,tu,q⟩ := card_eq_three.mp n
  refine ⟨r,t,u,rt,ru,tu,fun i => ?_⟩
  have eq : i ∈ univ \ s ↔ i = r ∨ i = t ∨ i = u := by rw [q]; simp
  rw [← eq, (step i).1, (step i).2]
  constructor
  · rintro ⟨h1,_⟩
    have z : i = swap4 a b c d i := (T.P (D h)).injective h1
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [s,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · simp [swap4,ab] at z
    · simp [swap4,ab.symm] at z
    · simp [swap4,ac.symm,bc.symm,cd] at z
    · simp [swap4,ad.symm,bd.symm,cd.symm] at z
  intro hi
  have w := (mem_sdiff.mp hi).2
  simp only [s,mem_insert,mem_singleton,not_or] at w
  have f : swap4 a b c d i = i := by simp only [swap4,if_neg w.1,if_neg w.2.1,
    if_neg w.2.2.1,if_neg w.2.2.2]
  rw [f,fix i f]
  exact ⟨rfl,rfl⟩

structure Circuit (T : Labelling g f base) (D : U ≃ ↥g.D) : Prop where
  root : (D 0).val = base
  e01 : (T.system D).Edge 0 1
  e12 : (T.system D).Edge 1 2
  e23 : (T.system D).Edge 2 3
  e34 : (T.system D).Edge 3 4
  e45 : (T.system D).Edge 4 5
  e50 : (T.system D).Edge 5 0
  s20 : common g f (D 2) (D 0) = 1
  s31 : common g f (D 3) (D 1) = 1
  s40 : common g f (D 4) (D 0) = 1
  s42 : common g f (D 4) (D 2) = 1
  s51 : common g f (D 5) (D 1) = 1
  s53 : common g f (D 5) (D 3) = 1
  d30 : common g f (D 3) (D 0) = 0
  d41 : common g f (D 4) (D 1) = 0
  d52 : common g f (D 5) (D 2) = 0

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem single_reverse (e : (T.system D).Single h k) :
    (T.system D).Single k h := by
  obtain ⟨i,q⟩ := e
  exact ⟨i,fun j => ⟨eq_comm.trans (q j).1,eq_comm.trans (q j).2⟩⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem reversed_common (z : common g f (D h) (D k) = 1) :
    common g f (D k) (D h) = 1 := by
  unfold common at *
  rw [show (g.A.filter fun i => f (D k) i = f (D h) i) =
    (g.A.filter fun i => f (D h) i = f (D k) i) from filter_congr fun i _ => eq_comm]
  exact z

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem circuit_hex (r : T.Circuit D) : (T.system D).Hex := by
  have a (i : Index) : T.P (D 0) i = i := by
    apply T.yi
    exact (T.col _ (D 0).property i).trans (by rw [r.root]; rfl)
  exact ⟨a,fun i => (T.fixed (D 0).property i).mp (a i),
    fun i hi => (T.moved (D 2).property i hi).2,
    r.e01,r.e12,r.e23,r.e34,r.e45,T.adjacent D r.e50,
    T.two_edges D r.e01 r.e12 r.s20,T.two_edges D r.e12 r.e23 r.s31,
    T.single_reverse D (T.two_edges D r.e45 r.e50 (reversed_common D r.s40)),
    T.two_edges D r.e23 r.e34 r.s42,
    T.single_reverse D (T.two_edges D r.e50 r.e01 (reversed_common D r.s51)),
    T.two_edges D r.e34 r.e45 r.s53,
    T.disjoint_symbols D (h := 3) (k := 0) r.d30,
    T.disjoint_symbols D (h := 4) (k := 1) r.d41,
    T.disjoint_symbols D (h := 5) (k := 2) r.d52⟩

end Grid.Labelling
end
end AwayIndependent
end
-- === END W30AwayCircuit.lean ===

-- === BEGIN W30AwayMasks.lean ===
-- === BEGIN W30AwayMasks.lean ===
section
namespace AwayIndependent.Cubic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def sub (a b : V) : V := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def add (a b : V) : V := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def sm (n : ℤ) (a : V) : V := (n*a.1,n*a.2.1,n*a.2.2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem dot_sub (a b : V) (p : P) : dot (sub a b) p = dot a p - dot b p := by
  simp only [dot,sub,Int.cast_sub]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem dot_add (a b : V) (p : P) : dot (add a b) p = dot a p + dot b p := by
  simp only [dot,add,Int.cast_add]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem dot_sm (n : ℤ) (a : V) (p : P) : dot (sm n a) p = n * dot a p := by
  simp only [dot,sm,Int.cast_mul]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def comb (a b c t : V) := add (sm t.1 a) (add (sm t.2.1 b) (sm t.2.2 c))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def first (m : R → V) := comb (m 0) (m 1) (m 2)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def second (m : R → V) := comb (m 1) (m 3) (m 4)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def third (m : R → V) := comb (m 2) (m 4) (m 5)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def times (m : R → V) (a b : V) := comb (first m a) (second m a) (third m a) b

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def det (a b c : V) :=
  a.1 * (b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1 * (b.1*c.2.2-b.2.2*c.1) +
  a.2.2 * (b.1*c.2.1-b.2.1*c.1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem kernel_zero {a b c : V} {p : P} (d : det a b c ≠ 0)
    (e : dot a p = 0) (f : dot b p = 0) (g : dot c p = 0) : p = (0,0,0) := by
  have nz : (det a b c : ℝ) ≠ 0 := by exact_mod_cast d
  unfold dot at e f g
  apply Prod.ext
  · apply mul_left_cancel₀ nz
    simp only [det,Int.cast_mul,Int.cast_sub,Int.cast_add,mul_zero]
    linear_combination (b.2.1*(c.2.2 : ℝ)-b.2.2*(c.2.1 : ℝ))*e +
      (c.2.1*(a.2.2 : ℝ)-c.2.2*(a.2.1 : ℝ))*f + (a.2.1*(b.2.2 : ℝ)-a.2.2*(b.2.1 : ℝ))*g
  apply Prod.ext
  · apply mul_left_cancel₀ nz
    simp only [det,Int.cast_mul,Int.cast_sub,Int.cast_add,mul_zero]
    linear_combination (b.2.2*(c.1 : ℝ)-b.1*(c.2.2 : ℝ))*e +
      (c.2.2*(a.1 : ℝ)-c.1*(a.2.2 : ℝ))*f + (a.2.2*(b.1 : ℝ)-a.1*(b.2.2 : ℝ))*g
  apply mul_left_cancel₀ nz
  simp only [det,Int.cast_mul,Int.cast_sub,Int.cast_add,mul_zero]
  linear_combination (b.1*(c.2.1 : ℝ)-b.2.1*(c.1 : ℝ))*e +
    (c.1*(a.2.1 : ℝ)-c.2.1*(a.1 : ℝ))*f + (a.1*(b.2.1 : ℝ)-a.2.1*(b.1 : ℝ))*g

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def cert (m : R → V) (a : V) := det (first m a) (second m a) (third m a)

structure Model (m : R → V) (p : P) (h n : ℝ) : Prop where
  nz : p ≠ (0,0,0)
  hn : h ≠ 0
  xx : h * dot (m 0) p = n * p.1 * p.1
  xy : h * dot (m 1) p = n * p.1 * p.2.1
  xz : h * dot (m 2) p = n * p.1 * p.2.2
  yy : h * dot (m 3) p = n * p.2.1 * p.2.1
  yz : h * dot (m 4) p = n * p.2.1 * p.2.2
  zz : h * dot (m 5) p = n * p.2.2 * p.2.2


namespace Model
variable {m : R → V} {p : P} {h n : ℝ} (d : Model m p h n)
include d

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem x (a : V) : h * dot (first m a) p = n * dot a p * p.1 := by
  simp only [first,comb,dot_add,dot_sm]
  linear_combination (norm := (simp only [dot]; ring)) (a.1 : ℝ) * d.xx + (a.2.1 : ℝ) * d.xy + (a.2.2 : ℝ) * d.xz

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem y (a : V) : h * dot (second m a) p = n * dot a p * p.2.1 := by
  simp only [second,comb,dot_add,dot_sm]
  linear_combination (norm := (simp only [dot]; ring)) (a.1 : ℝ) * d.xy + (a.2.1 : ℝ) * d.yy + (a.2.2 : ℝ) * d.yz

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem z (a : V) : h * dot (third m a) p = n * dot a p * p.2.2 := by
  simp only [third,comb,dot_add,dot_sm]
  linear_combination (norm := (simp only [dot]; ring)) (a.1 : ℝ) * d.xz + (a.2.1 : ℝ) * d.yz + (a.2.2 : ℝ) * d.zz

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem product (a b : V) : h * dot (times m a b) p = n * dot a p * dot b p := by
  simp only [times,comb,dot_add,dot_sm]
  linear_combination (norm := (simp only [dot]; ring)) (b.1 : ℝ) * d.x a + (b.2.1 : ℝ) * d.y a + (b.2.2 : ℝ) * d.z a

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem force {a : V} (eq : dot a p = 0) : cert m a = 0 := by
  by_contra bad
  apply d.nz
  apply kernel_zero bad
  · exact (mul_eq_zero.mp ((d.x a).trans (by rw [eq,mul_zero,zero_mul]))).resolve_left d.hn
  · exact (mul_eq_zero.mp ((d.y a).trans (by rw [eq,mul_zero,zero_mul]))).resolve_left d.hn
  exact (mul_eq_zero.mp ((d.z a).trans (by rw [eq,mul_zero,zero_mul]))).resolve_left d.hn
end Model
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def matrix (b : Bool) : R → V := if b then
  ![(689,308,347),(-382,-238,-241),(-67,35,53),(360,441,249),(-11,-119,4),(-39,-42,-192)]
  else ![(15,3,6),(-25,-12,-3),(59,9,-3),(9,48,26),(16,13,-23),(-75,-22,75)]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def L (b : Bool) : Fin 6 → ℕ := if b then
    ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112]
    else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def M (b : Bool) : Fin 7 → ℕ := if b then
    ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688]
    else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def dx (b : Bool) (r : R) (i : Ix) := sub (X b i) (X b (base b r).1)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def dy (b : Bool) (r : R) (j : Ix) := sub (Y b j) (Y b (base b r).2.1)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def vx (b : Bool) (r : R) := dx b r (base b r).2.2.1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def vy (b : Bool) (r : R) := dy b r (base b r).2.2.2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def cross (b : Bool) (r : R) (i j : Ix) :=
  sub (times (matrix b) (dx b r i) (vy b r)) (times (matrix b) (vx b r) (dy b r j))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem Cmask : ∀ (b : Bool) (i j k : Ix),
    cert (matrix b) (sub (sub (Y b j) (X b i)) (C b k)) = 0 →
    (M b k).testBit (7*i.val+j.val) = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem Dmask : ∀ (b : Bool) (i j : Ix) (r : R),
    cert (matrix b) (cross b r i j) = 0 →
    (L b r).testBit (7*i.val+j.val) = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem incidence {b : Bool} {p : P} {h n : ℝ} (d : Model (matrix b) p h n) :
    (∀ i j k, dot (Y b j) p = dot (X b i) p + dot (C b k) p →
      (M b k).testBit (7*i.val+j.val) = true) ∧
    (∀ i j r, dot (dx b r i) p * dot (vy b r) p = dot (vx b r) p * dot (dy b r j) p →
      (L b r).testBit (7*i.val+j.val) = true) := by
  constructor
  · intro i j k eq
    apply Cmask b i j k
    apply d.force
    rw [dot_sub,dot_sub,eq]
    ring
  intro i j r eq
  apply Dmask b i j r
  apply d.force
  apply mul_left_cancel₀ d.hn
  rw [cross,dot_sub,mul_sub,d.product,d.product,mul_zero]
  linear_combination n * eq


set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem liftLeft (x y z : ℝ)
    (nu : 11*x+14*y+17*z ≠ 0)
    (nv : x-2*y+z ≠ 0)
    (nh : x+y-2*z ≠ 0)
    (q0 : -819*x^4+2889*x^3*y+4266*x^2*y^2+1449*x*y^3+2835*y^4-21915*x^3*z-22302*x^2*y*z+9801*x*y^2*z+18207*y^3*z-35073*x^2*z^2+2862*x*y*z^2+32994*y^2*z^2-14238*x*z^3+18819*y*z^3+225*z^4 = 0)
    (q1 : 2835*x^4+18207*x^3*y+32994*x^2*y^2+18819*x*y^3+225*y^4+1449*x^3*z+9801*x^2*y*z+2862*x*y^2*z-14238*y^3*z+4266*x^2*z^2-22302*x*y*z^2-35073*y^2*z^2+2889*x*z^3-21915*y*z^3-819*z^4 = 0)
    (q2 : 126*x^4+3303*x^3*y+22599*x^2*y^2+32877*x*y^3+12240*y^4-783*x^3*z-15984*x^2*y*z+189*x*y^2*z+15876*y^3*z-6993*x^2*z^2-32400*x*y*z^2-8316*y^2*z^2-7974*x*z^3-12384*y*z^3-2376*z^4 = 0)
    (q3 : 504*x^4+5274*x^3*y+9315*x^2*y^2+5067*x*y^3+765*y^4-3132*x^3*z+17145*x^2*y*z+34776*x*y^2*z+13041*y^3*z-27972*x^2*z^2-13365*x*y*z^2+12096*y^2*z^2-31896*x*z^3-12114*y*z^3-9504*z^4 = 0)
    (q4 : 9504*x^4+31896*x^3*y+27972*x^2*y^2+3132*x*y^3-504*y^4+12114*x^3*z+13365*x^2*y*z-17145*x*y^2*z-5274*y^3*z-12096*x^2*z^2-34776*x*y*z^2-9315*y^2*z^2-13041*x*z^3-5067*y*z^3-765*z^4 = 0)
    (q5 : -225*x^4+14238*x^3*y+35073*x^2*y^2+21915*x*y^3+819*y^4-18819*x^3*z-2862*x^2*y*z+22302*x*y^2*z-2889*y^3*z-32994*x^2*z^2-9801*x*y*z^2-4266*y^2*z^2-18207*x*z^3-1449*y*z^3-2835*z^4 = 0)
    (q6 : 2376*x^4+7974*x^3*y+6993*x^2*y^2+783*x*y^3-126*y^4+12384*x^3*z+32400*x^2*y*z+15984*x*y^2*z-3303*y^3*z+8316*x^2*z^2-189*x*y*z^2-22599*y^2*z^2-15876*x*z^3-32877*y*z^3-12240*z^4 = 0)
    : Model (matrix true) (x,y,z) (x+y-2*z) 441 := by
  refine ⟨?_,nh,?_,?_,?_,?_,?_,?_⟩
  · intro eq
    simp only [Prod.mk.injEq] at eq
    apply nh
    rw [eq.1,eq.2.1,eq.2.2]
    ring
  · change (x+y-2*z) * dot (689,308,347) (x,y,z) = 441 * x * x
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (63 : ℝ) ≠ 0) nu) nv)
    linear_combination (15) * q0 + (-101) * q1 + (-47) * q2 + (-20) * q3 + (34) * q4 + (66) * q5 + (75) * q6
  · change (x+y-2*z) * dot (-382,-238,-241) (x,y,z) = 441 * x * y
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (63 : ℝ) ≠ 0) nu) nv)
    linear_combination (-27) * q0 + (67) * q1 + (37) * q2 + (22) * q3 + (-36) * q4 + (-18) * q5 + (-65) * q6
  · change (x+y-2*z) * dot (-67,35,53) (x,y,z) = 441 * x * z
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (63 : ℝ) ≠ 0) nu) nv)
    linear_combination (-6) * q0 + (-17) * q1 + (-5) * q2 + (1) * q3 + (-1) * q4 + (24) * q5 + (5) * q6
  · change (x+y-2*z) * dot (360,441,249) (x,y,z) = 441 * y * y
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (189 : ℝ) ≠ 0) nu) nv)
    linear_combination (185) * q0 + (-79) * q1 + (-29) * q2 + (-4) * q3 + (74) * q4 + (-110) * q5 + (169) * q6
  · change (x+y-2*z) * dot (-11,-119,4) (x,y,z) = 441 * y * z
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (189 : ℝ) ≠ 0) nu) nv)
    linear_combination (52) * q0 + (61) * q1 + (41) * q2 + (31) * q3 + (-17) * q4 + (-82) * q5 + (-13) * q6
  · change (x+y-2*z) * dot (-39,-42,-192) (x,y,z) = 441 * z * z
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (189 : ℝ) ≠ 0) nu) nv)
    linear_combination (17) * q0 + (5) * q1 + (13) * q2 + (17) * q3 + (-10) * q4 + (-5) * q5 + (1) * q6

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem liftRight (x y z : ℝ)
    (nu : 3*x-y ≠ 0)
    (nv : 5*x+y+2*z ≠ 0)
    (nh : x+y+z ≠ 0)
    (q0 : -555*x^4-544*x^3*y-121*x^2*y^2-7*x*y^3-39*x^3*z-47*x^2*y*z+41*x*y^2*z+7*y^3*z+43*x^2*z^2+19*x*y*z^2+13*y^2*z^2+2*x*z^3+4*y*z^3 = 0)
    (q1 : 15*x^4+205*x^3*y+189*x^2*y^2+36*x*y^3+2*y^4-141*x^3*z-100*x^2*y*z+4*x*y^2*z+y^3*z-16*x^2*z^2-43*x*y*z^2-8*y^2*z^2+7*x*z^3-7*y*z^3 = 0)
    (q2 : -240*x^4-244*x^3*y-18*x^2*y^2+30*x*y^3+4*y^4+60*x^3*z+7*x^2*y*z-15*x*y^2*z+2*y^3*z+12*x^2*z^2+8*x*y*z^2-4*y^2*z^2-3*x*z^3+y*z^3 = 0)
    (q3 : -360*x^4-366*x^3*y-27*x^2*y^2+45*x*y^3+6*y^4-120*x^3*z-98*x^2*y*z+16*x*y^2*z+10*y^3*z+18*x^2*z^2-9*x*y*z^2+y^2*z^2+6*x*z^3-2*y*z^3 = 0)
    (q4 : 1080*x^4+759*x^3*y+206*x^2*y^2+24*x*y^3+y^4+279*x^3*z+96*x^2*y*z+24*x*y^2*z+2*y^3*z-198*x^2*z^2-91*x*y*z^2-7*y^2*z^2-75*x*z^3-14*y*z^3-6*z^4 = 0)
    (q5 : -75*x^4-20*x^3*y+81*x^2*y^2+27*x*y^3+2*y^4-195*x^3*z-184*x^2*y*z-2*x*y^2*z+4*y^3*z-24*x^2*z^2-23*x*y*z^2+6*y^2*z^2+13*x*z^3+4*y*z^3+2*z^4 = 0)
    (q6 : 720*x^4+786*x^3*y+303*x^2*y^2+51*x*y^3+3*y^4+186*x^3*z+43*x^2*y*z-12*x*y^2*z-y^3*z-132*x^2*z^2-105*x*y*z^2-14*y^2*z^2-50*x*z^3-14*y*z^3-4*z^4 = 0)
    : Model (matrix false) (x,y,z) (x+y+z) 49 := by
  refine ⟨?_,nh,?_,?_,?_,?_,?_,?_⟩
  · intro eq
    simp only [Prod.mk.injEq] at eq
    apply nh
    rw [eq.1,eq.2.1,eq.2.2]
    ring
  · change (x+y+z) * dot (15,3,6) (x,y,z) = 49 * x * x
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) nu) nv)
    linear_combination (-3) * q1 + (-13) * q2 + (5) * q3 + (-19) * q4 + (-17) * q5 + (20) * q6
  · change (x+y+z) * dot (-25,-12,-3) (x,y,z) = 49 * x * y
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) nu) nv)
    linear_combination (7) * q0 + (19) * q1 + (17) * q2 + (1) * q3 + (27) * q4 + (19) * q5 + (-31) * q6
  · change (x+y+z) * dot (59,9,-3) (x,y,z) = 49 * x * z
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) nu) nv)
    linear_combination (-7) * q0 + (-16) * q1 + (-4) * q2 + (-6) * q3 + (-8) * q4 + (-2) * q5 + (11) * q6
  · change (x+y+z) * dot (9,48,26) (x,y,z) = 49 * y * y
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) nu) nv)
    linear_combination (-56) * q0 + (43) * q1 + (23) * q2 + (10) * q3 + (-10) * q4 + (-76) * q5 + (-23) * q6
  · change (x+y+z) * dot (16,13,-23) (x,y,z) = 49 * y * z
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) nu) nv)
    linear_combination (49) * q0 + (-62) * q1 + (-40) * q2 + (-11) * q3 + (-17) * q4 + (57) * q5 + (54) * q6
  · change (x+y+z) * dot (-75,-22,75) (x,y,z) = 49 * z * z
    norm_num [dot]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (7 : ℝ) ≠ 0) nu) nv)
    linear_combination (-42) * q0 + (78) * q1 + (44) * q2 + (17) * q3 + (25) * q4 + (-55) * q5 + (-65) * q6


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- Transfer the computed closure from translated coordinates back to
    arbitrary origins. Only two defining cells per ray are required. -/
theorem enclose {b : Bool} {p : P} {h n : ℝ} (d : Model (matrix b) p h n)
    (A B Z : Ix → ℝ) (D : R → ℝ) (u v : ℝ)
    (x : ∀ i, A i = dot (X b i) p - u)
    (y : ∀ j, B j = dot (Y b j) p - v)
    (z : ∀ k, Z k = dot (C b k) p + u - v)
    (one : ∀ r, B (base b r).2.1 = D r * A (base b r).1)
    (two : ∀ r, B (base b r).2.2.2 = D r * A (base b r).2.2.1) :
    (∀ i j r, B j = D r * A i → (L b r).testBit (7*i.val+j.val) = true) ∧
    (∀ i j k, B j = A i + Z k → (M b k).testBit (7*i.val+j.val) = true) := by
  constructor
  · intro i j r eq
    apply (incidence d).2
    have row (t) : dot (X b t) p = A t + u := sub_eq_iff_eq_add.mp (x t).symm
    have col (t) : dot (Y b t) p = B t + v := sub_eq_iff_eq_add.mp (y t).symm
    simp only [vx,vy,dx,dy,dot_sub,row,col,eq,one,two]
    ring
  intro i j k eq
  apply (incidence d).1
  rw [x,y,z] at eq
  linarith


end
end AwayIndependent.Cubic
end
-- === END W30AwayMasks.lean ===

-- === END W30AwayMasks.lean ===

-- === BEGIN W30AwayFinal.lean ===
-- === BEGIN W30AwayFinal.lean ===
section
namespace AwayIndependent
open Finset
open scoped Classical
noncomputable section
namespace Pencil
variable {α β : Type} {X : α → ℝ} {Y : β → ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
abbrev Line := ℝ × ℝ × ℝ

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def sec (X : α → ℝ) (Y : β → ℝ) (p q : α × β) : Line :=
  (Y q.2 - Y p.2, X p.1 - X q.1, X q.1 * Y p.2 - X p.1 * Y q.2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def eval (l : Line) (u v : ℝ) := l.1 * u + l.2.1 * v + l.2.2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def det (l m : Line) := l.1 * m.2.1 - m.1 * l.2.1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def quartic (l m n : Line) :=
  det l m * n.2.2 - det n m * l.2.2 - det l n * m.2.2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- The incidence relation after any separate translations of the axes. -/
def Ray (X : α → ℝ) (Y : β → ℝ) (u v r : ℝ) (p : α × β) : Prop :=
  Y p.2 - v = r * (X p.1 - u)

variable {u v r s : ℝ} {p q a b t : α × β}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem slope (hp : Ray X Y u v r p) (hq : Ray X Y u v r q) :
    (sec X Y p q).1 = -r * (sec X Y p q).2.1 := by
  unfold sec
  unfold Ray at hp hq
  dsimp
  linarith

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem centre (hp : Ray X Y u v r p) (hq : Ray X Y u v r q) :
    eval (sec X Y p q) u v = 0 := by
  unfold Ray at hp hq
  simp only [eval,sec]
  rw [sub_eq_iff_eq_add.mp hp,sub_eq_iff_eq_add.mp hq]
  ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem concurrent {l m n : Line}
    (hl : eval l u v = 0) (hm : eval m u v = 0) (hn : eval n u v = 0) :
    quartic l m n = 0 := by
  unfold eval at hl hm hn
  unfold quartic
  rw [show l.2.2 = -(l.1*u + l.2.1*v) by linarith,
      show m.2.2 = -(m.1*u + m.2.1*v) by linarith,
      show n.2.2 = -(n.1*u + n.2.1*v) by linarith]
  unfold det
  ring


end Pencil
namespace Cubic
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def primary (b : Bool) (r : R) := ((base b r).1,(base b r).2.1)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def secondary (b : Bool) (r : R) := ((base b r).2.2.1,(base b r).2.2.2)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def ray (b : Bool) (p : P) (r : R) :=
  Pencil.sec (xa b p) (ya b p) (primary b r) (secondary b r)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def coefficients (p : P) (a b c d : V) : Pencil.Line :=
  (dot d p - dot b p, dot a p - dot c p, dot c p * dot b p - dot a p * dot d p)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem fit {b : Bool} {p : P}
    (xi : Function.Injective (xa b p)) (yi : Function.Injective (ya b p))
    (h : ∀ i j k, Pencil.quartic (ray b p i) (ray b p j) (ray b p k) = 0) :
    ∃ h n, Model (matrix b) p h n := by
  obtain ⟨x,y,z⟩ := p
  cases b
  · refine ⟨_,_,liftRight x y z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro e
      apply (by decide : (4 : Ix) ≠ 5)
      apply xi
      change dot (0,1,0) (x,y,z) = dot (3,0,0) (x,y,z)
      norm_num [dot]
      linarith
    · intro e
      apply (by decide : (0 : Ix) ≠ 3)
      apply xi
      change dot (-5,-1,-1) (x,y,z) = dot (0,0,1) (x,y,z)
      norm_num [dot]
      linarith
    · intro e
      apply (by decide : (1 : Ix) ≠ 3)
      apply xi
      change dot (-1,-1,0) (x,y,z) = dot (0,0,1) (x,y,z)
      norm_num [dot]
      linarith
    · have eq := h 0 1 2
      change Pencil.quartic
        (coefficients (x,y,z) (0,1,0) (-4,-1,-1) (3,0,0) (5,1,1))
        (coefficients (x,y,z) (-1,-1,0) (0,0,-1) (0,1,0) (-3,0,0))
        (coefficients (x,y,z) (-5,-1,-1) (1,0,1) (3,0,0) (0,0,-1)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 1 3
      change Pencil.quartic
        (coefficients (x,y,z) (0,1,0) (-4,-1,-1) (3,0,0) (5,1,1))
        (coefficients (x,y,z) (-1,-1,0) (0,0,-1) (0,1,0) (-3,0,0))
        (coefficients (x,y,z) (-1,0,-1) (5,1,1) (0,0,1) (-3,0,0)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 1 4
      change Pencil.quartic
        (coefficients (x,y,z) (0,1,0) (-4,-1,-1) (3,0,0) (5,1,1))
        (coefficients (x,y,z) (-1,-1,0) (0,0,-1) (0,1,0) (-3,0,0))
        (coefficients (x,y,z) (0,0,1) (1,1,0) (3,0,0) (0,-1,0)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 1 5
      change Pencil.quartic
        (coefficients (x,y,z) (0,1,0) (-4,-1,-1) (3,0,0) (5,1,1))
        (coefficients (x,y,z) (-1,-1,0) (0,0,-1) (0,1,0) (-3,0,0))
        (coefficients (x,y,z) (-5,-1,-1) (-3,0,0) (4,1,1) (0,-1,0)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 2 3
      change Pencil.quartic
        (coefficients (x,y,z) (0,1,0) (-4,-1,-1) (3,0,0) (5,1,1))
        (coefficients (x,y,z) (-5,-1,-1) (1,0,1) (3,0,0) (0,0,-1))
        (coefficients (x,y,z) (-1,0,-1) (5,1,1) (0,0,1) (-3,0,0)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 2 4
      change Pencil.quartic
        (coefficients (x,y,z) (0,1,0) (-4,-1,-1) (3,0,0) (5,1,1))
        (coefficients (x,y,z) (-5,-1,-1) (1,0,1) (3,0,0) (0,0,-1))
        (coefficients (x,y,z) (0,0,1) (1,1,0) (3,0,0) (0,-1,0)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 2 5
      change Pencil.quartic
        (coefficients (x,y,z) (0,1,0) (-4,-1,-1) (3,0,0) (5,1,1))
        (coefficients (x,y,z) (-5,-1,-1) (1,0,1) (3,0,0) (0,0,-1))
        (coefficients (x,y,z) (-5,-1,-1) (-3,0,0) (4,1,1) (0,-1,0)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
  · refine ⟨_,_,liftLeft x y z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro e
      apply (by decide : (0 : Ix) ≠ 4)
      apply yi
      change dot (-9,-9,-9) (x,y,z) = dot (2,5,8) (x,y,z)
      norm_num [dot]
      linarith
    · intro e
      apply (by decide : (1 : Ix) ≠ 2)
      apply xi
      change dot (-4,-1,-7) (x,y,z) = dot (-1,-7,-4) (x,y,z)
      norm_num [dot]
      linarith
    · intro e
      apply (by decide : (0 : Ix) ≠ 1)
      apply xi
      change dot (-7,-4,-1) (x,y,z) = dot (-4,-1,-7) (x,y,z)
      norm_num [dot]
      linarith
    · have eq := h 0 1 2
      change Pencil.quartic
        (coefficients (x,y,z) (-4,-1,-7) (5,8,2) (0,0,9) (-2,-5,1))
        (coefficients (x,y,z) (-1,-7,-4) (-9,-9,-9) (0,9,0) (5,8,2))
        (coefficients (x,y,z) (-7,-4,-1) (-9,-9,-9) (9,0,0) (8,2,5)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 1 3
      change Pencil.quartic
        (coefficients (x,y,z) (-4,-1,-7) (5,8,2) (0,0,9) (-2,-5,1))
        (coefficients (x,y,z) (-1,-7,-4) (-9,-9,-9) (0,9,0) (5,8,2))
        (coefficients (x,y,z) (-7,-4,-1) (2,5,8) (9,0,0) (1,-2,-5)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 1 4
      change Pencil.quartic
        (coefficients (x,y,z) (-4,-1,-7) (5,8,2) (0,0,9) (-2,-5,1))
        (coefficients (x,y,z) (-1,-7,-4) (-9,-9,-9) (0,9,0) (5,8,2))
        (coefficients (x,y,z) (-1,-7,-4) (8,2,5) (0,9,0) (-5,1,-2)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 1 5
      change Pencil.quartic
        (coefficients (x,y,z) (-4,-1,-7) (5,8,2) (0,0,9) (-2,-5,1))
        (coefficients (x,y,z) (-1,-7,-4) (-9,-9,-9) (0,9,0) (5,8,2))
        (coefficients (x,y,z) (-4,-1,-7) (-9,-9,-9) (0,0,9) (2,5,8)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 2 3
      change Pencil.quartic
        (coefficients (x,y,z) (-4,-1,-7) (5,8,2) (0,0,9) (-2,-5,1))
        (coefficients (x,y,z) (-7,-4,-1) (-9,-9,-9) (9,0,0) (8,2,5))
        (coefficients (x,y,z) (-7,-4,-1) (2,5,8) (9,0,0) (1,-2,-5)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 2 4
      change Pencil.quartic
        (coefficients (x,y,z) (-4,-1,-7) (5,8,2) (0,0,9) (-2,-5,1))
        (coefficients (x,y,z) (-7,-4,-1) (-9,-9,-9) (9,0,0) (8,2,5))
        (coefficients (x,y,z) (-1,-7,-4) (8,2,5) (0,9,0) (-5,1,-2)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq
    · have eq := h 0 2 5
      change Pencil.quartic
        (coefficients (x,y,z) (-4,-1,-7) (5,8,2) (0,0,9) (-2,-5,1))
        (coefficients (x,y,z) (-7,-4,-1) (-9,-9,-9) (9,0,0) (8,2,5))
        (coefficients (x,y,z) (-4,-1,-7) (-9,-9,-9) (0,0,9) (2,5,8)) = 0 at eq
      norm_num [Pencil.quartic,Pencil.det,coefficients,dot] at eq
      linear_combination eq


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
def Pattern (A B S D : Finset ℝ) (rev : Bool) : Prop :=
  ∃ (b : Bool) (a c : Ix → ℝ) (r : R → ℝ) (J : ℝ → Ix),
    univ.image a = A ∧ univ.image c = B ∧ univ.image r = D ∧ Set.InjOn J ↑S ∧
    (∀ i j t, c j = r t * a i →
      (L b t).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val) = true) ∧
    (∀ i j s, s ∈ S → c j = a i + s →
      (M b (J s)).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val) = true)

variable {A B S D : Finset ℝ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem raw_pattern (na : A.card = 7) (nb : B.card = 7)
    (h : Raw A B S D) : Pattern A B S D false := by
  obtain ⟨b,p,u,v,a,c,r,ea,ec,er,x,y,z,one,two⟩ := h
  have inj (f : Ix → ℝ) (n : (univ.image f).card = 7) : Function.Injective f := by
    have e := card_image_iff.mp (show (univ.image f).card = univ.card by rw [n]; simp)
    exact fun _ _ h => e (mem_univ _) (mem_univ _) h
  have ai := inj a (by rw [ea,na])
  have ci := inj c (by rw [ec,nb])
  have xi : Function.Injective (xa b p) := by
    intro i j e
    apply ai
    rw [x,x,e]
  have yi : Function.Injective (ya b p) := by
    intro i j e
    apply ci
    rw [y,y,e]
  have q (t) : Pencil.eval (ray b p t) u v = 0 := by
    have h1 : Pencil.Ray (xa b p) (ya b p) u v (r t) (primary b t) := by
      simpa only [Pencil.Ray,primary,← x,← y] using one t
    have h2 : Pencil.Ray (xa b p) (ya b p) u v (r t) (secondary b t) := by
      simpa only [Pencil.Ray,secondary,← x,← y] using two t
    exact Pencil.centre h1 h2
  obtain ⟨h,n,model⟩ := fit xi yi (fun i j k => Pencil.concurrent (q i) (q j) (q k))
  obtain ⟨hr,hs⟩ := enclose model a c (fun k => dot (C b k) p + u - v) r u v x y
    (fun _ => rfl) one two
  choose! J hj using z
  refine ⟨b,a,c,r,J,ea,ec,er,?_,hr,?_⟩
  · intro s is t it e
    rw [hj s is,hj t it,e]
  intro i j s ss e
  exact hs i j (J s) (e.trans (congrArg (a i + ·) (hj s ss)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem transpose_pattern (na : A.card = 7) (nb : B.card = 7)
    (nd : 0 ∉ D) (h : Raw B A (S.image Neg.neg) (D.image Inv.inv)) :
    Pattern A B S D true := by
  obtain ⟨b,c,a,r,J,ec,ea,er,ji,hr,hs⟩ := raw_pattern nb na h
  have nz (t) : r t ≠ 0 := by
    have ht := mem_image_of_mem r (mem_univ t)
    rw [er] at ht
    obtain ⟨d,hd,eq⟩ := mem_image.mp ht
    rw [← eq]
    exact inv_ne_zero (fun e => nd (e ▸ hd))
  refine ⟨b,a,c,fun t => (r t)⁻¹,fun s => J (-s),ea,ec,?_,?_,?_,?_⟩
  · change univ.image (Inv.inv ∘ r) = D
    rw [← image_image,er,image_image]
    simp
  · intro s ss t st e
    exact neg_injective (ji (mem_image_of_mem Neg.neg ss) (mem_image_of_mem Neg.neg st) e)
  · intro i j t e
    exact hr j i t (by rw [e,mul_inv_cancel_left₀ (nz t)])
  intro i j s ss e
  exact hs j i (-s) (mem_image_of_mem Neg.neg ss) (by rw [e];ring)


/-- Exact local copy of the classification target. -/
def Target : Prop :=
  ∀ A B C D : Finset ℝ, A.card = 7 → B.card = 7 → C.card = 6 → D.card = 6 →
  0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D →
  ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y) = B ∧
    C ⊆ A.image (fun u => f y u - u) ∧ 0 ∉ A.image (fun u => f y u - u) ∧
    D.erase y ⊆ A.image (fun u => f y u / u) ∧ y ∉ A.image (fun u => f y u / u)) →
  (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) →
  ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧
  18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧
  ∀ t : ℝ → ℝ, (∑ y ∈ D, t y) = 0 →
    (∀ H : ℝ → ℝ, (∑ y ∈ D, t y * ∑ u ∈ A, H (f y u / u)) = 0) → ∀ y ∈ D, t y = 0) →
  ∃ b rev : Bool,
  let L : Fin 6 → ℕ := if b then
    ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112]
    else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]
  let M : Fin 7 → ℕ := if b then
    ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688]
    else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]
  ∃ X Y : Fin 7 → ℝ, ∃ R : Fin 6 → ℝ, ∃ J : ℝ → Fin 7,
    univ.image X = A ∧ univ.image Y = B ∧ univ.image R = D ∧ Set.InjOn J ↑C ∧
    (∀ i j r, Y j = R r * X i → (L r).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val) = true) ∧
    (∀ i j x, x ∈ C → Y j = X i + x → (M (J x)).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val) = true)

def Coverage : Prop :=
  ∀ A B C D : Finset ℝ, A.card = 7 → B.card = 7 → C.card = 6 → D.card = 6 →
  0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D →
  ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y) = B ∧
    C ⊆ A.image (fun u => f y u - u) ∧ 0 ∉ A.image (fun u => f y u - u) ∧
    D.erase y ⊆ A.image (fun u => f y u / u) ∧ y ∉ A.image (fun u => f y u / u)) →
  (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) →
  ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧
  18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧
  ∀ t : ℝ → ℝ, (∑ y ∈ D, t y) = 0 →
    (∀ H : ℝ → ℝ, (∑ y ∈ D, t y * ∑ u ∈ A, H (f y u / u)) = 0) → ∀ y ∈ D, t y = 0) →
  Raw A B C D ∨ Raw B A (C.image Neg.neg) (D.image Inv.inv)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem classification_of_coverage (cov : Coverage) : Target := by
  intro A B S D na nb ns nd za zb zs zd od f hf rich more
  rcases cov A B S D na nb ns nd za zb zs zd od f hf rich more with h|h
  · obtain ⟨b,q⟩ := raw_pattern na nb h
    exact ⟨b,false,q⟩
  obtain ⟨b,q⟩ := transpose_pattern na nb zd h
  exact ⟨b,true,q⟩


end Cubic
end
end AwayIndependent
end
-- === END W30AwayFinal.lean ===

-- === END W30AwayFinal.lean ===

-- === BEGIN AwayLocalH2bAdapter.lean ===
namespace AwayLocalH2bAdapter
open Finset
open scoped Classical
open AwayIndependent AwayIndependent.Cubic

theorem away_R2_Local_H2 :
    ∀ A B C D : Finset ℝ, A.card=7 → B.card=7 → C.card=6 → D.card=6 → 0 ∉ A → 0 ∉ B → 0 ∉ C → 0 ∉ D → 1 ∉ D → ∀ f : ℝ → ℝ → ℝ, (∀ y ∈ D, A.image (f y)=B ∧ C ⊆ A.image (fun u => f y u-u) ∧ 0 ∉ A.image (fun u => f y u-u) ∧ D.erase y ⊆ A.image (fun u => f y u/u) ∧ y ∉ A.image (fun u => f y u/u)) → (∀ y ∈ D, 3 ≤ (A.filter fun u => y*u ∈ B).card) → ((∀ u ∈ A, ∀ v : ℝ, ∃ y ∈ D, f y u ≠ v) ∧ 18 ≤ (D.biUnion fun y => A.image fun u => (u,f y u)).card ∧ ∀ t : ℝ → ℝ, (∑ y ∈ D, t y)=0 → (∀ H : ℝ → ℝ, (∑ y ∈ D, t y*∑ u ∈ A, H (f y u/u))=0) → ∀ y ∈ D, t y=0) → (∃ r : Fin 6 ≃ ↥D, (∀ k : Fin 6, (A.filter fun u => f (r (k+2)) u=f (r k) u).card=1 ∧ (A.filter fun u => f (r (k+3)) u=f (r k) u).card=0) ∧ ∃ X : Fin 7 ≃ ↥A, ∃ P S : Fin 6 → Equiv.Perm (Fin 7), (∀ i, P 0 i=i ∧ S 0 i=i) ∧ (∀ k i, f (r k) (X i)=f (r 0) (X (P k i)) ∧ f (r k) (X i)-X i=f (r 0) (X (S k i))-X (S k i)) ∧ (∀ k i, P k i=i → S k i=i) ∧ (∀ k : Fin 6, ∃ a b c d : Fin 7, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ ∀ i, P (k+1) i=P k (if i=a then b else if i=b then a else if i=c then d else if i=d then c else i) ∧ S (k+1) i=S k (if i=a then c else if i=c then a else if i=b then d else if i=d then b else i))) → ∃ b rev : Bool, let L : Fin 6 → ℕ := if b then ![68727869504,558345764864,282574488338433,35321811566608,275415828480,2199056810112] else ![2199325245696,282025269396480,9079560863760,34364981760,137506095105,18691697803266]; let M : Fin 7 → ℕ := if b then ![35253091581952,137975824512,274886295553,282024732590336,1099545313282,2207613191172,1052688] else ![17592454479872,70506720018432,141012370456704,281483600331265,67109888,2199023781890,1048592]; ∃ X Y : Fin 7 → ℝ, ∃ R : Fin 6 → ℝ, ∃ J : ℝ → Fin 7, univ.image X=A ∧ univ.image Y=B ∧ univ.image R=D ∧ Set.InjOn J ↑C ∧ (∀ i j r, Y j=R r*X i → (L r).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val)=true) ∧ (∀ i j x, x ∈ C → Y j=X i+x → (M (J x)).testBit (if rev then 7*j.val+i.val else 7*i.val+j.val)=true) := by
  intro A B C D na nb nc nd za zb zc zd od f hf rich more hcomp
  let G : Grid ℝ :=
    ⟨A, B, C, D, id, na, nb, nc, nd, fun _ _ _ _ e => e,
     by simpa only [image_id] using za, zb, zc, od, zd⟩
  have data : G.ready f := by
    intro y hy
    obtain ⟨a, b, c, d, e⟩ := hf y hy
    exact ⟨⟨a, d, e, b⟩, c⟩
  obtain ⟨r, hcnt, X, P, S, h0, hrel, hown, hedge⟩ := hcomp
  have hinj0 : Set.InjOn (f (r 0).val) ↑G.A :=
    card_image_iff.mp (by rw [show G.A.image (f (r 0).val) = G.B from (data _ (r 0).property).1.1, G.nb, G.na])
  let T : Grid.Labelling G f (r 0).val := {
    row := X
    P := fun z => if hz : z ∈ G.D then P (r.symm ⟨z, hz⟩) else Equiv.refl _
    S := fun z => if hz : z ∈ G.D then S (r.symm ⟨z, hz⟩) else Equiv.refl _
    col := by
      intro z hz i
      have hzk : (r (r.symm ⟨z, hz⟩)).val = z := congrArg Subtype.val (r.apply_symm_apply ⟨z, hz⟩)
      simp only [hz, dif_pos]
      simpa [hzk] using (hrel (r.symm ⟨z, hz⟩) i).1.symm
    sym := by
      intro z hz i
      have hzk : (r (r.symm ⟨z, hz⟩)).val = z := congrArg Subtype.val (r.apply_symm_apply ⟨z, hz⟩)
      simp only [hz, dif_pos]
      change f (r 0).val (X (S (r.symm ⟨z, hz⟩) i)).val - (X (S (r.symm ⟨z, hz⟩) i)).val =
        f z (X i).val - (X i).val
      have hsym_eq := (hrel (r.symm ⟨z, hz⟩) i).2.symm
      rw [hzk] at hsym_eq
      exact hsym_eq
    own := by
      intro z hz i hfeq
      have hzk : (r (r.symm ⟨z, hz⟩)).val = z := congrArg Subtype.val (r.apply_symm_apply ⟨z, hz⟩)
      simp only [hz, dif_pos]
      have hp_eq : f (r 0).val (X (P (r.symm ⟨z, hz⟩) i)).val = f (r 0).val (X i).val := by
        rw [← (hrel (r.symm ⟨z, hz⟩) i).1, hzk]
        exact hfeq
      have hpi : P (r.symm ⟨z, hz⟩) i = i :=
        X.injective (Subtype.ext (hinj0 (X _).property (X i).property hp_eq))
      exact hown (r.symm ⟨z, hz⟩) i hpi
    inj := hinj0
  }
  have mkE : ∀ k : Fin 6, (T.system r).Edge k (k + 1) := by
    intro k
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hps⟩ := hedge k
    refine ⟨a, b, c, d, ⟨hab, hac, had, hbc, hbd, hcd⟩, fun i => ?_⟩
    change T.P (r (k + 1)).val i = T.P (r k).val (AwaySemantic.swap4 a b c d i) ∧
      T.S (r (k + 1)).val i = T.S (r k).val (AwaySemantic.swap4 a c b d i)
    dsimp only [T, G]
    have h1 : (r (k + 1)).val ∈ D := (r (k + 1)).property
    have h2 : (r k).val ∈ D := (r k).property
    have hsk : r.symm ⟨(r (k + 1)).val, h1⟩ = k + 1 := by simp
    have hrk : r.symm ⟨(r k).val, h2⟩ = k := by simp
    rw [dif_pos h1, dif_pos h2, dif_pos h1, dif_pos h2, hsk, hrk]
    dsimp only [AwaySemantic.swap4]
    exact hps i
  have rev_eq : ∀ z w : ℝ, Grid.common G f z w = Grid.common G f w z := fun z w => by
    unfold Grid.common
    exact congrArg Finset.card (filter_congr fun _ _ => eq_comm)
  have hcirc : T.Circuit r := {
    root := rfl
    e01 := mkE 0
    e12 := mkE 1
    e23 := mkE 2
    e34 := mkE 3
    e45 := mkE 4
    e50 := mkE 5
    s20 := (hcnt 0).1
    s31 := (hcnt 1).1
    s40 := by rw [rev_eq]; exact (hcnt 4).1
    s42 := (hcnt 2).1
    s51 := by rw [rev_eq]; exact (hcnt 5).1
    s53 := (hcnt 3).1
    d30 := (hcnt 0).2
    d41 := (hcnt 1).2
    d52 := (hcnt 2).2
  }
  have hclass := AwayIndependent.classified (g := G) rfl data
    (Grid.shaped_of_hex T (r 0).property r (T.circuit_hex r hcirc))
  rcases hclass with hraw | href
  · obtain ⟨b, q⟩ := Cubic.raw_pattern na nb hraw
    exact ⟨b, false, q⟩
  · obtain ⟨b, q⟩ := Cubic.transpose_pattern na nb zd href
    exact ⟨b, true, q⟩

end AwayLocalH2bAdapter
-- === END AwayLocalH2bAdapter.lean ===

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  AwayLocalH2bAdapter.away_R2_Local_H2
