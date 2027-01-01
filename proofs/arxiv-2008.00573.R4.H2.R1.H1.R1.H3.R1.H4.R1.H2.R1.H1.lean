import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-!
# Uniform pentagons with both bivalent and trivalent vertices

A sphere handles three or more twos, two twos with at least five
threes, or one two with at least twelve threes. There are just thirteen
remaining degree inventories when the largest vertex degree is at
least six. A loop incident twice to the same face forces oddness in
each explicit witness. Relabeling the marked incidence is free on
the pentagon side.

The compact link verifier is adapted from gp4 on the finite strict
step of #404807, the one-loop test from gp4 and the marking argument
from gp10. Uses the ancestor's insertion developed by gp4 and gp11,
based on xa1's #400782, and the flag methods of r3 in #397520
following Cameron and Lyons.
-/
namespace OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1
open Finset Equiv Equiv.Perm OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)

abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def O {V F : Type} (L : List (Rect V F)) : Prop :=
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P (x y : ℕ) (I J : Multiset ℕ) : Prop :=
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List (Rect V F)) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧ W L C ∧ O L



/-- The lower bound k applies to the unmarked entries. Use 2 in the
minimum-two induction and 1 when there are also leaves. -/
def IH (k n : ℕ) : Prop :=
  ∀ (x y : ℕ) (I J : Multiset ℕ), I.card + J.card < n →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J


def T (a b x y : ℕ) (A B : Multiset ℕ) : Prop := ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C

def field (N k : ℕ) : ℕ := N / 32^k % 32
abbrev Axis := ℕ → Bool → ℕ
def here (X : Axis) (i : ℕ) : ℕ := X (i/4) (i/2%2 == 1)
def other (X : Axis) (i : ℕ) : ℕ := X (i/4) (!(i/2%2 == 1))
def src (Y : Axis) (i : ℕ) : ℕ := Y (i/4) (i%2 == 1)
def dst (Y : Axis) (i : ℕ) : ℕ := Y (i/4) (!(i%2 == 1))
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, c => c%256 :: bytes n (c/256)
def cuts : List ℕ → ℕ → List (List ℕ)
  | [], _ => []
  | d::D, c => bytes d c :: cuts D (c/256^d)
def path (X Y : Axis) (r finish : ℕ) : ℕ → List ℕ → Bool
  | a, [] => a == finish
  | a, i::I => here X i == r && src Y i == a && path X Y r finish (dst Y i) I
def ringOK (X Y : Axis) (r : ℕ) (I : List ℕ) : Bool :=
  path X Y r (src Y (I.headD 0)) (src Y (I.headD 0)) I
def value (s : List ℕ) : ℕ := (s.map (fun a => 128^a)).sum
def darts (e : ℕ) : List ℕ := (List.range e).flatMap fun i => [2*i,2*i+1]
def turn (X Y : Axis) (e : ℕ) (S : List (List ℕ)) : Bool :=
  let l := S.flatten.map (·/2)
  l.length < 128 && (2*e < 128) && value l == value (darts e) &&
  S.zipIdx.all (fun p => ringOK X Y p.2 p.1)
def front (X Y : Axis) (ranks : ℕ) (S : List (List ℕ)) : Bool :=
  S.zipIdx.all fun p =>
    ((1 < p.2) || p.1.any (fun i => src Y i == p.2)) &&
    (p.2 == 0 || p.1.any (fun i => field ranks (other X i) < field ranks p.2))
def axis (N b : ℕ) : Axis := fun k u => field N (4*k+b+if u then 1 else 0)
def check (D F : List ℕ) (N r a b : ℕ) : Bool :=
  let e := D.length+F.length
  let S := cuts D a
  let X := axis N 0
  let Y := axis N 2
  turn X Y e S && front X Y r S && turn Y X e (cuts F b)

theorem splitZero (l : List ℕ) : ∃ k, ∃ r : List ℕ, l.Perm (List.replicate k 0 ++ r.map Nat.succ) := by
  induction l with
  | nil => exact ⟨0,[],List.Perm.refl _⟩
  | cons a l ih =>
    obtain ⟨k,r,h⟩ := ih
    cases a with
    | zero => exact ⟨k+1,r,by rw [List.replicate_succ,List.cons_append]; exact h.cons _⟩
    | succ a =>
      refine ⟨k,a::r,?_⟩
      rw [List.map_cons]
      exact (h.cons _).trans (List.perm_middle.symm)

theorem value_split (l : List ℕ) (k : ℕ) (r : List ℕ)
    (h : l.Perm (List.replicate k 0 ++ r.map Nat.succ)) :
    value l = k + 128 * value r := by
  have hu : value (r.map Nat.succ) = 128 * value r := by
    clear h
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [value,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih, pow_succ]
      ring
  unfold value at hu ⊢
  rw [(h.map _).sum_eq,List.map_append,List.sum_append,hu]
  simp

theorem value_perm_aux (v : ℕ) (l s : List ℕ) (hl : l.length < 128) (hs : s.length < 128)
    (h1 : value l = v) (h2 : value s = v) : l.Perm s := by
  induction v using Nat.strong_induction_on generalizing l s with
  | h v ih =>
    by_cases hv : v = 0
    · have hn (a : List ℕ) (he : value a = v) : a = [] := by
        cases a with
        | nil => rfl
        | cons b a =>
          simp only [value,List.map_cons,List.sum_cons,hv] at he
          have hp : 0 < 128^b := by positivity
          omega
      rw [hn l h1,hn s h2]
    obtain ⟨k,a,ha⟩ := splitZero l
    obtain ⟨j,b,hb⟩ := splitZero s
    have ea := value_split l k a ha
    have eb := value_split s j b hb
    have la := ha.length_eq
    have lb := hb.length_eq
    simp only [List.length_append,List.length_replicate,List.length_map] at la lb
    have eq : k=j := by omega
    subst j
    have p := ih (value a) (by omega) a b (by omega) (by omega) rfl (by omega)
    exact ha.trans ((List.Perm.append_left _ (p.map _)).trans hb.symm)

theorem turn_elim {X Y : Axis} {e : ℕ} {S : List (List ℕ)} (h : turn X Y e S) :
    (S.flatten.map (·/2)).Perm (darts e) ∧
      ∀ I r, (I,r) ∈ S.zipIdx → ringOK X Y r I := by
  simp only [turn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  refine ⟨value_perm_aux _ _ _ h.1.1.1 ?_ h.1.2 rfl,fun I r hp => h.2 (I,r) hp⟩
  simpa [darts,List.length_flatMap,mul_comm] using h.1.1.2

theorem bytes_len (d c : ℕ) : (bytes d c).length = d := by
  induction d generalizing c <;> simp [bytes, *]

theorem cut_lengths (D : List ℕ) (a : ℕ) : (cuts D a).map List.length = D := by
  induction D generalizing a <;> simp [cuts,bytes_len, *]

theorem path_here {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) :
    ∀ t ∈ I, here X t = r := by
  induction I generalizing a with
  | nil => simp
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    exact List.forall_mem_cons.mpr ⟨h.1.1,ih h.2⟩

theorem path_sum {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) (f : ℕ → ℕ) :
    (I.map (f ∘ src Y)).sum + f b = (I.map (f ∘ dst Y)).sum + f a := by
  induction I generalizing a with
  | nil => simp [path] at h; simp [h]
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    have he := ih h.2
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,h.1.2]
    omega

theorem path_color {X Y : Axis} {r b a : ℕ} {I : List ℕ} (h : path X Y r b a I) (z : ℕ → Bool)
    (hz : ∀ t ∈ I, z (src Y t) = z (dst Y t)) :
    ∀ t ∈ I, z (src Y t) = z a ∧ z (dst Y t) = z a := by
  induction I generalizing a with
  | nil => simp
  | cons t I ih =>
    simp only [path,Bool.and_eq_true,beq_iff_eq] at h
    rw [List.forall_mem_cons] at hz ⊢
    have eq := hz.1.symm.trans (congrArg z h.1.2)
    exact ⟨⟨congrArg z h.1.2,eq⟩,by rw [← eq]; exact ih h.2 hz.2⟩

section
variable {X Y : Axis} {e : ℕ} {S : List (List ℕ)}
def useEnd (X : Axis) (d : ℕ) := X (d/2) (d%2 == 1)
theorem end_here (X : Axis) (i : ℕ) : here X i = useEnd X (i/2) := by
  unfold here useEnd
  rw [Nat.div_div_eq_div_mul]
theorem use0 (X : Axis) (i : ℕ) : useEnd X (2*i) = X i false := by
  unfold useEnd
  rw [show 2*i/2=i by omega,show 2*i%2=0 by omega]
  rfl
theorem use1 (X : Axis) (i : ℕ) : useEnd X (2*i+1) = X i true := by
  unfold useEnd
  rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  rfl

theorem inTurn (h : turn X Y e S) (i) (hi : i ∈ S.flatten) : i/4 < e := by
  have hh := (turn_elim h).1.mem_iff.mp (List.mem_map_of_mem (f:=fun x => x/2) hi)
  simp only [darts,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hh
  obtain ⟨k,hk,hk'⟩ := hh
  omega

theorem atIndex (h : turn X Y e S) (k : ℕ) (hk : k < e) (b : Bool) :
    ∃ i ∈ S.flatten, i/4 = k ∧ here X i = X k b := by
  have hd : 2*k + (if b then 1 else 0) ∈ darts e := by
    apply List.mem_flatMap.mpr
    exact ⟨k,List.mem_range.mpr hk,by cases b <;> simp⟩
  obtain ⟨i,hi,he⟩ := List.mem_map.mp ((turn_elim h).1.mem_iff.mpr hd)
  refine ⟨i,hi,?_,?_⟩
  · cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega
  rw [end_here,he]
  cases b <;> simp [use0,use1]

theorem segment (h : turn X Y e S) (i) (hi : i ∈ S.flatten) :
    ∃ I, (I,here X i) ∈ S.zipIdx ∧ i ∈ I := by
  obtain ⟨I,hI,hi⟩ := List.mem_flatten.mp hi
  rw [← List.zipIdx_map_fst 0 S] at hI
  obtain ⟨⟨J,k⟩,hj,rfl⟩ := List.mem_map.mp hI
  have he := path_here ((turn_elim h).2 J k hj) i hi
  exact ⟨J,he.symm ▸ hj,hi⟩

theorem bounded (h : turn X Y e S) (k : ℕ) (hk : k < e) (b : Bool) :
    X k b < S.length := by
  obtain ⟨i,hi,_,he⟩ := atIndex h k hk b
  obtain ⟨I,hI,_⟩ := segment h i hi
  simpa [he] using (List.mem_zipIdx hI).2.1

theorem sums (h : turn X Y e S) (f : ℕ → ℕ → ℕ) :
    ((List.range e).map (fun k => f k (X k false) + f k (X k true))).sum =
    (S.flatten.map (fun i => f (i/4) (here X i))).sum := by
  let g := fun i => f (i/2) (useEnd X i)
  have hp := ((turn_elim h).1.map g).sum_eq
  rw [List.map_map] at hp
  have he : (fun i => f (i/4) (here X i)) = (g ∘ (fun i => i/2)) := by
    funext i
    simp only [Function.comp_apply,g,Nat.div_div_eq_div_mul,end_here]
  rw [he,hp]
  unfold darts
  generalize List.range e = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_nil,List.sum_nil,add_zero,ih]
    simp [g,use0,use1,show 2*a/2 = a by omega,show (2*a+1)/2 = a by omega]
end

section
variable {X Y : Axis} {e : ℕ} {S : List (List ℕ)}
theorem even_aux (k : ℕ) (hr : ∀ I r, (I,r) ∈ S.zipIdx k → ringOK X Y r I)
    (f g : ℕ → ℕ) :
    Even (S.flatten.map fun i => f (here X i) * (g (src Y i) + g (dst Y i))).sum := by
  induction S generalizing k with
  | nil => exact ⟨0,rfl⟩
  | cons I S ih =>
    simp only [List.zipIdx_cons,List.mem_cons] at hr
    have hc := hr I k (.inl rfl)
    have hw := path_sum hc g
    have eq : (I.map (g ∘ src Y)).sum = (I.map (g ∘ dst Y)).sum := by omega
    rw [List.flatten_cons,List.map_append,List.sum_append]
    refine Even.add ?_ (ih (k+1) (fun J r h => hr J r (.inr h)))
    have em : (I.map fun i => f (here X i) * (g (src Y i) + g (dst Y i))) =
        I.map fun i => f k * ((g ∘ src Y) i + (g ∘ dst Y) i) := by
      exact List.map_congr_left fun i hi => by simp [path_here hc i hi]
    rw [em,List.sum_map_mul_left,List.sum_map_add,eq,mul_add]
    exact ⟨_,rfl⟩

theorem even_edges (h : turn X Y e S) (f g : ℕ → ℕ) :
    Even ((List.range e).map fun k =>
      (f (X k false) + f (X k true)) * (g (Y k false) + g (Y k true))).sum := by
  have hs := sums h (fun k i => f i * (g (Y k false) + g (Y k true)))
  simp only [← add_mul] at hs
  rw [hs]
  have he : (fun i => g (Y (i/4) false) + g (Y (i/4) true)) =
      fun i => g (src Y i) + g (dst Y i) := by
    funext i
    unfold src dst
    cases (i%2 == 1) <;> simp [add_comm]
  have hf := congrArg (fun u : ℕ → ℕ => (S.flatten.map fun i => f (here X i) * u i).sum) he
  exact hf.symm ▸ even_aux 0 (turn_elim h).2 f g

def Inc (X Y : Axis) (e r s : ℕ) := ∃ k < e, ∃ b c, X k b = r ∧ Y k c = s
theorem link (h : turn X Y e S) (z : ℕ → ℕ → Bool)
    (hz : ∀ k < e, ∀ b, z (X k b) (Y k false) = z (X k b) (Y k true))
    {r s t} (hs : Inc X Y e r s) (ht : Inc X Y e r t) : z r s = z r t := by
  have hp (s : ℕ) (hs : Inc X Y e r s) :
      ∃ I, (I,r) ∈ S.zipIdx ∧ z r s = z r (src Y (I.headD 0)) := by
    obtain ⟨k,hk,b,c,hb,hc⟩ := hs
    obtain ⟨i,hi,eq,hi'⟩ := atIndex h k hk b
    obtain ⟨I,hI,hii⟩ := segment h i hi
    rw [hi',hb] at hI
    have hr := (turn_elim h).2 I r hI
    have hc' : ∀ j ∈ I, z r (src Y j) = z r (dst Y j) := by
      intro j hj
      have hj' := inTurn h j (List.mem_flatten.mpr ⟨I,by
        rw [← List.zipIdx_map_fst 0 S]
        exact List.mem_map.mpr ⟨(I,r),hI,rfl⟩,hj⟩)
      have he := hz _ hj' (j/2%2 == 1)
      change z (here X j) _ = z (here X j) _ at he
      rw [path_here hr j hj] at he
      unfold src dst
      cases (j%2 == 1)
      · exact he
      exact he.symm
    refine ⟨I,hI,?_⟩
    obtain ⟨a,d⟩ := path_color hr (z r) hc' i hii
    unfold src at a
    unfold dst at d
    rw [eq] at a d
    rw [← hc]
    cases c <;> cases he : (i%2 == 1) <;> simp only [he,Bool.not_true,Bool.not_false] at a d <;>
      first | exact a | exact d
  obtain ⟨I,hI,hi⟩ := hp s hs
  obtain ⟨J,hJ,hj⟩ := hp t ht
  rw [List.mem_zipIdx_iff_getElem?] at hI hJ
  have : I = J := Option.some.inj (hI.symm.trans hJ)
  exact hi.trans (this.symm ▸ hj.symm)
end

section
variable {X Y : Axis} {e ranks : ℕ} {S : List (List ℕ)}
theorem front_spec (h : turn X Y e S) (hf : front X Y ranks S) (r : ℕ) (hr : r < S.length) :
    (r ≤ 1 → Inc X Y e r r) ∧ (r ≠ 0 →
      ∃ k < e, ∃ b, X k b = r ∧ field ranks (X k (!b)) < field ranks r) := by
  have hm : (S[r],r) ∈ S.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hr)
  have hc := (turn_elim h).2 _ _ hm
  have ha := List.all_eq_true.mp hf (S[r],r) hm
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ha
  constructor
  · intro hl
    obtain ⟨i,hi,hu⟩ := ha.1.resolve_left (by omega)
    have hi' := inTurn h i (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,hi⟩)
    exact ⟨_,hi',(i/2%2 == 1),(i%2 == 1),path_here hc i hi,hu⟩
  intro hl
  obtain ⟨i,hi,hu⟩ := ha.2.resolve_left hl
  have hi' := inTurn h i (List.mem_flatten.mpr ⟨_,List.getElem_mem hr,hi⟩)
  exact ⟨_,hi',(i/2%2 == 1),path_here hc i hi,hu⟩

theorem whole (h : turn X Y e S) (hf : front X Y ranks S) (z : ℕ → ℕ → Bool)
    (hz : ∀ k < e, ∀ b c, z (X k b) (Y k c) = z (X k false) (Y k false))
    {r s} (hs : Inc X Y e r s) : z r s = z 0 0 := by
  have row {r s t} (a : Inc X Y e r s) (b : Inc X Y e r t) := link h z (fun k hk b => (hz k hk b false).trans (hz k hk b true).symm) a b
  generalize hv : field ranks r = v
  induction v using Nat.strong_induction_on generalizing r s with
  | h v ih =>
    have hr : r < S.length := by
      obtain ⟨k,hk,b,_,rfl,_⟩ := hs
      exact bounded h k hk b
    obtain ⟨root,step⟩ := front_spec h hf r hr
    by_cases h0 : r = 0
    · subst r
      exact row hs (root (by decide))
    obtain ⟨k,hk,b,he,hlt⟩ := step h0
    have nxt : Inc X Y e (X k (!b)) (Y k false) := ⟨k,hk,!b,false,rfl,rfl⟩
    exact (row hs (show Inc X Y e r (Y k false) from ⟨k,hk,b,false,he,rfl⟩)).trans
      ((by rw [← he]; exact (hz k hk b false).trans (hz k hk (!b) false).symm :
        z r (Y k false) = z (X k (!b)) (Y k false)).trans
          (ih _ (hlt.trans_eq hv) nxt rfl))
end

def cnt (X : Axis) (e r : ℕ) : ℕ := ((List.range e).map fun k =>
  (if X k false = r then 1 else 0) + (if X k true = r then 1 else 0)).sum

theorem cnt_segments {X Y : Axis} {S : List (List ℕ)} (k r : ℕ)
    (hr : ∀ I j, (I,j) ∈ S.zipIdx k → ringOK X Y j I) :
    (S.flatten.map fun i => if here X i = r then 1 else 0).sum =
    (S.zipIdx k |>.map fun p => if p.2 = r then p.1.length else 0).sum := by
  induction S generalizing k with
  | nil => rfl
  | cons I S ih =>
    simp only [List.zipIdx_cons,List.mem_cons] at hr
    have hc := hr I k (.inl rfl)
    rw [List.flatten_cons,List.map_append,List.sum_append,List.zipIdx_cons,List.map_cons,
      List.sum_cons,ih (k+1) (fun J j hj => hr J j (.inr hj))]
    have he : (I.map fun i => if here X i = r then 1 else 0) =
        I.map fun _ => if k = r then (1 : ℕ) else 0 := by
      exact List.map_congr_left fun i hi => by simp [path_here hc i hi]
    rw [he]
    by_cases hk : k = r <;> simp [hk]

theorem sum_segments (S : List (List ℕ)) (k r : ℕ) :
    (S.zipIdx k |>.map fun p => if p.2 = r then p.1.length else 0).sum =
    if k ≤ r then (S.map List.length)[r-k]?.getD 0 else 0 := by
  induction S generalizing k with
  | nil => simp
  | cons I S ih =>
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih]
    rcases lt_trichotomy r k with h|h|h
    · simp [show k ≠ r by omega,show ¬ k+1 ≤ r by omega,show ¬ k ≤ r by omega]
    · subst k; simp
    rw [if_pos (show k+1 ≤ r by omega),if_pos (show k ≤ r by omega)]
    simp only [if_neg (show k ≠ r by omega),zero_add,List.map_cons]
    rw [show r-k = (r-(k+1))+1 by omega,List.getElem?_cons_succ]

theorem cnt_cuts {X Y : Axis} {D : List ℕ} {e a : ℕ} (h : turn X Y e (cuts D a)) (r : ℕ) :
    cnt X e r = D[r]?.getD 0 := by
  unfold cnt
  rw [sums h (fun _ i => if i=r then 1 else 0), cnt_segments 0 r (turn_elim h).2,sum_segments]
  simp [cut_lengths]

def idx {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val+1
def label (n i : ℕ) : Option (Fin n) :=
  if h : i-1 < n ∧ i ≠ 0 then some ⟨i-1,h.1⟩ else none

theorem idx_label {n i : ℕ} (h : i < n+1) : idx (label n i) = i := by
  cases i with
  | zero => simp [label,idx]
  | succ i => simp [label,idx,show i<n by omega]

theorem label_idx {n : ℕ} (i : Option (Fin n)) : label n (idx i) = i := by
  cases i <;> simp [idx,label]

theorem range_bound {X Y : Axis} {e n a : ℕ} {D : List ℕ}
    (h : turn X Y e (cuts D a)) (hd : D.length=n+1) (k : ℕ) (hk : k < e) (b : Bool) :
    idx (label n (X k b)) = X k b := by
  apply idx_label
  have he := congrArg List.length (cut_lengths D a)
  rw [List.length_map,hd] at he
  exact he ▸ bounded h k hk b

theorem multiset_ofFn {n : ℕ} (f : Fin n → ℕ) :
    Finset.univ.val.map f = (List.ofFn f : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.ofFn_eq_map,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  rfl

theorem degree_bag {n : ℕ} {D : List ℕ} {a : ℕ} (hd : D.length=n)
    (f : Option (Fin n) → ℕ) (he : ∀ i, f i = (a::D)[idx i]?.getD 0) :
    f none = a ∧ Finset.univ.val.map (f ∘ some) = (D : Multiset ℕ) := by
  subst n
  constructor
  · simp [he,idx]
  rw [multiset_ofFn]
  have hf : f ∘ some = D.get := by
    funext i
    simp [he,idx,List.get_eq_getElem]
  rw [hf,List.ofFn_get]

theorem count_label {X Y : Axis} {e n a : ℕ} {D : List ℕ}
    (h : turn X Y e (cuts D a)) (hd : D.length=n+1) (r : Option (Fin n)) :
    ((List.range e).map fun k =>
      (if label n (X k false) = r then 1 else 0) + (if label n (X k true) = r then 1 else 0)).sum =
      D[idx r]?.getD 0 := by
  rw [← cnt_cuts h]
  unfold cnt
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have he (b) : label n (X k b) = r ↔ X k b = idx r := by
    constructor
    · intro eq
      exact (range_bound h hd k (List.mem_range.mp hk) b).symm.trans (congrArg idx eq)
    intro eq
    rw [eq,label_idx]
  simp only [he]
theorem boolChain {a b c : Bool} (h : b ≠ a) (g : c ≠ b) : a=c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem exSingle {V F : Type} (L : List (Rect V F)) (i : Fin L.length)
    (h : ((L.get i).1 false,(L.get i).2 false) = ((L.get i).1 true,(L.get i).2 true)) :
    O L := by
  let p := (i,false,false)
  let q := (i,true,true)
  refine ⟨Equiv.swap p q,Equiv.swap_apply_self _ _,?_,?_⟩
  · intro a
    by_cases hp : a = p
    · subst a; rw [Equiv.swap_apply_left]; exact h.symm
    by_cases hq : a = q
    · subst a; rw [Equiv.swap_apply_right]; exact h
    rw [Equiv.swap_apply_of_ne_of_ne hp hq]
  rintro ⟨s,hs,ht,hb⟩
  have he := hb p (by simp [p,q])
  rw [Equiv.swap_apply_left] at he
  exact he (boolChain (hs i false false) (ht i false true)).symm

set_option maxHeartbeats 1200000 in
theorem build {X Y : Axis} {x y a b e u v ranks : ℕ} {A B : List ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : turn X Y e (cuts (a::x::A) u)) (hf : front X Y ranks (cuts (a::x::A) u))
    (g : turn Y X e (cuts (b::y::B) v)) : T a b x y A B := by
  let n := (x::A).length
  let m := (y::B).length
  let R := fun k => (label n ∘ X k, label m ∘ Y k)
  let L := (List.range e).map R
  let C := fun i : Option (Fin n) => fun j : Option (Fin m) => Inc X Y e (idx i) (idx j)
  let i : Option (Fin n) := some ⟨0,by simp [n]⟩
  let j : Option (Fin m) := some ⟨0,by simp [m]⟩
  let d := fun p => (L.map fun r => wt r.1 p).sum
  let t := fun q => (L.map fun r => wt r.2 q).sum
  have de (p) : d p = (a::x::A)[idx p]?.getD 0 := by
    simpa only [d,L,List.map_map,Function.comp_def,R,wt] using
      count_label h (n:=n) rfl p
  have te (q) : t q = (b::y::B)[idx q]?.getD 0 := by
    simpa only [t,L,List.map_map,Function.comp_def,R,wt] using
      count_label g (n:=m) rfl q
  obtain ⟨da,dA⟩ := degree_bag (D:=x::A) rfl d de
  obtain ⟨tb,tB⟩ := degree_bag (D:=y::B) rfl t te
  have mr (r) (hr : r ≤ 1) := (front_spec h hf r (by
    have eq := congrArg List.length (cut_lengths (a::x::A) u)
    simp only [List.length_map,List.length_cons] at eq
    omega)).1 hr
  have hm (k) (hk : k < e) : R k ∈ L := List.mem_map_of_mem (List.mem_range.mpr hk)
  refine ⟨n,m,L,C,i,j,da,tb,?_,?_,?_,?_,mr 0 (by decide),mr 1 le_rfl,?_⟩
  · rw [if_neg hx]; exact dA
  · rw [if_neg hy]; exact tB
  · exact show d i = x ∧ x ≠ 0 from ⟨by rw [de]; rfl,hx⟩
  · exact show t j = y ∧ y ≠ 0 from ⟨by rw [te]; rfl,hy⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p q
    simpa only [L,List.map_map,Function.comp_def,R,wt] using
      even_edges h (fun r => if label n r = p then 1 else 0)
        (fun s => if label m s = q then 1 else 0)
  · intro r hr c d
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact ⟨k,List.mem_range.mp hk,c,d,(range_bound h rfl k (List.mem_range.mp hk) c).symm,
      (range_bound g rfl k (List.mem_range.mp hk) d).symm⟩
  · intro z hz p q r hq hr
    simpa only [label_idx] using link h (fun i j => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) hq hr
  · intro z hz p q r hq hr
    have tr {i j} (hi : C i j) : Inc Y X e (idx j) (idx i) := by
      obtain ⟨k,hk,u,w,hu,hw⟩ := hi
      exact ⟨k,hk,w,u,hw,hu⟩
    simpa only [label_idx] using link g (fun j i => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) (tr hq) (tr hr)
  intro z hz p q r s hq hr
  have hw {i j} (hi : C i j) : z i j = z (label n 0) (label m 0) := by
    simpa only [label_idx] using whole h hf (fun i j => z (label n i) (label m j))
      (fun k hk c d => hz _ (hm k hk) c d) hi
  exact (hw hq).trans (hw hr).symm


theorem optionBag {n : ℕ} (f : Option (Fin n) → ℕ) :
    univ.val.map f = f none ::ₘ univ.val.map (f ∘ some) := by
  have eq : (univ : Finset (Option (Fin n))).val =
      none ::ₘ (univ : Finset (Fin n)).val.map some := by rfl
  rw [eq,Multiset.map_cons,Multiset.map_map]

set_option maxHeartbeats 1200000 in
theorem large {X Y : Axis} {x y a b e u v ranks : ℕ} {A B : List ℕ}
    (k : ℕ) (hk : k < e) (lk : X k false = X k true ∧ Y k false = Y k true)
    (h : turn X Y e (cuts (a::x::A) u)) (hf : front X Y ranks (cuts (a::x::A) u))
    (g : turn Y X e (cuts (b::y::B) v)) : P x y (a ::ₘ (A : Multiset ℕ)) (b ::ₘ (B : Multiset ℕ)) := by
  let n := (x::A).length
  let m := (y::B).length
  let R := fun k => (label n ∘ X k, label m ∘ Y k)
  let L := (List.range e).map R
  let C := fun i : Option (Fin n) => fun j : Option (Fin m) => Inc X Y e (idx i) (idx j)
  let i : Option (Fin n) := some ⟨0,by simp [n]⟩
  let j : Option (Fin m) := some ⟨0,by simp [m]⟩
  let d := fun p => (L.map fun r => wt r.1 p).sum
  let t := fun q => (L.map fun r => wt r.2 q).sum
  have de (p) : d p = (a::x::A)[idx p]?.getD 0 := by
    simpa only [d,L,List.map_map,Function.comp_def,R,wt] using
      count_label h (n:=n) rfl p
  have te (q) : t q = (b::y::B)[idx q]?.getD 0 := by
    simpa only [t,L,List.map_map,Function.comp_def,R,wt] using
      count_label g (n:=m) rfl q
  obtain ⟨da,dA⟩ := degree_bag (D:=x::A) rfl d de
  obtain ⟨tb,tB⟩ := degree_bag (D:=y::B) rfl t te
  have mr (r) (hr : r ≤ 1) := (front_spec h hf r (by
    have eq := congrArg List.length (cut_lengths (a::x::A) u)
    simp only [List.length_map,List.length_cons] at eq
    omega)).1 hr
  have hm (k) (hk : k < e) : R k ∈ L := List.mem_map_of_mem (List.mem_range.mpr hk)
  refine ⟨Option (Fin n),Option (Fin m),inferInstance,inferInstance,inferInstance,inferInstance,
    L,C,i,j,?_,?_,?_,?_,mr 1 le_rfl,?_,?_⟩
  · change univ.val.map d = _
    rw [optionBag,da,dA]
    exact Multiset.cons_swap a x (A : Multiset ℕ)
  · change univ.val.map t = _
    rw [optionBag,tb,tB]
    exact Multiset.cons_swap b y (B : Multiset ℕ)
  · change d i = x
    rw [de]; rfl
  · change t j = y
    rw [te]; rfl
  case refine_6 =>
    exact exSingle L ⟨k,by simpa [L] using hk⟩ (by simp [L,R,lk.1,lk.2])
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p q
    simpa only [L,List.map_map,Function.comp_def,R,wt] using
      even_edges h (fun r => if label n r = p then 1 else 0)
        (fun s => if label m s = q then 1 else 0)
  · intro r hr c d
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact ⟨k,List.mem_range.mp hk,c,d,(range_bound h rfl k (List.mem_range.mp hk) c).symm,
      (range_bound g rfl k (List.mem_range.mp hk) d).symm⟩
  · intro z hz p q r hq hr
    simpa only [label_idx] using link h (fun i j => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) hq hr
  · intro z hz p q r hq hr
    have tr {i j} (hi : C i j) : Inc Y X e (idx j) (idx i) := by
      obtain ⟨k,hk,u,w,hu,hw⟩ := hi
      exact ⟨k,hk,w,u,hw,hu⟩
    simpa only [label_idx] using link g (fun j i => z (label n i) (label m j))
      (fun k hk c => hz _ (hm k hk) c) (tr hq) (tr hr)
  intro z hz p q r s hq hr
  have hw {i j} (hi : C i j) : z i j = z (label n 0) (label m 0) := by
    simpa only [label_idx] using whole h hf (fun i j => z (label n i) (label m j))
      (fun k hk c d => hz _ (hm k hk) c d) hi
  exact (hw hq).trans (hw hr).symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base0 : P 2 5 (↑([3, 3, 3, 3, 6] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 155513150512348529124865794751223551010485744254128675095713 0) (Y:=axis 155513150512348529124865794751223551010485744254128675095713 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 6]) (B:=[5, 5])
    (e:=10) (u:=114941188059409305278922086978234450520910665220) (v:=217658501072246767441083827085764667192661580034) (ranks:=34669632)
    3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base1 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 4, 6] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 258870353084327297713003221398462632039390373311002418688146291407496598394483230669538344 0) (Y:=axis 258870353084327297713003221398462632039390373311002418688146291407496598394483230669538344 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 4, 6]) (B:=[5, 5, 5, 5])
    (e:=15) (u:=152381947480278449837792757320734241505656878269550423704399346618016784) (v:=215359758027543849215975489294098664525533189050102211881376224150557442) (ranks:=1203734906912)
    5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base2 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 7] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 63667393114702794157398996926351623246863958555674735202499167561438056286768371865848072 0) (Y:=axis 63667393114702794157398996926351623246863958555674735202499167561438056286768371865848072 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 7]) (B:=[5, 5, 5, 5])
    (e:=15) (u:=90831748313665962403097864076588763871121779913230776255409534368037640) (v:=283702700384193098103385200684972639750767865953425882118703493991113732) (ranks:=1136054569024)
    4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base3 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 6] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 172293059879874472409491238531873344385215656257403512253910823083147299202520352199969182383746884651086978582393652259 0) (Y:=axis 172293059879874472409491238531873344385215656257403512253910823083147299202520352199969182383746884651086978582393652259 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 4, 4, 6]) (B:=[5, 5, 5, 5, 5, 5])
    (e:=20) (u:=644004603764518207317391815690403077067191564468870620572315137380681453863301644537777753561350) (v:=452749482626545629064670279442703680234436477726131972328445444653433731085261752470746785463042) (ranks:=74418283151950912)
    9 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base4 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 7] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 341231777467451832153898358577982461696401013819023536009212333629098267747840588538196869429168120085092707712630884585 0) (Y:=axis 341231777467451832153898358577982461696401013819023536009212333629098267747840588538196869429168120085092707712630884585 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 4, 7]) (B:=[5, 5, 5, 5, 5, 5])
    (e:=20) (u:=484563147636430414176271642108602364551952508948908933716313372100943833986547342873949963560204) (v:=619627292735637298905982587629282261492311568997671192806955846221984908117213801777545842798604) (ranks:=38388454234589216)
    7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base5 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 6] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 88827138903029380836333470388990669176558076787083786151298084914341998932677647757826212089387388711577033239842294022 0) (Y:=axis 88827138903029380836333470388990669176558076787083786151298084914341998932677647757826212089387388711577033239842294022 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 5, 6]) (B:=[5, 5, 5, 5, 5, 5])
    (e:=20) (u:=451148615561268060862138564978452478455647564644014426186518324678347293990341778030701851847686) (v:=326486980062271356122148715947320153889782438047407037721256941119212538334598138035362643979268) (ranks:=73258367140860064)
    11 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base6 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 6] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 518204132190605840755386600355176167182854702784339538356346416889723870307322907077206994425560843933448475394460374276160359094431159663121178591461 0) (Y:=axis 518204132190605840755386600355176167182854702784339538356346416889723870307322907077206994425560843933448475394460374276160359094431159663121178591461 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 6]) (B:=[5, 5, 5, 5, 5, 5, 5, 5])
    (e:=25) (u:=980325171052401786396236385103656069613757041451533411162143302481155486781681970730750204962380965273810038415553871896) (v:=910274435574713376498970672416066444620621333927221428282498189727343014982729164764037606432303595067954446064068215040) (ranks:=2438502308709441570912)
    15 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base7 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 260390784434799028537909637768713250574508037802482327253640676983828067739840385056858808765060271643795028079367159808 0) (Y:=axis 260390784434799028537909637768713250574508037802482327253640676983828067739840385056858808765060271643795028079367159808 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 8]) (B:=[5, 5, 5, 5, 5, 5])
    (e:=20) (u:=526703696760936811842480073998688661166778085776012308140179515528285652874670786668712259879424) (v:=643870169286315890941139727105135951207958726691001110034975027180597713284371715483768058872320) (ranks:=38388454301699168)
    0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base8 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 7] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 743039370996929894205581439497650024554794620546262602910242829226873119483068437110911403344306680146260585981411912631408215379186542490001229284673 0) (Y:=axis 743039370996929894205581439497650024554794620546262602910242829226873119483068437110911403344306680146260585981411912631408215379186542490001229284673 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 7]) (B:=[5, 5, 5, 5, 5, 5, 5, 5])
    (e:=25) (u:=587098705329518870195481943350955323808492222216930497902591647690346763110388262903056990678271776302632308342314720004) (v:=567045086164801578013835750962063387011010856992365288398858747156845393542730788297194734415865824537315608168247398660) (ranks:=2401573882516004209760)
    17 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base9 : P 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 336974248830132880247734879554158291624772748133048497332575451782133539259856786405666269088108484032793104343921992173667619302470552123526625657134 0) (Y:=axis 336974248830132880247734879554158291624772748133048497332575451782133539259856786405666269088108484032793104343921992173667619302470552123526625657134 2)
    (a:=3) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 6]) (B:=[5, 5, 5, 5, 5, 5, 5, 5])
    (e:=25) (u:=415029355917230119764204509239060452487976477237271137015493047441886146844450725167671914610010076315423912926179440644) (v:=517599584569466002878539777694346043966095157020872968180021688265751781219694776579340320183442459728857980143368358400) (ranks:=1219865333907640649824)
    15 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base10 : P 2 5 (↑([2, 3, 3, 4, 6] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 105247200843364534752959537579174632189529051683582882415716 0) (Y:=axis 105247200843364534752959537579174632189529051683582882415716 2)
    (a:=2) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 4, 6]) (B:=[5, 5])
    (e:=10) (u:=172074823059393074033571284578635444924108251154) (v:=148972211993840704923124782837659988435928091140) (ranks:=35718208)
    6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base11 : P 2 5 (↑([2, 3, 3, 3, 7] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 1570956285051576366907602734797329947064308450696410236069 0) (Y:=axis 1570956285051576366907602734797329947064308450696410236069 2)
    (a:=2) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 7]) (B:=[5, 5])
    (e:=10) (u:=114784726196598998654158130286056535515793335830) (v:=200530570519307814250462915361556031700517332486) (ranks:=35719200)
    7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem base12 : P 2 5 (↑([2, 3, 3, 3, 3, 4, 4, 6] : List ℕ)) (↑([5, 5, 5, 5, 5] : List ℕ)) := by
  exact large (X:=axis 201367412680031931682121157778010277580577432987185762277541324943520759066674529308836929 0) (Y:=axis 201367412680031931682121157778010277580577432987185762277541324943520759066674529308836929 2)
    (a:=2) (b:=5) (x:=2) (y:=5) (A:=[3, 3, 3, 3, 4, 4, 6]) (B:=[5, 5, 5, 5])
    (e:=15) (u:=297504079028468044230351901719222408564383559391118897649720536760066310) (v:=325896474832076593128533569795735208460128525618845400222771141941993476) (ranks:=1170448911456)
    3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem sh0 : T 4 2 2 5 (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5, 5, 5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 351940096863113909858374176707668106172670726648730519987909366309595488222185457690267296355267974807219991286581546435316076 0) (Y:=axis 351940096863113909858374176707668106172670726648730519987909366309595488222185457690267296355267974807219991286581546435316076 2)
    (A:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (B:=[5, 5, 5, 5, 5, 5, 5])
    (e:=21) (u:=39503396733324253243252258323245476071177307898993796730335525036340589209505125518582410804166731788) (v:=17611840130732962262355564143303793985884902704363945501076404831797565398442536631648167708139464974) (ranks:=113059563619585426560)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem sh1 : T 3 2 2 5 (↑([2, 3, 3, 3, 3, 3] : List ℕ)) (↑([5, 5, 5] : List ℕ)) := by
  exact build (X:=axis 213922174291769282574015227433959872031949966721557280054698902724 0) (Y:=axis 213922174291769282574015227433959872031949966721557280054698902724 2)
    (A:=[2, 3, 3, 3, 3, 3]) (B:=[5, 5, 5])
    (e:=11) (u:=13138980005598510077291388348396961022155258289922332) (v:=8642105405113802691836687755071433799052941930275614) (ranks:=36575448160)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem sh2 : T 3 2 2 5 (↑([2, 2, 3] : List ℕ)) (↑([5] : List ℕ)) := by
  exact build (X:=axis 44177665626391188871287036205663233 0) (Y:=axis 44177665626391188871287036205663233 2)
    (A:=[2, 2, 3]) (B:=[5])
    (e:=6) (u:=4342480784736321476173301506) (v:=6210289843569750115029618180) (ranks:=1116192)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

variable {a b x y : ℕ} {I J K L : Multiset ℕ}

theorem remark (hp : P a 5 K L) (eq : a ::ₘ K = x ::ₘ I)
    (face : L = J) (pos : 0 < x) (allFive : ∀ b ∈ J, b = 5) : P x 5 I J := by
  subst L
  obtain ⟨V,F,fV,fF,dV,dF,E,C,i,j,ed,et,_,_,_,w,o⟩ := hp
  let d := fun u => (E.map fun r => wt r.1 u).sum
  let t := fun v => (E.map fun r => wt r.2 v).sum
  have vx : univ.val.map d = x ::ₘ I := ed.trans eq
  obtain ⟨u,_,hu⟩ := Multiset.mem_map.mp (show x ∈ univ.val.map d by rw [vx]; simp)
  have hit : ∃ r ∈ E, ∃ z, r.1 z = u := by
    by_contra h
    have zero : d u = 0 := by
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
      have hh (z) : r.1 z ≠ u := fun h' => h ⟨r,hr,z,h'⟩
      simp [wt,hh]
    omega
  obtain ⟨r,hr,z,hz⟩ := hit
  have hj : t (r.2 false) ∈ 5 ::ₘ J := by
    rw [← et]
    exact Multiset.mem_map.mpr ⟨r.2 false,Finset.mem_univ _,rfl⟩
  have ht := (Multiset.mem_cons.mp hj).elim id (allFive _)
  exact ⟨V,F,fV,fF,dV,dF,E,C,u,r.2 false,vx,et,hu,ht,hz ▸ w.2.1 r hr z false,w,o⟩

theorem peelLow (k : ℕ) (h : ∀ i ∈ I, k ≤ i) :
    ∃ K, I = Multiset.replicate (I.count k) k + K ∧ ∀ j ∈ K, k+1 ≤ j := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons i M ih =>
    have a := h _ (Multiset.mem_cons_self i M)
    obtain ⟨K,hK,u⟩ := ih (fun z hz => h _ (Multiset.mem_cons_of_mem hz))
    by_cases hi : i = k
    · subst i
      refine ⟨K,?_,u⟩
      simp only [Multiset.count_cons_self, Multiset.replicate_succ, Multiset.cons_add,hK.symm]
    refine ⟨i ::ₘ K,?_,?_⟩
    · rw [Multiset.count_cons_of_ne (Ne.symm hi),Multiset.add_cons,← hK]
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl|v
    · omega
    exact u _ v

theorem cheap (h : ∀ i ∈ I, 4 ≤ i) : 10*I.card ≤ 3*I.sum := by
  induction I using Multiset.induction_on with
  | empty => simp
  | @cons i M ih =>
    have a := h _ (Multiset.mem_cons_self i M)
    specialize ih (fun z hz => h _ (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.card_cons,Multiset.sum_cons]
    omega

theorem finishLow (h : ∀ i ∈ I, 4 ≤ i) (small : 3*I.sum ≤ 10*I.card + 7) :
    ∃ e f, I = Multiset.replicate e 4 + Multiset.replicate f 5 := by
  have high (v) (hv : v ∈ I) : v ≤ 5 := by
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hv
    have := cheap (I:=M) (fun z hz => h _ (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.card_cons,Multiset.sum_cons] at small
    omega
  obtain ⟨K,hK,u⟩ := peelLow 4 h
  refine ⟨I.count 4,K.card,?_⟩
  have z : K = Multiset.replicate K.card 5 := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl,fun v hv => Nat.le_antisymm (high v ?_) (u v hv)⟩
    rw [hK]
    exact Multiset.mem_add.mpr (.inr hv)
  exact hK.trans (congrArg _ z)

def left (c d e f h : ℕ) : Multiset ℕ :=
  h ::ₘ (Multiset.replicate c 2 + (Multiset.replicate d 3 +
    (Multiset.replicate e 4 + Multiset.replicate f 5)))

set_option maxHeartbeats 2500000 in
theorem resolveSmall (c d e f h n : ℕ) (high : 6 ≤ h) (pos : 1 ≤ d)
    (counts : c = 0 ∧ d ≤ 11 ∨ c = 1 ∧ d ≤ 4)
    (balance : 3*h+2*e+5*f=14+4*c+d)
    (lengths : 3*(n+1)=2*(2+c+d+e+f)) :
    P 2 5 (left c d e f h) (Multiset.replicate n 5) := by
  by_cases kh6 : h = 6
  · by_cases kc0 : c = 0
    · by_cases kf0 : f = 0
      · by_cases ke0 : e = 0
        · have eqh : h = 6 := by omega
          have eqc : c = 0 := by omega
          have eqf : f = 0 := by omega
          have eqe : e = 0 := by omega
          have eqd : d = 4 := by omega
          have eqn : n = 3 := by omega
          rw [eqh,eqc,eqf,eqe,eqd,eqn]
          convert base0 using 1 <;> decide
        by_cases ke1 : e = 1
        · have eqh : h = 6 := by omega
          have eqc : c = 0 := by omega
          have eqf : f = 0 := by omega
          have eqe : e = 1 := by omega
          have eqd : d = 6 := by omega
          have eqn : n = 5 := by omega
          rw [eqh,eqc,eqf,eqe,eqd,eqn]
          convert base1 using 1 <;> decide
        by_cases ke2 : e = 2
        · have eqh : h = 6 := by omega
          have eqc : c = 0 := by omega
          have eqf : f = 0 := by omega
          have eqe : e = 2 := by omega
          have eqd : d = 8 := by omega
          have eqn : n = 7 := by omega
          rw [eqh,eqc,eqf,eqe,eqd,eqn]
          convert base3 using 1 <;> decide
        have eqh : h = 6 := by omega
        have eqc : c = 0 := by omega
        have eqf : f = 0 := by omega
        have eqe : e = 3 := by omega
        have eqd : d = 10 := by omega
        have eqn : n = 9 := by omega
        rw [eqh,eqc,eqf,eqe,eqd,eqn]
        convert base6 using 1 <;> decide
      by_cases ke0 : e = 0
      · have eqh : h = 6 := by omega
        have eqc : c = 0 := by omega
        have eqf : f = 1 := by omega
        have eqe : e = 0 := by omega
        have eqd : d = 9 := by omega
        have eqn : n = 7 := by omega
        rw [eqh,eqc,eqf,eqe,eqd,eqn]
        convert base5 using 1 <;> decide
      have eqh : h = 6 := by omega
      have eqc : c = 0 := by omega
      have eqf : f = 1 := by omega
      have eqe : e = 1 := by omega
      have eqd : d = 11 := by omega
      have eqn : n = 9 := by omega
      rw [eqh,eqc,eqf,eqe,eqd,eqn]
      convert base9 using 1 <;> decide
    by_cases ke1 : e = 1
    · have eqh : h = 6 := by omega
      have eqc : c = 1 := by omega
      have eqf : f = 0 := by omega
      have eqe : e = 1 := by omega
      have eqd : d = 2 := by omega
      have eqn : n = 3 := by omega
      rw [eqh,eqc,eqf,eqe,eqd,eqn]
      convert base10 using 1 <;> decide
    have eqh : h = 6 := by omega
    have eqc : c = 1 := by omega
    have eqf : f = 0 := by omega
    have eqe : e = 2 := by omega
    have eqd : d = 4 := by omega
    have eqn : n = 5 := by omega
    rw [eqh,eqc,eqf,eqe,eqd,eqn]
    convert base12 using 1 <;> decide
  by_cases kh7 : h = 7
  · by_cases kc0 : c = 0
    · by_cases ke0 : e = 0
      · have eqh : h = 7 := by omega
        have eqc : c = 0 := by omega
        have eqf : f = 0 := by omega
        have eqe : e = 0 := by omega
        have eqd : d = 7 := by omega
        have eqn : n = 5 := by omega
        rw [eqh,eqc,eqf,eqe,eqd,eqn]
        convert base2 using 1 <;> decide
      by_cases ke1 : e = 1
      · have eqh : h = 7 := by omega
        have eqc : c = 0 := by omega
        have eqf : f = 0 := by omega
        have eqe : e = 1 := by omega
        have eqd : d = 9 := by omega
        have eqn : n = 7 := by omega
        rw [eqh,eqc,eqf,eqe,eqd,eqn]
        convert base4 using 1 <;> decide
      have eqh : h = 7 := by omega
      have eqc : c = 0 := by omega
      have eqf : f = 0 := by omega
      have eqe : e = 2 := by omega
      have eqd : d = 11 := by omega
      have eqn : n = 9 := by omega
      rw [eqh,eqc,eqf,eqe,eqd,eqn]
      convert base8 using 1 <;> decide
    have eqh : h = 7 := by omega
    have eqc : c = 1 := by omega
    have eqf : f = 0 := by omega
    have eqe : e = 0 := by omega
    have eqd : d = 3 := by omega
    have eqn : n = 3 := by omega
    rw [eqh,eqc,eqf,eqe,eqd,eqn]
    convert base11 using 1 <;> decide
  have eqh : h = 8 := by omega
  have eqc : c = 0 := by omega
  have eqf : f = 0 := by omega
  have eqe : e = 0 := by omega
  have eqd : d = 10 := by omega
  have eqn : n = 7 := by omega
  rw [eqh,eqc,eqf,eqe,eqd,eqn]
  convert base7 using 1 <;> decide


theorem reserve {a v : ℕ} {A I : Multiset ℕ}
    (fee : a+2 ≤ v) (fresh : A ≤ I) :
    A ≤ v ::ₘ I ∧ ∃ z ∈ (v ::ₘ I)-A, a+2 ≤ z := by
  refine ⟨Multiset.le_iff_count.mpr ?_,v,Multiset.count_pos.mp ?_,fee⟩
  · intro z
    have h := Multiset.le_iff_count.mp fresh z
    rw [Multiset.count_cons]
    split <;> omega
  · have h := Multiset.le_iff_count.mp fresh v
    rw [Multiset.count_sub,Multiset.count_cons_self]
    omega

theorem lowTwoThree {c d : ℕ} (hc : c ≤ I.count 2) (hd : d ≤ I.count 3) :
    Multiset.replicate c 2 + Multiset.replicate d 3 ≤ I := by
  refine Multiset.le_iff_count.mpr ?_
  intro z
  by_cases h : z = 2
  · subst z; simpa [Multiset.count_replicate] using hc
  by_cases k : z = 3
  · subst z; simpa [Multiset.count_replicate] using hd
  simp [Multiset.count_replicate,Ne.symm h,Ne.symm k]

set_option maxHeartbeats 1800000 in
theorem solve (h n : ℕ) (K : Multiset ℕ)
    (ih : IH 1 ((h ::ₘ K).card + (Multiset.replicate n 5).card))
    (high : 6 ≤ h) (low : ∀ z ∈ K, 2 ≤ z) (three : 3 ∈ K)
    (sx : 2+(h ::ₘ K).sum = 2*((h ::ₘ K).card+(Multiset.replicate n 5).card+2))
    (sy : 5+(Multiset.replicate n 5).sum=2+(h ::ₘ K).sum) :
    P 2 5 (h ::ₘ K) (Multiset.replicate n 5) := by
  have u : ∀ z ∈ h ::ₘ K, 1 ≤ z := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|m
    · omega
    exact Nat.le_trans (by decide) (low _ m)
  have v : ∀ z ∈ Multiset.replicate n 5, 1 ≤ z := by
    intro z hz
    rw [Multiset.eq_of_mem_replicate hz]
    decide
  have cards : 3*(n+1) = 2*(K.card+2) := by
    simp at sx sy
    omega
  have sp {a b : ℕ} {A B : Multiset ℕ}
      (hT : T a b 2 5 A B) (z : a+2 ≤ h) (le : A ≤ K)
      (w : 4 ≤ b+2 ∧ b+2 ≤ 5)
      (r : ∃ m, B = Multiset.replicate m 5 ∧ m < n)
      (bal : let m := A.card + B.card + 1 + 1
             0 < m ∧ a + 2 + A.sum = 2*m ∧ b + 5 + B.sum = 2*m) :
      P 2 5 (h ::ₘ K) (Multiset.replicate n 5) := by
    obtain ⟨m,rfl,lt⟩ := r
    have p := reserve z le
    obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
    have q : Multiset.replicate m 5 ≤ Multiset.replicate n 5 ∧
        ∃ t ∈ Multiset.replicate n 5 - Multiset.replicate m 5, b+2 ≤ t := by
      rw [el,show m.succ+l = (m+l)+1 by omega,Multiset.replicate_succ]
      exact reserve w.2 (Multiset.le_count_iff_replicate_le.mp (by simp))
    exact insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) ih u v sx sy hT
      ⟨p.1,rfl,p.2⟩ ⟨q.1,rfl,q.2⟩ bal
  have count : 1 ≤ K.count 3 := Multiset.count_pos.mpr three
  by_cases c2 : 2 ≤ K.count 2
  · have l := lowTwoThree c2 count
    have hcard := Multiset.card_le_card l
    simp at hcard
    exact sp sh2 (by omega) l (by decide) ⟨1,rfl,by omega⟩ (by decide)
  by_cases c1 : 1 ≤ K.count 2 ∧ 5 ≤ K.count 3
  · have l := lowTwoThree c1.1 c1.2
    have hcard := Multiset.card_le_card l
    simp at hcard
    exact sp sh1 (by omega) l (by decide) ⟨3,rfl,by omega⟩ (by decide)
  by_cases d12 : 12 ≤ K.count 3
  · have l := Multiset.le_count_iff_replicate_le.mp d12
    have hcard := Multiset.card_le_card l
    simp at hcard
    exact sp sh0 (by omega) l (by decide) ⟨7,rfl,by omega⟩ (by decide)
  obtain ⟨D,hD,ld⟩ := peelLow 2 low
  obtain ⟨A,hA,la⟩ := peelLow 3 ld
  have cd : D.count 3 = K.count 3 := by
    conv_rhs => rw [hD]
    simp [Multiset.count_replicate]
  generalize ec : K.count 2 = c at *
  generalize ed : K.count 3 = d at *
  rw [cd] at hA
  have small : c = 0 ∧ d ≤ 11 ∨ c = 1 ∧ d ≤ 4 := by omega
  rw [hD,hA] at sx sy cards ⊢
  simp at sx sy cards
  have ps : 3*h+3*A.sum = 14+4*c+d+10*A.card := by omega
  obtain ⟨e,f,eq⟩ := finishLow la (by omega)
  rw [eq] at ps cards ⊢
  simp at ps cards
  exact resolveSmall c d e f h n high count small (by omega) (by omega)

theorem allPent (x : ℕ) (I J : Multiset ℕ) (ih : IH 1 (I.card+J.card))
    (hx : 2 ≤ x) (hi : ∀ z ∈ I, 2 ≤ z) (hj : ∀ z ∈ J, z = 5)
    (sx : x + I.sum = 2*(I.card+J.card+2)) (sy : 5+J.sum=x+I.sum)
    (hc : 2 ∈ x ::ₘ I) (hd : 3 ∈ x ::ₘ I) (mx : ∃ a ∈ x ::ₘ I, 6 ≤ a) :
    P x 5 I J := by
  obtain ⟨h,hh,lh⟩ := mx
  have low (v) (hv : v ∈ x ::ₘ I) : 2 ≤ v :=
    (Multiset.mem_cons.mp hv).elim (fun h => h.symm ▸ hx) (hi v)
  obtain ⟨M,eq⟩ := Multiset.exists_cons_of_mem hc
  rw [eq] at hh
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hh).resolve_left (by omega))
  have card := congrArg Multiset.card eq
  have sums := congrArg Multiset.sum eq
  have fj : J = Multiset.replicate J.card 5 := Multiset.eq_replicate.mpr ⟨rfl,hj⟩
  simp at card sums
  rw [eq] at low hd
  refine remark (a:=2) (K:=h ::ₘ K) (L:=Multiset.replicate J.card 5) ?_ eq.symm fj.symm (by omega) hj
  have f := congrArg Multiset.sum fj
  refine solve h J.card K ?_ lh ?_ ?_ ?_ ?_
  · simpa [card] using ih
  · exact fun z hz => low _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz))
  · simp only [Multiset.mem_cons] at hd
    exact hd.resolve_left (by decide) |>.resolve_left (by omega)
  · simp; omega
  · simp only [Multiset.sum_cons]; omega

end OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1

open OMA.P_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro x y I J ih hx _ hi _ sx sy hc hd mx my
  have eq := my y (Multiset.mem_cons_self _ _)
  subst y
  exact allPent x I J ih hx hi (fun z hz => my z (Multiset.mem_cons_of_mem hz)) sx sy hc hd mx
