import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1

/-!
# The three against four case

At both maxima at least five, ten insertions suffice except for
twenty explicit pairs of multisets. The sparse cases follow from
partitions of the excess over four. The dense cases have maxima
at most six and five. The final maps use gp1's full verifier and
a twist at a rectangle with opposite corners in the same cell.

The marked predicate comes from xa1. The sphere reader and gluing
lemma are from gp4 and gp11.
The cyclic incidence tours and packed permutation test are adapted from gp4.
-/
namespace TK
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
  | succ i => simp [label,idx,show i < n by omega]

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
def T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none=a ∧ t none=b ∧
    Finset.univ.val.map (d ∘ some)=(if x=0 then 0 else x ::ₘ A) ∧
    Finset.univ.val.map (t ∘ some)=(if y=0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i=x ∧ x ≠ 0 else x=0) ∧
    (if j.isSome then t j=y ∧ y ≠ 0 else y=0) ∧
    C none none ∧ C i j ∧ W L C


open Finset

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

theorem optionMap {n : ℕ} (f : Option (Fin n) → ℕ) :
    univ.val.map f = f none ::ₘ univ.val.map (f ∘ some) := by
  let e : Fin n ↪ Option (Fin n) := Function.Embedding.some
  have h : (univ : Finset (Option (Fin n))) = Finset.cons none (univ.map e) (by simp [e]) := by
    ext x
    cases x <;> simp [e]
  rw [h,Finset.cons_val,Finset.map_val,Multiset.map_cons,Multiset.map_map]
  rfl

def packed (n m e : ℕ) (X Y : Axis) :=
  (List.range e).map fun k => (label n ∘ X k, label m ∘ Y k)

set_option maxHeartbeats 1200000 in
theorem build {X Y : Axis} {x y a b e u v ranks : ℕ} {A B : List ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : turn X Y e (cuts (a::x::A) u)) (hf : front X Y ranks (cuts (a::x::A) u))
    (g : turn Y X e (cuts (b::y::B) v)) :
    T a b x y A B ∧
    (O (packed (x::A).length (y::B).length e X Y) → P x y (a ::ₘ ↑A) (b ::ₘ ↑B)) := by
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
  have web : W L C := by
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

  constructor
  · refine ⟨n,m,L,C,i,j,da,tb,?_,?_,?_,?_,mr 0 (by decide),mr 1 le_rfl,web⟩
    · rw [if_neg hx]; exact dA
    · rw [if_neg hy]; exact tB
    · exact show d i = x ∧ x ≠ 0 from ⟨by rw [de]; rfl,hx⟩
    · exact show t j = y ∧ y ≠ 0 from ⟨by rw [te]; rfl,hy⟩
  intro ho
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,L,C,i,j,?_,?_,?_,?_,mr 1 le_rfl,web,ho⟩
  · change univ.val.map d = _
    rw [optionMap,da,dA,← Multiset.cons_coe]
    exact Multiset.cons_swap _ _ _
  · change univ.val.map t = _
    rw [optionMap,tb,tB,← Multiset.cons_coe]
    exact Multiset.cons_swap _ _ _
  · change d i = x
    rw [de]; rfl
  change t j = y
  rw [te]; rfl

def witness (D F : List ℕ) (e N r a b : ℕ) : Bool :=
  let X := axis N 0
  let Y := axis N 2
  let S := cuts D a
  turn X Y e S && front X Y r S && turn Y X e (cuts F b)

theorem found {x y a b : ℕ} {A B : List ℕ} (e N r u v : ℕ)
    (h : witness (a::x::A) (b::y::B) e N r u v)
    (hx : x ≠ 0) (hy : y ≠ 0) : T a b x y A B ∧
    (O (packed (x::A).length (y::B).length e (axis N 0) (axis N 2)) →
      P x y (a ::ₘ ↑A) (b ::ₘ ↑B)) := by
  simp only [witness,Bool.and_eq_true] at h
  exact build hx hy h.1.1 h.1.2 h.2

theorem actual {a b : ℕ} {A B : List ℕ} {I J : Multiset ℕ} (e N r u v i : ℕ)
    (h : witness (a::3::A) (b::4::B) e N r u v)
    (hi : i < e)
    (hh : axis N 0 i false=axis N 0 i true ∧ axis N 2 i false=axis N 2 i true)
    (hI : a ::ₘ ↑A=I) (hJ : b ::ₘ ↑B=J) :
    P 3 4 I J := by
  subst I J
  apply (found e N r u v h (by decide) (by decide)).2
  apply exSingle _ ⟨i,by simpa [packed] using hi⟩
  simp [packed,hh.1,hh.2]

end TK
namespace ThreeFour
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
def O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
def T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base0 : P 3 4 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=2) (A:=[2, 5, 5]) (B:=[4, 5, 5])
    10 51937999575914647222801285925517583467684472629793267974208 1115232 160232950061330678827711496062355130561025872640 97389892121210054050669627013011579325599061760 9
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base1 : P 3 4 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 4 ::ₘ 4 ::ₘ 6 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=4) (A:=[2, 5, 5]) (B:=[2, 4, 6])
    10 202490216298561486970658005384171176589223854600466049564736 1082400 171851115981607181644307125149175421084231795712 80328686219022033866965639939482861103029821696 4
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base2 : P 3 4 (2 ::ₘ 5 ::ₘ 6 ::ₘ 0) (2 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=5) (A:=[2, 6]) (B:=[2, 5])
    8 138072977316739097642254341988932397991755840 66656 40022732912410597744930500005029875968 30660818139038777966941408579089597440 7
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base3 : P 3 4 (2 ::ₘ 5 ::ₘ 6 ::ₘ 0) (2 ::ₘ 4 ::ₘ 6 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=6) (A:=[2, 6]) (B:=[2, 4])
    8 130797447093826288869098469108201652487169 100384 21372042608015952868397545199612337154 13365499939024833422268322283337423874 7
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base4 : P 3 4 (2 ::ₘ 7 ::ₘ 0) (2 ::ₘ 6 ::ₘ 0) := by
  exact TK.actual (a:=7) (b:=2) (A:=[2]) (B:=[6])
    6 85713505113680104113971754398909504 1056 4025808388178647624167198464 7142381114748699306899803650 2
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base5 : P 3 4 (2 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=5) (A:=[2, 3, 5, 5, 5]) (B:=[2, 4, 4, 4, 5])
    14 311434644134989153201301296554146394077435010566666120023709506424670796166742442016 1108412448 3808973605594443593725069535231655370831908565966626358610914970624 3807728372685699009213153786012743820058376522096734478515025944576 6
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base6 : P 3 4 (2 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=2) (b:=5) (A:=[3, 3, 5, 5, 5]) (B:=[2, 5, 5, 5])
    13 298646634407176117667565565943284723387478492086548667333478985850189958349825 4397893664 32315159556693587909513635430379767034178432534232326859663874 16390693900106939211614189930390395485706527724707158372002050 6
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base7 : P 3 4 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 3 ::ₘ 5 ::ₘ 6 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=3) (A:=[2, 5, 5]) (B:=[2, 5, 6])
    10 150800629345837610831301971604376164826399228120117990752320 2163744 148836574753892769403981411153871137596157462272 63313389116215445414434625623375135924547691520 4
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base8 : P 3 4 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 7 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=4) (A:=[2, 5, 5]) (B:=[2, 3, 7])
    10 51786282376927791679743577862997567850675931436504360944672 2132000 177582844074526745975328328603614034532786964224 86059536715934056662286068369663212326277946882 9
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base9 : P 3 4 (2 ::ₘ 5 ::ₘ 6 ::ₘ 0) (2 ::ₘ 3 ::ₘ 7 ::ₘ 0) := by
  exact TK.actual (a:=6) (b:=2) (A:=[2, 5]) (B:=[3, 7])
    8 141435555124944660065820062926893119728476291136 33824 32057809822516913854274159990087750912 40022732437974918483743854016103453440 7
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base10 : P 3 4 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=4) (A:=[2, 5, 5, 5, 5]) (B:=[2, 3, 4, 4, 4, 5])
    15 65835472416318296935180282673083368512252949069097313495938211353963452715861327008071744 1141965920 138738429525178589037300479905868534598876153783798853036841496069022464 311472180985567228960196969067791503626400255707696862603317193263750912 6
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base11 : P 3 4 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 6 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=6) (b:=5) (A:=[2, 5, 5, 5]) (B:=[2, 3, 4, 4, 4])
    13 113409496033049819911205262670534312131838524438080997003498669807575760960 137430048 51560607507168548117758547046484664666739193474341963437583360 64454408933430927037935707681116737331444762718928041958703872 5
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base12 : P 3 4 (2 ::ₘ 5 ::ₘ 5 ::ₘ 7 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=7) (b:=5) (A:=[2, 5, 5]) (B:=[2, 3, 4, 4])
    11 54460990060177401043079832918048091567581761138658247120562290752 1082400 6758144025932682894412814547336585255335121446838528 12003530115025812297428441927131088642408527541837568 4
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base13 : P 3 4 (2 ::ₘ 5 ::ₘ 6 ::ₘ 6 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=6) (b:=2) (A:=[2, 5, 6]) (B:=[3, 4, 4, 5])
    11 217418874321967135807272474661623625364007223349287697300322386048 1149056 8238691193418554459198176519623043307203548028216832 7509349734123708369890228809981492400151706458789632 10
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base14 : P 3 4 (2 ::ₘ 5 ::ₘ 8 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=5) (A:=[2, 8]) (B:=[2, 3, 4])
    9 149798258927350920704345955547948343989305420604833824 33824 1223676784423100962644450359820993255708416 2884947169179996415232291120860223603741440 3
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base15 : P 3 4 (2 ::ₘ 6 ::ₘ 7 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=7) (b:=2) (A:=[2, 6]) (B:=[3, 4, 5])
    9 97419364593368635372866110861801148718025107674562592 34848 1223666150576710949311431187568332056697344 1223670132461753583589439799446166653244160 3
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base16 : P 3 4 (2 ::ₘ 9 ::ₘ 0) (2 ::ₘ 3 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=2) (b:=3) (A:=[9]) (B:=[2, 5])
    7 130754830096612412379603825980135746569217 2080 366437402495753162905807057065218 244183704209742925958701567776258 2
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base17 : P 3 4 (2 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=2) (b:=5) (A:=[3, 5, 5, 5, 5]) (B:=[2, 3, 4, 5, 5])
    14 371965192007553584947721115061295943022730311099157965344368534146339922402319826945 4397830176 3807739477173481232589314534294528446268971842965389881131753547266 5167734719523272035161727285827741248111260794495716011999841494784 6
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base18 : P 3 4 (2 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=2) (b:=5) (A:=[3, 5, 5, 5, 5, 5, 5]) (B:=[2, 3, 4, 4, 4, 4, 4, 4])
    19 712158565109523902160838278703139298914002941842524997632637924008239791765700211891261686217525999241936783835137 4503375089696 3588253444634190613685923105474348750998141832322248001816285103287431455887535633141348866 6779654194201514574757902769806327768285366166079692015503379371020117598254059430727596800 8
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2600000 in
theorem base19 : P 3 4 (2 ::ₘ 2 ::ₘ 5 ::ₘ 6 ::ₘ 6 ::ₘ 0) (2 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact TK.actual (a:=5) (b:=3) (A:=[2, 2, 6, 6]) (B:=[2, 5, 5, 5])
    12 63841418642290002529393896847190343318590604718853281465080874197320736 68225056 541367577670202914808552160784823625338523955737295259392 371263197314052055410673928617970638145163640848869890562 5
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sumBound {K : Multiset ℕ} (h : ∀ i ∈ K, 5 ≤ i) :
    5*K.card ≤ K.sum := by
  induction K using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := h a (Multiset.mem_cons_self _ _)
    have := ih (fun i e => h i (Multiset.mem_cons_of_mem e))
    rw [Multiset.sum_cons, Multiset.card_cons]
    omega

theorem shape0 {U : Multiset ℕ} (hu : ∀ i ∈ U, 5 ≤ i)
    (u : U.sum = 4*U.card + 0) :
    U = 0 := by
  induction U using Multiset.induction_on with
  | empty => rfl
  | @cons i K _ =>
    have h := hu i (Multiset.mem_cons_self _ _)
    have r : ∀ j ∈ K, 5 ≤ j := fun j e => hu j (Multiset.mem_cons_of_mem e)
    have l := sumBound r
    rw [Multiset.sum_cons,Multiset.card_cons] at u
    omega

theorem shape1 {U : Multiset ℕ} (hu : ∀ i ∈ U, 5 ≤ i)
    (u : U.sum = 4*U.card + 1) :
    U = 5 ::ₘ 0 := by
  induction U using Multiset.induction_on with
  | empty => simp at u
  | @cons i K _ =>
    have h := hu i (Multiset.mem_cons_self _ _)
    have r : ∀ j ∈ K, 5 ≤ j := fun j e => hu j (Multiset.mem_cons_of_mem e)
    have l := sumBound r
    rw [Multiset.sum_cons,Multiset.card_cons] at u
    have b : i ≤ 5 := by omega
    interval_cases i
    · rcases shape0 r (by omega) with rfl
      decide

theorem shape2 {U : Multiset ℕ} (hu : ∀ i ∈ U, 5 ≤ i)
    (u : U.sum = 4*U.card + 2) :
    U = 5 ::ₘ 5 ::ₘ 0 ∨
    U = 6 ::ₘ 0 := by
  induction U using Multiset.induction_on with
  | empty => simp at u
  | @cons i K _ =>
    have h := hu i (Multiset.mem_cons_self _ _)
    have r : ∀ j ∈ K, 5 ≤ j := fun j e => hu j (Multiset.mem_cons_of_mem e)
    have l := sumBound r
    rw [Multiset.sum_cons,Multiset.card_cons] at u
    have b : i ≤ 6 := by omega
    interval_cases i
    · rcases shape1 r (by omega) with rfl
      exact Or.inl (by decide)
    · rcases shape0 r (by omega) with rfl
      exact Or.inr (by decide)

theorem shape3 {U : Multiset ℕ} (hu : ∀ i ∈ U, 5 ≤ i)
    (u : U.sum = 4*U.card + 3) :
    U = 5 ::ₘ 5 ::ₘ 5 ::ₘ 0 ∨
    U = 5 ::ₘ 6 ::ₘ 0 ∨
    U = 7 ::ₘ 0 := by
  induction U using Multiset.induction_on with
  | empty => simp at u
  | @cons i K _ =>
    have h := hu i (Multiset.mem_cons_self _ _)
    have r : ∀ j ∈ K, 5 ≤ j := fun j e => hu j (Multiset.mem_cons_of_mem e)
    have l := sumBound r
    rw [Multiset.sum_cons,Multiset.card_cons] at u
    have b : i ≤ 7 := by omega
    interval_cases i
    · rcases shape2 r (by omega) with rfl|rfl
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide))
    · rcases shape1 r (by omega) with rfl
      exact Or.inr (Or.inl (by decide))
    · rcases shape0 r (by omega) with rfl
      exact Or.inr (Or.inr (by decide))

theorem shape4 {U : Multiset ℕ} (hu : ∀ i ∈ U, 5 ≤ i)
    (u : U.sum = 4*U.card + 4) :
    U = 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0 ∨
    U = 5 ::ₘ 5 ::ₘ 6 ::ₘ 0 ∨
    U = 5 ::ₘ 7 ::ₘ 0 ∨
    U = 6 ::ₘ 6 ::ₘ 0 ∨
    U = 8 ::ₘ 0 := by
  induction U using Multiset.induction_on with
  | empty => simp at u
  | @cons i K _ =>
    have h := hu i (Multiset.mem_cons_self _ _)
    have r : ∀ j ∈ K, 5 ≤ j := fun j e => hu j (Multiset.mem_cons_of_mem e)
    have l := sumBound r
    rw [Multiset.sum_cons,Multiset.card_cons] at u
    have b : i ≤ 8 := by omega
    interval_cases i
    · rcases shape3 r (by omega) with rfl|rfl|rfl
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
    · rcases shape2 r (by omega) with rfl|rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    · rcases shape1 r (by omega) with rfl
      exact Or.inr (Or.inr (Or.inl (by decide)))
    · rcases shape0 r (by omega) with rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))

theorem shape5 {U : Multiset ℕ} (hu : ∀ i ∈ U, 5 ≤ i)
    (u : U.sum = 4*U.card + 5) :
    U = 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0 ∨
    U = 5 ::ₘ 5 ::ₘ 5 ::ₘ 6 ::ₘ 0 ∨
    U = 5 ::ₘ 5 ::ₘ 7 ::ₘ 0 ∨
    U = 5 ::ₘ 6 ::ₘ 6 ::ₘ 0 ∨
    U = 5 ::ₘ 8 ::ₘ 0 ∨
    U = 6 ::ₘ 7 ::ₘ 0 ∨
    U = 9 ::ₘ 0 := by
  induction U using Multiset.induction_on with
  | empty => simp at u
  | @cons i K _ =>
    have h := hu i (Multiset.mem_cons_self _ _)
    have r : ∀ j ∈ K, 5 ≤ j := fun j e => hu j (Multiset.mem_cons_of_mem e)
    have l := sumBound r
    rw [Multiset.sum_cons,Multiset.card_cons] at u
    have b : i ≤ 9 := by omega
    interval_cases i
    · rcases shape4 r (by omega) with rfl|rfl|rfl|rfl|rfl
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
    · rcases shape3 r (by omega) with rfl|rfl|rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
    · rcases shape2 r (by omega) with rfl|rfl
      · exact Or.inr (Or.inr (Or.inl (by decide)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))
    · rcases shape1 r (by omega) with rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
    · rcases shape0 r (by omega) with rfl
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))))

theorem sparse30 {U V : Multiset ℕ} {e : ℕ}
    (hu : ∀ i ∈ U, 5 ≤ i) (hv : ∀ j ∈ V, 5 ≤ j)
    (u : U.sum = 4*U.card+3) (v : V.sum = 4*V.card+2)
    (card : 3+2*U.card = 3+2*(V.card+0+e)) :
    P 3 4 (2 ::ₘ U) (2 ::ₘ (Multiset.replicate 0 3 + Multiset.replicate e 4 + V)) := by
  rcases shape3 hu u with rfl|rfl|rfl
  all_goals rcases shape2 hv v with rfl|rfl
  all_goals simp only [Multiset.card_cons,Multiset.card_zero] at card
  · obtain rfl : e = 1 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base0
  · obtain rfl : e = 2 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base1
  · obtain rfl : e = 0 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base2
  · obtain rfl : e = 1 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base3
  · omega
  · obtain rfl : e = 0 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base4

theorem sparse31 {U V : Multiset ℕ} {e : ℕ}
    (hu : ∀ i ∈ U, 5 ≤ i) (hv : ∀ j ∈ V, 5 ≤ j)
    (u : U.sum = 4*U.card+3) (v : V.sum = 4*V.card+3)
    (card : 3+2*U.card = 3+2*(V.card+1+e)) :
    P 3 4 (2 ::ₘ U) (2 ::ₘ (Multiset.replicate 1 3 + Multiset.replicate e 4 + V)) := by
  rcases shape3 hu u with rfl|rfl|rfl
  all_goals rcases shape3 hv v with rfl|rfl|rfl
  all_goals simp only [Multiset.card_cons,Multiset.card_zero] at card
  · omega
  · obtain rfl : e = 0 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base7
  · obtain rfl : e = 1 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base8
  · omega
  · omega
  · obtain rfl : e = 0 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base9
  · omega
  · omega
  · omega

theorem sparse51 {U V : Multiset ℕ} {e : ℕ}
    (hu : ∀ i ∈ U, 5 ≤ i) (hv : ∀ j ∈ V, 5 ≤ j)
    (u : U.sum = 4*U.card+5) (v : V.sum = 4*V.card+1)
    (card : 5+2*U.card = 3+2*(V.card+1+e)) :
    P 3 4 (2 ::ₘ U) (2 ::ₘ (Multiset.replicate 1 3 + Multiset.replicate e 4 + V)) := by
  rcases shape5 hu u with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals obtain rfl := shape1 hv v
  all_goals simp only [Multiset.card_cons,Multiset.card_zero] at card
  · obtain rfl : e = 4 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base10
  · obtain rfl : e = 3 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base11
  · obtain rfl : e = 2 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base12
  · obtain rfl : e = 2 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base13
  · obtain rfl : e = 1 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base14
  · obtain rfl : e = 1 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base15
  · obtain rfl : e = 0 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base16

theorem sparse {U V : Multiset ℕ} {t e : ℕ}
    (hu : ∀ i ∈ U, 5 ≤ i) (hv : ∀ j ∈ V, 5 ≤ j)
    (u : 1 ≤ U.card) (v : 1 ≤ V.card)
    (ht : t ≤ 1)
    (sx : 5+U.sum = 2*(U.card+V.card+t+e+4))
    (sy : 6+3*t+4*e+V.sum = 5+U.sum) :
    P 3 4 (2 ::ₘ U) (2 ::ₘ (Multiset.replicate t 3 + Multiset.replicate e 4 + V)) := by
  have := sumBound hu
  have := sumBound hv
  interval_cases t
  · exact sparse30 hu hv (by omega) (by omega) (by omega)
  by_cases k : U.sum = 4*U.card + 3
  · exact sparse31 hu hv k (by omega) (by omega)
  exact sparse51 hu hv (by omega) (by omega) (by omega)

theorem peel {M : Multiset ℕ} {n : ℕ} (h : ∀ i ∈ M, n ≤ i) :
    ∃ (a : ℕ) (U : Multiset ℕ), M = Multiset.replicate a n + U ∧ (∀ i ∈ U, n+1 ≤ i) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @cons i K ih =>
    have t := h i (Multiset.mem_cons_self _ _)
    obtain ⟨a,U,rfl,k⟩ := ih (fun i e => h i (Multiset.mem_cons_of_mem e))
    by_cases v : i=n
    · subst i
      exact ⟨a+1,U,by simp [Multiset.replicate_succ],k⟩
    refine ⟨a,i ::ₘ U,by simp,?_⟩
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl|h'
    · omega
    exact k j h'

theorem highPart {M : Multiset ℕ} (lo : ∀ i ∈ M, 5 ≤ i) (hi : ∀ i ∈ M, i ≤ 6) :
    ∃ f g : ℕ, M = Multiset.replicate f 5 + Multiset.replicate g 6 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @cons i K ih =>
    have a := lo i (Multiset.mem_cons_self _ _)
    have b := hi i (Multiset.mem_cons_self _ _)
    obtain ⟨f,g,rfl⟩ := ih (fun i e => lo i (Multiset.mem_cons_of_mem e))
      (fun i e => hi i (Multiset.mem_cons_of_mem e))
    interval_cases i
    · exact ⟨f+1,g,by simp [Multiset.replicate_succ]⟩
    · exact ⟨f,g+1,by simp [Multiset.replicate_succ]⟩

set_option maxHeartbeats 3000000 in
theorem dense {a b f g t e s : ℕ}
    (sx : 3+2*a+3*b+5*f+6*g = 2*(a+b+f+g+t+e+s+3))
    (sy : 6+3*t+4*e+5*s = 3+2*a+3*b+5*f+6*g)
    (ha : 1 ≤ a) (ht : t ≤ 1) (hx : 1 ≤ f+g) (hy : 1 ≤ s)
    (ab : 2 ≤ a ∨ 1 ≤ b) (gb : 1 ≤ b → g = 0)
    (eq : 1 ≤ e → a ≤ 1 ∧ b ≤ 1) (sq : 2 ≤ s → a ≤ 2 ∧ b ≤ 2) :
    P 3 4 (Multiset.replicate a 2 + (Multiset.replicate b 3 +
      (Multiset.replicate f 5 + Multiset.replicate g 6)))
      (2 ::ₘ (Multiset.replicate t 3 + (Multiset.replicate e 4 + Multiset.replicate s 5))) := by
  have sm : a ≤ 2 ∧ b ≤ 2 := by
    by_cases n : 2 ≤ s
    · exact sq n
    by_cases k : 1 ≤ e
    · have := eq k
      omega
    omega
  clear sq
  by_cases h : 1 ≤ b
  · obtain rfl : g=0 := gb h
    by_cases p : 2 ≤ b
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :
          a=1 ∧ b=2 ∧ f=3 ∧ t=0 ∧ e=0 ∧ s=4 := by omega
      simpa [Multiset.replicate_succ,Multiset.cons_swap] using base6
    by_cases u : t = 0
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :
          a=1 ∧ b=1 ∧ f=4 ∧ t=0 ∧ e=3 ∧ s=2 := by omega
      simpa [Multiset.replicate_succ,Multiset.cons_swap] using base5
    by_cases r : s = 1
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :
          a=1 ∧ b=1 ∧ f=6 ∧ t=1 ∧ e=6 ∧ s=1 := by omega
      simpa [Multiset.replicate_succ,Multiset.cons_swap] using base18
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :
        a=1 ∧ b=1 ∧ f=4 ∧ t=1 ∧ e=1 ∧ s=3 := by omega
    simpa [Multiset.replicate_succ,Multiset.cons_swap] using base17
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :
      a=2 ∧ b=0 ∧ f=1 ∧ g=2 ∧ t=1 ∧ e=0 ∧ s=3 := by omega
  simpa [Multiset.replicate_succ,Multiset.cons_swap] using base19

theorem lowcounts {M : Multiset ℕ} {i : ℕ} (h : ∀ j ∈ M, 5 ≤ j) (l : i ≤ 4) :
    M.count i = 0 :=
  Multiset.count_eq_zero_of_notMem (by intro m; have := h i m; omega)

theorem highCount {M : Multiset ℕ} (m : ∃ i ∈ M, 5 ≤ i) : 1 ≤ M.card :=
  Multiset.card_pos_iff_exists_mem.mpr (by obtain ⟨i,h,_⟩ := m; exact ⟨i,h⟩)

set_option maxHeartbeats 3000000 in
theorem finish {I J : Multiset ℕ}
    (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : 3 + I.sum = 2*(I.card + J.card + 2)) (sy : 4 + J.sum = 3 + I.sum)
    (cx : 2 ∈ I) (cy : J.count 2 = 1) (th : J.count 3 ≤ 1)
    (mx : ∃ i ∈ I, 5 ≤ i) (my : ∃ j ∈ J, 5 ≤ j) (four : 4 ∉ I)
    (two : 2 ≤ I.count 2 → (∀ i ∈ I, i ≤ 6) ∧ (∀ j ∈ J, j ≤ 5))
    (three : 1 ≤ I.count 3 → (∀ i ∈ I, i ≤ 5) ∧ (∀ j ∈ J, j ≤ 5))
    (extra : 4 ∈ J → I.count 2 ≤ 1 ∧ I.count 3 ≤ 1)
    (twice : 2 ≤ J.count 5 → I.count 2 ≤ 2 ∧ I.count 3 ≤ 2) : P 3 4 I J := by
  obtain ⟨a,L,rfl,l⟩ := peel hi
  obtain ⟨b,U,rfl,r⟩ := peel l
  have hu : ∀ i ∈ U, 5 ≤ i := by
    intro i he
    have := r i he
    have ne : i ≠ 4 := by rintro rfl; exact four (by simp [he])
    omega
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < J.count 2 by omega))
  have h : ∀ j ∈ K, 3 ≤ j := by
    intro j he
    have := hj j (Multiset.mem_cons_of_mem he)
    have ne : j ≠ 2 := by
      rintro rfl
      have := Multiset.count_pos.mpr he
      rw [Multiset.count_cons_self] at cy
      omega
    omega
  obtain ⟨t,L,rfl,l⟩ := peel h
  obtain ⟨e,V,rfl,hv⟩ := peel l
  have ha := Multiset.count_pos.mpr cx
  have c2 : (Multiset.replicate a 2 + (Multiset.replicate b 3 + U)).count 2 = a := by
    simp [Multiset.count_replicate,lowcounts hu (i:=2) (by decide)]
  have c3 : (Multiset.replicate a 2 + (Multiset.replicate b 3 + U)).count 3 = b := by
    simp [Multiset.count_replicate,lowcounts hu (i:=3) (by decide)]
  rw [c2] at ha two extra twice
  rw [c3] at three extra twice
  simp [Multiset.count_replicate,lowcounts hv (i:=3) (by decide)] at th
  have u : 1 ≤ U.card := by
    obtain ⟨i,he,w⟩ := mx
    exact highCount ⟨i,by simpa [Multiset.mem_replicate,show i ≠ 2 by omega,show i ≠ 3 by omega] using he,w⟩
  have v : 1 ≤ V.card := by
    obtain ⟨j,he,w⟩ := my
    exact highCount ⟨j,by simpa [Multiset.mem_replicate,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega] using he,w⟩
  simp [Multiset.sum_replicate] at sx sy
  by_cases ab : 2 ≤ a ∨ 1 ≤ b
  · have uh : ∀ i ∈ U, i ≤ 6 := by
      intro i hi'
      rcases ab with q|q
      · exact (two q).1 i (by simp [hi'])
      have := (three q).1 i (by simp [hi'])
      omega
    have vh : ∀ j ∈ V, j ≤ 5 := by
      intro j hj'
      rcases ab with q|q
      · exact (two q).2 j (by simp [hj'])
      exact (three q).2 j (by simp [hj'])
    obtain ⟨f,g,rfl⟩ := highPart hu uh
    obtain ⟨s,r',rfl⟩ := highPart hv (fun j hj' => Nat.le_trans (vh j hj') (by decide))
    have z : r'=0 := by
      by_contra q
      have := vh 6 (by simp [Multiset.mem_replicate,q])
      omega
    subst r'
    simp only [Multiset.replicate_zero,add_zero] at sx sy v twice ⊢
    simp [Multiset.sum_replicate,Multiset.count_replicate] at sx sy u v twice
    refine dense (by omega) (by omega) ha th (by omega) v ab ?_ ?_ twice
    · intro h
      by_contra q
      have := (three h).1 6 (by simp [Multiset.mem_replicate,q])
      omega
    intro he
    exact extra (by simp [Multiset.mem_replicate,show e ≠ 0 by omega])
  obtain ⟨rfl,rfl⟩ : a=1 ∧ b=0 := by omega
  simpa [Multiset.replicate_succ,add_assoc] using
    (sparse (t:=t) (e:=e) hu hv u v th (by omega) (by omega))

set_option maxHeartbeats 1600000 in
theorem withTwo : T 3 4 3 4 (2 ::ₘ 2 ::ₘ 0) (2 ::ₘ 0) := by
  exact (TK.found (a:=3) (b:=4) (x:=3) (y:=4) (A:=[2, 2]) (B:=[2])
    5 2514642480183330743544479842 66592 42538480084201885208838 80538848583964614133760 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem withTwoL : T 5 1 3 4 (2 ::ₘ 2 ::ₘ 0) (2 ::ₘ 5 ::ₘ 0) := by
  exact (TK.found (a:=5) (b:=1) (x:=3) (y:=4) (A:=[2, 2]) (B:=[2, 5])
    6 124615245961722114667946848561433698 66592 2787801830798254749047461126 2193081309322864925312942612 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem withThree : T 2 4 3 4 (2 ::ₘ 3 ::ₘ 0) (2 ::ₘ 0) := by
  exact (TK.found (a:=2) (b:=4) (x:=3) (y:=4) (A:=[2, 3]) (B:=[2])
    5 42207302809903893924143957056 66592 85261574220155860681728 80538994385794903116290 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem withThreeL : T 4 1 3 4 (2 ::ₘ 3 ::ₘ 0) (2 ::ₘ 5 ::ₘ 0) := by
  exact (TK.found (a:=4) (b:=1) (x:=3) (y:=4) (A:=[2, 3]) (B:=[2, 5])
    6 124615166812142214871574382557365312 66592 5587702528092134485639173376 6814776420548298386528796692 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem withFour : T 1 4 3 4 (2 ::ₘ 4 ::ₘ 0) (2 ::ₘ 0) := by
  exact (TK.found (a:=1) (b:=4) (x:=3) (y:=4) (A:=[2, 4]) (B:=[2])
    5 1285741593959231902450723 68640 61538698534400996409874 71020903689801757298690 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem withFourL : T 3 1 3 4 (2 ::ₘ 4 ::ₘ 0) (2 ::ₘ 5 ::ₘ 0) := by
  exact (TK.found (a:=3) (b:=1) (x:=3) (y:=4) (A:=[2, 4]) (B:=[2, 5])
    6 124615247162185493931338461896344611 68640 4033000147150503700717770002 2189468846680970110752325652 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem doubleTwo : T 3 2 3 4 (2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 0) := by
  exact (TK.found (a:=3) (b:=2) (x:=3) (y:=4) (A:=[2, 2]) (B:=[4])
    5 80584615099735689883786708994 66592 85188217063851151396098 89872825376223969545478 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem doubleLow : T 3 2 3 4 (3 ::ₘ 3 ::ₘ 0) (2 ::ₘ 4 ::ₘ 0) := by
  exact (TK.found (a:=3) (b:=2) (x:=3) (y:=4) (A:=[3, 3]) (B:=[2, 4])
    6 84459760294027759751218796192433186 34848 6514948890924049599246108676 4344959714479398572584342276 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem threeTwo : T 3 3 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact (TK.found (a:=3) (b:=3) (x:=3) (y:=4) (A:=[2, 2, 2]) (B:=[5])
    6 44220763191168726716880276183582755 2130976 6516143225876327528778960900 1251332891997092089390567682 (by decide +kernel) (by decide) (by decide)).1
set_option maxHeartbeats 1600000 in
theorem threeLow : T 2 3 3 4 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (2 ::ₘ 5 ::ₘ 0) := by
  exact (TK.found (a:=2) (b:=3) (x:=3) (y:=4) (A:=[3, 3, 3]) (B:=[2, 5])
    7 1450315000429996491786723036001720172608 2131040 406283284417354678603043496922880 285386656101058149395904661822208 (by decide +kernel) (by decide) (by decide)).1
theorem low {I A : Multiset ℕ} {a x k : ℕ} (m : ∃ i ∈ I, k ≤ i)
    (h : A ≤ I) (hA : ∀ j ∈ A, j ≤ 4) (kh : 5 ≤ k) (ha : a+2 ≤ k) (hx : x ≠ 0) :
    A ≤ I ∧ (if x=0 then a+2 ≤ x else x=x ∧ ∃ z ∈ I-A, a+2 ≤ z) := by
  obtain ⟨i,hi,d⟩ := m
  rw [if_neg hx]
  refine ⟨h,rfl,i,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem
    (s:=A) (a:=i) (by intro e; have := hA i e; omega)]
  simpa using Multiset.count_pos.mpr hi


theorem spare {K : Multiset ℕ} (h : 2*K.card < K.sum) :
    ∃ j ∈ K, 3 ≤ j := by
  by_contra hn
  have u : ∀ j ∈ K, j ≤ 2 := by
    intro j hj
    by_contra g
    exact hn ⟨j,hj,by omega⟩
  have := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.upperSum u
  omega

theorem pair {I : Multiset ℕ} {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j) :
    (i ::ₘ j ::ₘ 0 : Multiset ℕ) ≤ I := by
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem hi
  simpa using (Multiset.mem_cons.mp hj).resolve_left (Ne.symm h)

theorem rep3 {I : Multiset ℕ} {i : ℕ} (h : 3 ≤ I.count i) :
    (i ::ₘ i ::ₘ i ::ₘ 0 : Multiset ℕ) ≤ I := by
  simpa [Multiset.replicate_succ] using Multiset.le_count_iff_replicate_le.mp h

theorem twoFive {J : Multiset ℕ} (h : 2 ≤ J.count 5) (c : 2 ∈ J) :
    (5 ::ₘ 0 : Multiset ℕ) ≤ J ∧
    (if (4:ℕ)=0 then 3+2 ≤ (4:ℕ) else (4:ℕ)=4 ∧ ∃ z ∈ J-(5 ::ₘ 0), 3+2 ≤ z) ∧
    ((2 ::ₘ 5 ::ₘ 0 : Multiset ℕ) ≤ J ∧
    (if (4:ℕ)=0 then 3+2 ≤ (4:ℕ) else (4:ℕ)=4 ∧ ∃ z ∈ J-(2 ::ₘ 5 ::ₘ 0), 3+2 ≤ z)) := by
  have f := Multiset.count_pos.mp (show 0 < J.count 5 by omega)
  refine ⟨by simpa using f,?_,pair c f (by decide),?_⟩
  all_goals
    rw [if_neg (by decide : (4:ℕ) ≠ 0)]
    refine ⟨rfl,5,Multiset.count_pos.mp ?_,by decide⟩
    rw [Multiset.count_sub]
    simp
    all_goals omega

set_option maxHeartbeats 3000000 in
theorem solve {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : 3 + I.sum = 2*(I.card + J.card + 2)) (sy : 4 + J.sum = 3 + I.sum)
    (cx : 2 ∈ I) (cy : J.count 2 = 1) (th : J.count 3 ≤ 1)
    (mx : ∃ i ∈ I, 5 ≤ i) (my : ∃ j ∈ J, 5 ≤ j) : P 3 4 I J := by
  have i1 : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have j1 : ∀ j ∈ J, 1 ≤ j := fun j h => Nat.le_trans (by decide) (hj j h)
  have c := Multiset.count_pos.mp (show 0 < J.count 2 by omega)
  have pay : (∃ j ∈ J, 6 ≤ j) ∨
      ((2 ::ₘ 5 ::ₘ 0 : Multiset ℕ) ≤ J ∧
      (if (4:ℕ)=0 then 1+2 ≤ (4:ℕ) else (4:ℕ)=4 ∧ ∃ z ∈ J-(2 ::ₘ 5 ::ₘ 0), 1+2 ≤ z)) := by
    obtain ⟨j,hj',k⟩ := my
    by_cases q : 6 ≤ j
    · exact Or.inl ⟨j,hj',q⟩
    obtain rfl : j=5 := by omega
    right
    refine ⟨pair c hj' (by decide),?_⟩
    have u : 2 ≤ I.card := by
      obtain ⟨i,he,v⟩ := mx
      have := Multiset.card_le_card (pair cx he (by omega))
      simpa using this
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem c
    obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem
      ((Multiset.mem_cons.mp hj').resolve_left (by decide))
    have g := spare (K:=L) (by simp only [Multiset.sum_cons,Multiset.card_cons] at sx sy; omega)
    simpa using g
  by_contra no
  have four : 4 ∉ I := by
    intro h
    rcases pay with n|n
    · exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withFour) (low mx (pair cx h (by decide)) (by simp) (by decide) (by decide) (by decide))
        (low n (by simpa using c) (by simp) (by decide) (by decide) (by decide)) (by decide))
    · exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withFourL) (low mx (pair cx h (by decide)) (by simp) (by decide) (by decide) (by decide)) n (by decide))
  have two : 2 ≤ I.count 2 → (∀ i ∈ I, i ≤ 6) ∧ (∀ j ∈ J, j ≤ 5) := by
    intro h
    rcases pay with n|n
    · exact False.elim (no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withTwo) (low mx (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.twins h) (by simp) (by decide) (by decide) (by decide))
        (low n (by simpa using c) (by simp) (by decide) (by decide) (by decide)) (by decide)))
    constructor
    · intro i he
      by_contra q
      have m : ∃ z ∈ I, 7 ≤ z := ⟨i,he,by omega⟩
      exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withTwoL) (low m (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.twins h) (by simp) (by decide) (by decide) (by decide)) n (by decide))
    intro j he
    by_contra q
    have m : ∃ z ∈ J, 6 ≤ z := ⟨j,he,by omega⟩
    exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withTwo) (low mx (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.twins h) (by simp) (by decide) (by decide) (by decide))
        (low m (by simpa using c) (by simp) (by decide) (by decide) (by decide)) (by decide))
  have three : 1 ≤ I.count 3 → (∀ i ∈ I, i ≤ 5) ∧ (∀ j ∈ J, j ≤ 5) := by
    intro h
    rcases pay with n|n
    · exact False.elim (no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withThree) (low mx (pair cx (Multiset.count_pos.mp h) (by decide)) (by simp) (by decide) (by decide) (by decide))
        (low n (by simpa using c) (by simp) (by decide) (by decide) (by decide)) (by decide)))
    constructor
    · intro i he
      by_contra q
      have m : ∃ z ∈ I, 6 ≤ z := ⟨i,he,by omega⟩
      exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withThreeL) (low m (pair cx (Multiset.count_pos.mp h) (by decide)) (by simp) (by decide) (by decide) (by decide)) n (by decide))
    intro j he
    by_contra q
    have m : ∃ z ∈ J, 6 ≤ z := ⟨j,he,by omega⟩
    exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy withThree) (low mx (pair cx (Multiset.count_pos.mp h) (by decide)) (by simp) (by decide) (by decide) (by decide))
        (low m (by simpa using c) (by simp) (by decide) (by decide) (by decide)) (by decide))
  have extra : 4 ∈ J → I.count 2 ≤ 1 ∧ I.count 3 ≤ 1 := by
    intro h
    constructor
    · by_contra q
      have h' : 2 ≤ I.count 2 := by omega
      exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy doubleTwo) (low mx (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.twins h') (by simp) (by decide) (by decide) (by decide))
        (low my (by simpa using h) (by simp) (by decide) (by decide) (by decide)) (by decide))
    by_contra q
    have h' : 2 ≤ I.count 3 := by omega
    exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy doubleLow) (low mx (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.twins h') (by simp) (by decide) (by decide) (by decide))
      (low my (pair c h (by decide)) (by simp) (by decide) (by decide) (by decide)) (by decide))
  have twice : 2 ≤ J.count 5 → I.count 2 ≤ 2 ∧ I.count 3 ≤ 2 := by
    intro h
    obtain ⟨v,w,z⟩ := twoFive h c
    constructor
    · by_contra q
      have h' : 3 ≤ I.count 2 := by omega
      exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy threeTwo) (low mx (rep3 h') (by simp) (by decide) (by decide) (by decide))
        ⟨v,w⟩ (by decide))
    by_contra q
    have h' : 3 ≤ I.count 3 := by omega
    exact no ((insertSphere @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl) ih i1 j1 sx sy threeLow) (low mx (rep3 h') (by simp) (by decide) (by decide) (by decide))
      z (by decide))
  exact no (finish hi hj sx sy cx cy th mx my four two three extra twice)

end ThreeFour

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro I J ih hi hj sx sy cx cy th mx my
  exact ThreeFour.solve ih hi hj sx sy cx cy th mx my
