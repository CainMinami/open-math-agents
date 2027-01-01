import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-!
# Disks for the marked induction

The two marked positions are the join and the required incidence.
Use cyclic tours of the local links and a rank for connectivity.
The two permutation checks use gp4's base-128 encoding, adapted
to the joining pair and the marked vertex. The disks come from
the gp11 boundary search, with the incidence model of xa1.
-/
/- Cyclic incidence lists with the base-128 permutation test
of gp4. The two distinguished pairs are the join and the mark. -/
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
    Finset.univ.val.map (d ∘ some)=(if x=0 then A else x ::ₘ A) ∧
    Finset.univ.val.map (t ∘ some)=(if y=0 then B else y ::ₘ B) ∧
    (if i.isSome then d i=x ∧ x ≠ 0 else x=0) ∧
    (if j.isSome then t j=y ∧ y ≠ 0 else y=0) ∧
    C none none ∧ C i j ∧ W L C


open Finset
theorem build {X Y : Axis} {x y a b e u v ranks : ℕ} {A B : List ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : turn X Y e (cuts (a::x::A) u)) (hf : front X Y ranks (cuts (a::x::A) u))
    (g : turn Y X e (cuts (b::y::B) v)) :
    T a b x y A B := by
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
  refine ⟨n,m,L,C,i,j,da,tb,?_,?_,?_,?_,mr 0 (by decide),mr 1 le_rfl,web⟩
  · rw [if_neg hx]; exact dA
  · rw [if_neg hy]; exact tB
  · exact show d i = x ∧ x ≠ 0 from ⟨by rw [de]; rfl,hx⟩
  · exact show t j = y ∧ y ≠ 0 from ⟨by rw [te]; rfl,hy⟩

def verify (D F : List ℕ) (e N r u v : ℕ) : Bool :=
  let S := cuts D u
  let X := axis N 0
  let Y := axis N 2
  turn X Y e S && front X Y r S && turn Y X e (cuts F v)

theorem proveTile {x y a b : ℕ} {A B : List ℕ} (e N r u v : ℕ)
    (h : verify (a::x::A) (b::y::B) e N r u v) (hx : x ≠ 0) (hy : y ≠ 0) :
    T a b x y A B := by
  simp only [verify,Bool.and_eq_true] at h
  exact build hx hy h.1.1 h.1.2 h.2


set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskYI : T 6 1 5 2 (↑([1,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 1 2+Multiset.replicate 5 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 1 2+Multiset.replicate 5 3 =
    (↑([2, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 8]) (B:=[2, 3, 3, 3, 3, 3]) 10 10985272254412409899984718543228446945668272758966784721952 34848 74598354280722545975329870568294040553895757824 206282771739375962545533476805430579976758100006
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBBI : T 14 1 5 2 (↑([1,1,1,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 1, 8]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553624399841756064037336022166427566788898336305334852295408812441703946436111041568 35685408 173815849319888279964844150628017627278411636226068646203834506153036800 387956809272052249320784685126603339585051826400570645992953341838360634
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBBK : T 12 1 5 2 (↑([1,1,1,10] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 1, 10]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553616989148044875800777491613633441788846084006596585988259200583137736897959363616 70353952 173491061256548301958436079264159204833573363315015493500594009033149440 387954707533780525951284636642677688618260680714873710940585924810244154
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBBM : T 10 1 5 2 (↑([1,1,1,12] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 1, 12]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553624399841756064037336022174090285503810594085039457542220258712131408168846689312 35718176 90670105095061536509264132158265454338387852664000813905169975575054336 387955545524552226634544310199474116333985860256026418403433693181116474
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBBP : T 7 1 5 2 (↑([1,1,1,15] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 1, 15]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893493153197111155662596297428598764123949080971279878956628235478911528547209436005408 35719200 90345317031683157036914519403860811217151336689349174366744845313640448 387739028799440664936065136706486421742129893707470284498124300114722874
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBEE : T 15 1 5 2 (↑([1,1,4,4] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 4, 4]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553624457568183310609669303224366370743292250125465050392541021410194898503053935648 34636832 311905221861984972693648482964994868360057300150053980977097774352829440 387958076310561264138087596523003142164098292380059684699307826445811770
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBEM : T 7 1 5 2 (↑([1,1,4,12] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 4, 12]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553624399785216957964427773746110903075664575676140987650849012912841787101800367136 34670624 145775813181555665369521175849175796558784203852932627262362449345513472 387955545524552226634544310376747931918563973187761605904776567149822010
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBEN : T 6 1 5 2 (↑([1,1,4,13] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 4, 13]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553624457568128042559395837533133923688880968386506664207390037700931779705168790560 35719200 90184299491849325324548519261907337810558143981624238501970454047623168 387954706317227674147196218204246149179754303504942396492222643136888890
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBII : T 7 1 5 2 (↑([1,1,8,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 8, 8]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553624457568128040874346141732106322379108508550092728566204283935684982822879167520 34670624 145775813181631134824892995141337387073647698216273449443286796131633152 387955548815561291271810887276234928128430675804014242476563565671350330
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskBL : T 6 1 5 2 (↑([1,1,11] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3 =
    (↑([3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 1, 11]) (B:=[3, 3, 3, 3, 3, 3, 3]) 12 13803925468018325309569334272006748346156880787626158745679535035974688 1116192 320971043634028621614057943464710545357388249611876698112 1082903447087805237325670762620146877425648289279644008494
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskEEJ : T 7 1 5 2 (↑([1,4,4,9] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[1, 4, 4, 9]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3]) 15 19893553624457509877193867595743111647467102049965658306067415865271820124905386609280032 35719200 90184299491849179055786828382760492669201976431530042862893435777976320 387954707546736341414291770660085623208051967916692482790216115887013946
    (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3400000 in
theorem diskFFFFFFFFF : T 10 1 5 2 (↑([5,5,5,5,5,5,5,5,5] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 19 3) := by
  rw [show Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 19 3 =
    (↑([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ) : Multiset ℕ) by decide +kernel]
  exact proveTile (A:=[5, 5, 5, 5, 5, 5, 5, 5, 5]) (B:=[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) 30 81047772702337564845552213474192792251284307299082767120504291162988030599623433904625794110754846518613010469485248707255689953149684165456511926633483664547880555014325294662688 3521841038656544 1138712093216627114581046587462778548364613991796099962583829972726132453574052824726968403004160836105148069449522151574658996516273117669099520 1419977519846482605685866925761777168452665288766666094051761299422527686550267624290151914231117317050133914374187202932079671640351807939805302
    (by decide +kernel) (by decide) (by decide)

end TK

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  exact ⟨TK.diskYI,
    TK.diskBBI,
    TK.diskBBK,
    TK.diskBBM,
    TK.diskBBP,
    TK.diskBEE,
    TK.diskBEM,
    TK.diskBEN,
    TK.diskBII,
    TK.diskBL,
    TK.diskEEJ,
    TK.diskFFFFFFFFF⟩
