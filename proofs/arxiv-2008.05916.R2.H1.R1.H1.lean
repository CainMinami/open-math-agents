import OMAReductions.R_arxiv_2008_05916_R2_H1_R1

/-!
Expected normalized traces of bounded Toeplitz–Hankel words.
Known result from S. S. Mukherjee, https://arxiv.org/pdf/2008.05916v2,
Proposition 2.1, Theorems 3.1 and 3.2 in §§3.1–3.3. This concerns star moments,
not convergence of the empirical eigenvalue measures.

The main term counts all labelings of a noncrossing pairing, even if
some labels coincide. To bound the error, group circuits by the equality
patterns of their differences and sums. If every difference can vary on
its own, the two occurrences of each difference delimit a shifted segment.
The sums detect the boundary and interior of this segment separately.
This forces the same pairing for both labels and excludes crossings.
The remaining patterns save at least one coordinate in the count.

The circuit expansion and bounds are adapted from my companion
fourth moment proof for arxiv-2008.05916.R2.H1.R1.H2.
-/
open Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace CircularMean

variable {m n : ℕ}
abbrev Circuit (m n : ℕ) := Fin (m+1) → Fin n

def next (j : Fin (m+1)) : Fin (m+1) :=
  if h : j.val < m then ⟨j.val+1, by omega⟩ else 0

/-- False denotes an oriented difference, true an unoriented sum. -/
def link (w : Fin (m+1) → Bool) (v : Circuit m n) (j : Fin (m+1)) (t : Bool) : ℤ :=
  let a : ℤ := (v j).val + 1
  let b : ℤ := (v (next j)).val + 1
  if t then a+b else if w j then b-a else a-b

variable (w : Fin (m+1) → Bool)

private lemma propagate {v u : Circuit m n} (t : Bool)
    (eq : ∀ j, link w v j t = link w u j t)
    (j : Fin (m+1)) (atj : v j = u j) : v = u := by
  have all (i : Fin (m+1)) : v i = u i ↔ v 0 = u 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e := eq i.castSucc
      have hn : next i.castSucc = i.succ := by simp [next,i.isLt,Fin.ext_iff]
      rw [← ih]
      unfold link at e
      rw [hn] at e
      cases t <;> cases b : w i.castSucc <;> simp [b] at e <;> simp only [Fin.ext_iff] <;> omega
  exact funext fun i => (all i).mpr ((all j).mp atj)

def digit (v : Circuit m n) (j : Fin (m+1)) (t : Bool) : Fin (4*n) :=
  ⟨(link w v j t + n).toNat, by
    have h := (v j).isLt
    have k := (v (next j)).isLt
    dsimp only [link]
    split_ifs <;> omega⟩

private lemma digit_eq {v u : Circuit m n} {j : Fin (m+1)} {t : Bool}
    (h : digit w v j t = digit w u j t) : link w v j t = link w u j t := by
  have lo (x : Circuit m n) : 0 ≤ link w x j t + n := by
    have a := (x j).isLt
    have b := (x (next j)).isLt
    dsimp only [link]
    split_ifs <;> omega
  have hh := congrArg Fin.val h
  change (link w v j t + n).toNat = (link w u j t + n).toNat at hh
  have := lo v
  have := lo u
  omega

abbrev Pairing {k : ℕ} (b : Fin k → Bool) :=
  { f : Fin k → Fin k //
    (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) ∧ (∀ i, b (f i) ≠ b i) ∧
    (∀ i j, i < j → j < f i → i < f j ∧ f j < f i) }

def fits (v : Circuit m n) (f : Pairing w) : Prop :=
  ∀ i t, link w v (f.val i) t = link w v i t

section Tree
variable {w} (f : Pairing w)

def starts := univ.filter fun i => i < f.val i

private lemma twice : (starts f).card * 2 = m+1 := by
  have eq : (starts f).card = (univ.filter fun i => ¬i < f.val i).card := by
    apply card_bij (fun i _ => f.val i)
    · intro i hi
      simp only [starts,mem_filter,mem_univ,true_and] at hi ⊢
      rw [f.property.1]
      exact not_lt.mpr hi.le
    · exact fun _ _ _ _ e => Function.Involutive.injective f.property.1 e
    · intro i hi
      simp only [mem_filter,mem_univ,true_and] at hi
      refine ⟨f.val i, ?_, f.property.1 i⟩
      simp only [starts,mem_filter,mem_univ,true_and,f.property.1]
      exact lt_of_le_of_ne (le_of_not_gt hi) (f.property.2.1 i)
  have h := card_filter_add_card_filter_not (s := univ) (fun i => i < f.val i)
  rw [card_univ,Fintype.card_fin] at h
  unfold starts at *
  omega

private lemma back (v : Circuit m n) : fits w v f ↔
    ∀ i, v (f.val i) = v (next i) ∧ v (next (f.val i)) = v i := by
  constructor
  · intro h i
    have a := h i false
    have b := h i true
    have c := f.property.2.2.1 i
    simp only [link,Bool.false_eq_true,ite_false,ite_true] at a b
    simp only [Fin.ext_iff]
    cases e : w i <;> cases d : w (f.val i) <;> simp [d,e] at a c <;> omega
  · intro h i t
    have c := f.property.2.2.1 i
    simp only [link,(h i).1,(h i).2]
    cases e : w i <;> cases d : w (f.val i) <;> simp [d,e] at c ⊢ <;>
      split <;> omega

-- The stack of open pairs just before visiting i.
def stackAt (i : Fin (m+1)) := univ.filter fun j => j < i ∧ i ≤ f.val j

private lemma stackNext (i j : Fin (m+1)) :
    j ∈ stackAt f (next i) ↔ j ≤ i ∧ i < f.val j := by
  rw [stackAt, mem_filter, and_iff_right (mem_univ _)]
  unfold next
  split <;> simp only [Fin.lt_def,Fin.le_def,Fin.val_zero] <;> omega

private lemma pop (i : Fin (m+1)) : stackAt f (next (f.val i)) = stackAt f i := by
  ext j
  rw [stackNext]
  simp only [stackAt,mem_filter,mem_univ,true_and]
  have nc := f.property.2.2.2
  constructor
  · rintro ⟨le,lt⟩
    rcases le.eq_or_lt with e|l
    · rw [e,f.property.1] at lt
      rw [e,f.property.1]
      exact ⟨lt,le_rfl⟩
    have k := nc j (f.val i) l lt
    rw [f.property.1] at k
    exact ⟨k.1,k.2.le⟩
  · rintro ⟨lt,le⟩
    rcases le.eq_or_lt with e|l
    · rw [e,f.property.1]
      rw [e] at lt
      exact ⟨le_rfl,lt⟩
    have k := nc j i lt l
    exact ⟨k.1.le,k.2⟩

private lemma treeCount (n : ℕ) :
    (univ.filter fun v : Circuit m n => fits w v f).card = n ^ ((starts f).card+1) := by
  let A := Option ↥(starts f)
  let idx : A → Finset (Fin (m+1))
    | none => ∅
    | some i => stackAt f (next i.val)
  have peak (i : ↥(starts f)) : i.val ∈ idx (some i) :=
    (stackNext f i.val i.val).mpr ⟨le_rfl,(mem_filter.mp i.property).2⟩
  have inj : Function.Injective idx := by
    rintro (_|i) (_|j) h
    · rfl
    · have k := peak j
      rw [← h] at k
      exact (notMem_empty _ k).elim
    · have k := peak i
      rw [h] at k
      exact (notMem_empty _ k).elim
    · have a := peak i
      have b := peak j
      rw [h] at a
      rw [← h] at b
      exact congrArg some (Subtype.ext (le_antisymm ((stackNext f _ _).mp a).1
        ((stackNext f _ _).mp b).1))
  let code (v : Circuit m n) : A → Fin n
    | none => v 0
    | some i => v (next i.val)
  have card : (univ : Finset (A → Fin n)).card = n ^ ((starts f).card+1) := by
    simp [A]
  rw [← card]
  refine card_bij (fun v _ => code v) (fun _ _ => mem_univ _) ?_ ?_
  · intro v hv u hu e
    have a := (back f v).mp (mem_filter.mp hv).2
    have b := (back f u).mp (mem_filter.mp hu).2
    funext j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      cases j using Fin.cases with
      | zero => exact congrFun e none
      | succ i =>
        have h : next i.castSucc = i.succ := by simp [next,i.isLt,Fin.ext_iff]
        rw [← h]
        by_cases hi : i.castSucc < f.val i.castSucc
        · exact congrFun e (some ⟨i.castSucc,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
        rw [← (a _).1,← (b _).1]
        exact ih _ (lt_of_le_of_lt (le_of_not_gt hi) i.castSucc_lt_succ)
  · intro c _
    let g := Function.extend idx c (fun _ => c none)
    let v : Circuit m n := fun i => g (stackAt f i)
    have rev (i : Fin (m+1)) : v (next (f.val i)) = v i := congrArg g (pop f i)
    refine ⟨v,mem_filter.mpr ⟨mem_univ _,(back f v).mpr (fun i =>
      ⟨by simpa only [f.property.1] using (rev (f.val i)).symm,rev i⟩)⟩,?_⟩
    have z : stackAt f 0 = ∅ := by ext; simp [stackAt]
    funext i
    cases i with
    | none =>
      change g (stackAt f 0) = c none
      rw [z]
      exact inj.extend_apply c _ none
    | some i => exact inj.extend_apply c _ (some i)
end Tree

-- Vary a single paired difference. On the arc after a up to and
-- including b, the shift exceeds the initial shift by d (signed).
-- Everywhere else it equals the initial shift.
private lemma shift (u v : Circuit m n) (a b : Fin (m+1)) (ab : a < b)
    (same : ∀ j, j ≠ a → j ≠ b → link w u j false = link w v j false)
    (du : link w u a false = link w u b false)
    (dv : link w v a false = link w v b false)
    (diff : link w u a false ≠ link w v a false)
    (ys : ∀ i j, link w u i true = link w u j true ↔ link w v i true = link w v j true) :
    w b ≠ w a ∧
    (∀ j, link w u a true = link w u j true → j = a ∨ j = b) ∧
    (∀ i j, a < i → i < b → link w u i true = link w u j true → a < j ∧ j < b) := by
  let D (j : Fin (m+1)) : ℤ := (u j).val - (v j).val
  have step (j : Fin (m+1)) (ja : j ≠ a) (jb : j ≠ b) : D (next j) = D j := by
    have e := same j ja jb
    unfold D
    cases h : w j <;> simp [link,h] at e <;> omega
  let d := D (next a) - D 0
  let e := D (next b) - D 0
  have val (i : Fin (m+1)) : D i = D 0 + (if i ≤ a then 0 else if i ≤ b then d else e) := by
    induction i using Fin.induction with
    | zero => rw [if_pos (Fin.zero_le _),add_zero]
    | succ i ih =>
      have h : next i.castSucc = i.succ := by simp [next,i.isLt,Fin.ext_iff]
      rw [← h]
      have hi : i.succ.val = i.castSucc.val + 1 := rfl
      by_cases ha : i.castSucc = a
      · rw [ha]
        have ha' : next a = i.succ := ha ▸ h
        rw [if_neg (by omega),if_pos (by omega)]
        unfold d
        omega
      by_cases hb : i.castSucc = b
      · rw [hb]
        have hb' : next b = i.succ := hb ▸ h
        rw [if_neg (by omega),if_neg (by omega)]
        unfold e
        omega
      rw [step _ ha hb,ih,h]
      split_ifs <;> omega
  have ze : e = 0 := by
    have z : next (Fin.last m) = 0 := by simp [next]
    have l := val (Fin.last m)
    have last : (Fin.last m).val = m := rfl
    by_cases h : Fin.last m = b
    · unfold e
      rw [← h,z,sub_self]
    have r := step (Fin.last m) (by omega) h
    rw [z] at r
    rw [if_neg (by omega),if_neg (by omega)] at l
    omega
  have p : D a = D 0 := by simpa using val a
  have q : D b = D 0 + d := by simpa [not_le.mpr ab] using val b
  have r : D (next b) = D 0 := sub_eq_zero.mp ze
  have nz : d ≠ 0 := by
    unfold d D at *
    cases h : w a <;> simp [link,h] at diff <;> omega
  have opposite : w b ≠ w a := by
    intro h
    unfold d D at *
    cases k : w a <;> simp [link,h,k] at du dv <;> omega
  let S (i : Fin (m+1)) : ℤ := D i + D (next i) - 2 * D 0
  have mark (i : Fin (m+1)) :
      S i = if i = a ∨ i = b then d else if a < i ∧ i < b then 2*d else 0 := by
    unfold S
    by_cases ha : i = a
    · rw [if_pos (Or.inl ha),ha,p]
      unfold d
      omega
    by_cases hb : i = b
    · rw [if_pos (Or.inr hb),hb,q,r]
      omega
    rw [step _ ha hb]
    have h := val i
    split_ifs at h ⊢ <;> omega
  have eq (i j : Fin (m+1)) (h : link w u i true = link w u j true) : S i = S j := by
    have k := (ys i j).mp h
    unfold S D
    simp only [link,ite_true] at h k
    omega
  refine ⟨opposite,?_,?_⟩
  · intro j h
    have k := eq a j h
    rw [mark,mark,if_pos (Or.inl rfl)] at k
    split_ifs at k <;> omega
  · intro i j hi hj h
    have k := eq i j h
    rw [mark,mark,if_neg (show ¬(i = a ∨ i = b) by omega),if_pos ⟨hi,hj⟩] at k
    split_ifs at k <;> omega

abbrev Pattern (m : ℕ) := Bool → Fin (m+1) → Fin (m+1)

def mask (v : Circuit m n) : Pattern m := fun t i =>
  Function.invFun (fun j => link w v j t) (link w v i t)

private lemma readMask (v : Circuit m n) (t : Bool) (i : Fin (m+1)) :
    link w v (mask w v t i) t = link w v i t :=
  Function.invFun_eq (f := fun j => link w v j t) ⟨i,rfl⟩

private lemma mask_eq (v : Circuit m n) (t : Bool) (i j : Fin (m+1)) :
    mask w v t i = mask w v t j ↔ link w v i t = link w v j t := by
  constructor
  · intro h
    exact (readMask w v t i).symm.trans ((congrArg (fun k => link w v k t) h).trans
      (readMask w v t j))
  · intro h
    unfold mask
    rw [h]

def repeated (v : Circuit m n) :=
  ∀ t i, ∃ j, j ≠ i ∧ link w v i t = link w v j t

def regular (v : Circuit m n) :=
  ∃ f : Pairing w, ∀ t i j, link w v i t = link w v j t ↔ j = i ∨ j = f.val i

def bad (n : ℕ) := univ.filter fun v : Circuit m n => repeated w v ∧ ¬regular w v

def half (m : ℕ) := (m+2)/2

private lemma doubles (r : Fin (m+1) → Fin (m+1))
    (rep : ∀ i, ∃ j, j ≠ i ∧ r i = r j)
    (many : half m ≤ (univ.image r).card) :
    (univ.image r).card = half m ∧
    ∀ i j k, j ≠ i → r i = r j → r i = r k → k = i ∨ k = j := by
  let s := univ.image r
  let F (b : Fin (m+1)) := univ.filter fun i => r i = b
  have low (b) (hb : b ∈ s) : 2 ≤ (F b).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨j,hj,e⟩ := rep i
    have sub : ({j,i} : Finset _) ⊆ F (r i) := by simp [Finset.subset_iff,F,e]
    simpa [hj] using card_le_card sub
  have total : ∑ b ∈ s, (F b).card = m+1 := by
    unfold F s
    rw [← card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem r hi),card_univ,
      Fintype.card_fin]
  have le := sum_le_sum low
  rw [total,sum_const,smul_eq_mul] at le
  change half m ≤ s.card at many
  unfold half at many
  refine ⟨show s.card = (m+2)/2 by omega,?_⟩
  intro i j k hj e a
  by_contra hk
  have sub : ({k,j,i} : Finset _) ⊆ F (r i) := by simp [Finset.subset_iff,F,e,a.symm.trans e]
  have h3 : 3 ≤ (F (r i)).card := by
    simpa [hj,show k ≠ i by tauto,show k ≠ j by tauto] using card_le_card sub
  have lt := sum_lt_sum low ⟨r i,mem_image_of_mem _ (mem_univ i),h3⟩
  rw [total,sum_const,smul_eq_mul] at lt
  omega

def family (n : ℕ) (p : Pattern m) := (bad w n).filter fun v => mask w v = p

private lemma matchAt {p : Pattern m} {v : Circuit m n} (h : v ∈ family w n p)
    (t : Bool) (i j : Fin (m+1)) : p t i = p t j ↔ link w v i t = link w v j t := by
  rw [← (mem_filter.mp h).2,mask_eq]

def freeAt (n : ℕ) (p : Pattern m) (i : Fin (m+1)) : Prop :=
  ∃ u ∈ family w n p, ∃ v ∈ family w n p, link w u i false ≠ link w v i false ∧
    ∀ j, p false j ≠ p false i → link w u j false = link w v j false

private lemma rigid (p : Pattern m) (v : Circuit m n) (hv : v ∈ family w n p)
    (rep : ∀ t i, ∃ j, j ≠ i ∧ p t i = p t j)
    (two : ∀ i j k, j ≠ i → p false i = p false j → p false i = p false k → k = i ∨ k = j)
    (free : ∀ i, freeAt w n p i) : regular w v := by
  choose f ne eq using rep false
  have inv (i) : f (f i) = i :=
    ((two (f i) i (f (f i)) (ne i).symm (eq i).symm (eq (f i)))).resolve_left (ne (f i))
  have arc (i) (hi : i < f i) :
      w (f i) ≠ w i ∧
      (∀ j, p true i = p true j ↔ j = i ∨ j = f i) ∧
      (∀ j k, i < j → j < f i → p true j = p true k → i < k ∧ k < f i) := by
    obtain ⟨x,hx,y,hy,diff,same⟩ := free i
    have h := shift w x y i (f i) hi
      (fun j ji jf => same j (fun e => (two i (f i) j (ne i) (eq i) e.symm).elim ji jf))
      ((matchAt w hx _ _ _).mp (eq i)) ((matchAt w hy _ _ _).mp (eq i)) diff
      (fun j k => (matchAt w hx _ _ _).symm.trans (matchAt w hy _ _ _))
    have t (j) (e : p true i = p true j) := h.2.1 j ((matchAt w hx _ _ _).mp e)
    refine ⟨h.1,fun j => ⟨t j,?_⟩,fun j k a b e => h.2.2 j k a b ((matchAt w hx _ _ _).mp e)⟩
    rintro (rfl|rfl)
    · rfl
    · obtain ⟨k,hk,e⟩ := rep true i
      rwa [← (t k e).resolve_left hk]
  have both (i) : w (f i) ≠ w i ∧ (∀ j, p true i = p true j ↔ j = i ∨ j = f i) := by
    rcases (ne i).lt_or_gt with hi|hi
    · have h := arc (f i) (by rwa [inv])
      rw [inv] at h
      have e := (h.2.1 i).mpr (Or.inr rfl)
      exact ⟨h.1.symm,fun j => by rw [← e, h.2.1, or_comm]⟩
    exact ⟨(arc i hi).1,(arc i hi).2.1⟩
  have nc (i j) (a : i < j) (b : j < f i) :=
    (arc i (a.trans b)).2.2 j (f j) a b ((both j).2 _ |>.mpr (Or.inr rfl))
  refine ⟨⟨f,inv,ne,fun i => (both i).1,nc⟩,?_⟩
  intro t i j
  rw [← matchAt w hv]
  cases t
  · refine ⟨two i (f i) j (ne i) (eq i),?_⟩
    rintro (rfl|rfl)
    · rfl
    · exact eq i
  · exact (both i).2 j

-- Every exceptional family can drop enough coordinates to leave at
-- most ceil(length/2) entries including the initial vertex.
private lemma compress (p : Pattern m) (v : Circuit m n) (hv : v ∈ family w n p) :
    ∃ S : Finset (Fin (m+1)), S.card + 1 ≤ half m ∧
      ∀ x ∈ family w n p, ∀ y ∈ family w n p,
      (∀ j ∈ S, link w x j false = link w y j false) →
      ∀ j, link w x j false = link w y j false := by
  obtain ⟨hr,hbad⟩ := (mem_filter.mp (mem_filter.mp hv).1).2
  have rep (t i) : ∃ j, j ≠ i ∧ p t i = p t j := by
    obtain ⟨j,h,e⟩ := hr t i
    exact ⟨j,h,(matchAt w hv _ _ _).mpr e⟩
  let s := univ.image (p false)
  have read {x : Circuit m n} (hx : x ∈ family w n p) (j) :
      link w x (p false j) false = link w x j false := by
    rw [← (mem_filter.mp hx).2,readMask]
  have all {x y : Circuit m n} (hx : x ∈ family w n p) (hy : y ∈ family w n p) (j)
      (h : link w x (p false j) false = link w y (p false j) false) :
      link w x j false = link w y j false := by rwa [read hx, read hy] at h
  have mem (j) : p false j ∈ s := mem_image_of_mem _ (mem_univ _)
  by_cases h : half m ≤ s.card
  · obtain ⟨size,two⟩ := doubles _ (rep false) h
    have no : ¬∀ i, freeAt w n p i := fun free => hbad (rigid w p v hv rep two free)
    obtain ⟨i,hi⟩ := not_forall.mp no
    refine ⟨s.erase (p false i),by rw [card_erase_add_one (mem i)]; exact size.le,?_⟩
    intro x hx y hy same j
    have other (k) (hk : p false k ≠ p false i) :=
      all hx hy k (same _ (mem_erase.mpr ⟨hk,mem k⟩))
    by_cases e : p false j = p false i
    · rw [(matchAt w hx _ _ _).mp e,(matchAt w hy _ _ _).mp e]
      exact Classical.byContradiction fun ne => hi ⟨x,hx,y,hy,ne,other⟩
    exact other j e
  exact ⟨s,Nat.lt_of_not_ge h,fun x hx y hy same j => all hx hy j (same _ (mem j))⟩

private lemma countFamily (hn : 0 < n) (p : Pattern m) :
    (family w n p).card ≤ (4*n)^(half m) := by
  rcases (family w n p).eq_empty_or_nonempty with h|⟨v,hv⟩
  · simp [h]
  obtain ⟨S,size,det⟩ := compress w p v hv
  let code (x : ↥(family w n p)) : (↥S → Fin (4*n)) × Fin n :=
    (fun i => digit w x.val i.val false,x.val 0)
  have inj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    refine propagate w false (det _ x.property _ y.property ?_) 0 (congrArg Prod.snd h)
    exact fun j hj => digit_eq w (congrFun (congrArg Prod.fst h) ⟨j,hj⟩)
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin] at le
  refine le.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega : 4*n > 0) size))
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

private lemma count (hn : 0 < n) :
    (bad w n).card ≤ Fintype.card (Pattern m) * (4*n)^(half m) := by
  rw [card_eq_sum_card_fiberwise (f := mask w) (t := univ) (fun _ _ => mem_univ _)]
  simpa only [sum_const,card_univ,smul_eq_mul] using!
    (sum_le_sum (s := univ) (fun p _ => countFamily w hn p))

abbrev Key := ℤ ⊕ ℤ
abbrev Place (m : ℕ) := Fin (m+1) × Bool

def key (v : Circuit m n) (p : Place m) : Key :=
  if p.2 then .inr (link w v p.1 true) else .inl (link w v p.1 false)

private lemma same_key {u v : Circuit m n} {p z : Place m} :
    key w u p = key w v z ↔ p.2 = z.2 ∧ link w u p.1 p.2 = link w v z.1 p.2 := by
  obtain ⟨j,b⟩ := p
  obtain ⟨k,c⟩ := z
  cases b <;> cases c <;> simp [key]

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (Z : Key → Ω → ℝ)

def monoTerm (v : Circuit m n) (ω : Ω) : ℝ := ∏ p, Z (key w v p) ω
variable {Z} (mz : ∀ i, Measurable (Z i)) (ind : iIndepFun Z volume)
section Trace
open Matrix

private lemma consSum (f : Circuit m n → ℂ) :
    (∑ v, f v) = ∑ a : Fin n, ∑ u : Fin m → Fin n, f (Fin.cons a u) := by
  let e := Fin.consEquiv (n := m) (fun _ => Fin n)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

private lemma path (A : Bool → Matrix (Fin n) (Fin n) ℂ) (l : List Bool) (b : Bool)
    (a z : Fin n) :
    ((b :: l).map A).prod a z =
      ∑ u : Fin l.length → Fin n, ∏ j : Fin (l.length+1),
        A ((b :: l).get j) ((Fin.cons a u : Fin (l.length + 1) → Fin n) j) ((Fin.snoc u z : Fin (l.length + 1) → Fin n) j) := by
  induction l generalizing a b with
  | nil =>
    simp [Fin.snoc_zero]
  | cons c l ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    simp only [List.length_cons]
    rw [consSum]
    apply sum_congr rfl
    intro x _
    rw [ih, Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    conv_rhs => rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
    simp

private lemma closePath (a : Fin n) (u : Fin m → Fin n) (j : Fin (m+1)) :
    (Fin.snoc u a : Fin (m+1) → Fin n) j = (Fin.cons a u : Fin (m+1) → Fin n) (next j) := by
  cases j using Fin.lastCases with
  | last => simp [next]
  | cast i =>
    have hn : next i.castSucc = i.succ := by simp [next,i.isLt,Fin.ext_iff]
    rw [hn, Fin.snoc_castSucc, Fin.cons_succ]

private lemma traceSum (A : Bool → Matrix (Fin n) (Fin n) ℂ) (l : List Bool) (b : Bool) :
    ((b :: l).map A).prod.trace =
      ∑ v : Circuit l.length n, ∏ j : Fin (l.length+1),
        A ((b :: l).get j) (v j) (v (next j)) := by
  rw [Matrix.trace,consSum]
  apply sum_congr rfl
  intro a _
  change ((b :: l).map A).prod a a = _
  rw [path]
  simp_rw [closePath]

def matrixAt (Z : Key → Ω → ℝ) (n : ℕ) (ω : Ω) (b : Bool) :=
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    (((1 / Real.sqrt (n : ℝ)) *
      (Z (.inl (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ))) ω *
       Z (.inr (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ))) ω) : ℝ) : ℂ)
  if b then Mᴴ else M

def scale (m n : ℕ) : ℝ := 1 / (n:ℝ) * (1 / Real.sqrt (n:ℝ))^(m+1)

def traceVar (Z : Key → Ω → ℝ) (n : ℕ) (word : List Bool) (ω : Ω) :=
  (1 / (n:ℝ)) * ((word.map (matrixAt Z n ω)).prod.trace).re

omit [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma entry (ω : Ω) (v : Circuit m n) (j : Fin (m+1)) :
    matrixAt Z n ω (w j) (v j) (v (next j)) =
    (((1 / Real.sqrt (n:ℝ)) * ∏ t : Bool, Z (key w v (j,t)) ω : ℝ) : ℂ) := by
  rw [Fintype.prod_bool]
  cases h : w j <;> simp [matrixAt,key,link,h] <;> ring_nf <;> simp

omit [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma expand (ω : Ω) (l : List Bool) (b : Bool) :
    traceVar Z n (b::l) ω =
      scale l.length n * ∑ v : Circuit l.length n, monoTerm (b::l).get Z v ω := by
  let W : Fin (l.length+1) → Bool := (b::l).get
  unfold traceVar scale
  rw [traceSum,Complex.re_sum,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  change (∏ j, matrixAt Z n ω (W j) (v j) (v (next j))).re = _
  simp_rw [entry W]
  rw [← Complex.ofReal_prod, Complex.ofReal_re, prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,monoTerm,Fintype.prod_prod_type]
end Trace

def bound (m : ℕ) (B : ℝ) := |B| ^ ((m+1)*2)

variable {B : ℝ} (hb : ∀ i ω, |Z i ω| ≤ B)

include hb in
omit [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma mono_bound (v : Circuit m n) (ω : Ω) :
    ‖monoTerm w Z v ω‖ ≤ bound m B := by
  unfold monoTerm
  rw [norm_prod]
  calc
    _ ≤ ∏ _p : Place m, |B| := by
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro p _
      rw [Real.norm_eq_abs]
      exact (hb _ _).trans (le_abs_self _)
    _ = _ := by simp [Place,bound]

include mz hb in
private lemma mono_int (v : Circuit m n) : Integrable (monoTerm w Z v) :=
  Integrable.of_bound
    (univ.measurable_prod (f := fun p => Z (key w v p)) (fun _ _ => mz _)).aestronglyMeasurable
      (bound m B) (Filter.Eventually.of_forall (mono_bound w hb v))

def keys (v : Circuit m n) := univ.image (key w v)
def fiber (v : Circuit m n) (i : Key) := univ.filter fun p => key w v p = i

include mz ind in
omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma factor (v : Circuit m n) :
    (∫ ω, monoTerm w Z v ω) =
      ∏ i ∈ keys w v, ∫ ω, (Z i ω) ^ (fiber w v i).card := by
  let A := keys w v
  let g (i : ↥A) (z : ℝ) := z ^ (fiber w v i.val).card
  have h : iIndepFun (fun i : ↥A => Z i.val) volume := ind.precomp Subtype.val_injective
  have exp (ω) : monoTerm w Z v ω = ∏ i : ↥A, g i (Z i.val ω) := by
    unfold monoTerm
    rw [← prod_fiberwise_of_maps_to' (t := A) (g := key w v)
      (fun i hi => mem_image_of_mem _ hi) (fun i => Z i ω)]
    simp only [prod_const]
    exact (prod_coe_sort A (fun i => (Z i ω) ^ (fiber w v i).card)).symm
  simp_rw [exp]
  rw [h.integral_fun_prod_comp (fun i => (mz i.val).aemeasurable)
      (f := g) (fun i => (measurable_id.pow_const _).aestronglyMeasurable)]
  exact prod_coe_sort A (fun i => ∫ ω, (Z i ω) ^ (fiber w v i).card)

variable (hz : ∀ i, (∫ ω, Z i ω) = 0) (hu : ∀ i, (∫ ω, (Z i ω)^2) = 1)

include mz ind hz in
omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma singleton_zero (v : Circuit m n) (no : ¬ repeated w v) :
    (∫ ω, monoTerm w Z v ω) = 0 := by
  unfold repeated at no
  push Not at no
  obtain ⟨t,i,hi⟩ := no
  have h : fiber w v (key w v (i,t)) = {(i,t)} := by
    ext ⟨j,b⟩
    simp only [fiber,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro e
      obtain ⟨rfl,k⟩ := (same_key w).mp e.symm
      exact Prod.ext (Classical.byContradiction fun ne => hi j ne k) rfl
    · exact congrArg _
  rw [factor w mz ind]
  apply prod_eq_zero (mem_image_of_mem _ (mem_univ (i,t)))
  simp [h,hz]

include mz ind hu in
omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma paired_one (v : Circuit m n) (hr : regular w v) :
    (∫ ω, monoTerm w Z v ω) = 1 := by
  obtain ⟨f,hf⟩ := hr
  rw [factor w mz ind]
  apply prod_eq_one
  intro k hk
  obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hk
  have h : fiber w v (key w v (i,t)) = {(f.val i,t),(i,t)} := by
    ext ⟨j,b⟩
    simp only [fiber,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    rw [eq_comm,same_key]
    simp only [Prod.mk.injEq,hf, @eq_comm Bool t b]
    tauto
  rw [h,card_pair (by simp [f.property.2.1 i])]
  exact hu _

def weight (v : Circuit m n) : ℝ := ∑ f : Pairing w, if fits w v f then (1:ℝ) else 0

include mz ind hz hu in
omit [IsProbabilityMeasure (volume : Measure Ω)] in
private lemma outside (v : Circuit m n) (good : v ∉ bad w n) :
    (∫ ω, monoTerm w Z v ω) = weight w v := by
  unfold weight
  by_cases rep : repeated w v
  · have hr : regular w v := by
      by_contra no
      exact good (mem_filter.mpr ⟨mem_univ _,rep,no⟩)
    rw [paired_one w mz ind hu v hr]
    obtain ⟨f,hf⟩ := hr
    have h : fits w v f := fun i t => ((hf t i _).mpr (Or.inr rfl)).symm
    rw [sum_eq_single_of_mem f (mem_univ _) ?_, if_pos h]
    intro g _ ne
    apply if_neg
    intro e
    apply ne
    exact Subtype.ext (funext fun i =>
      ((hf false i _).mp (e i false).symm).resolve_left (g.property.2.1 i))
  rw [singleton_zero w mz ind hz v rep]
  symm
  apply sum_eq_zero
  intro f _
  apply if_neg
  exact fun e => rep fun t i => ⟨f.val i,f.property.2.1 i,(e i t).symm⟩

private lemma mainTerm (hn : 0 < n) :
    scale m n * (∑ v : Circuit m n, weight w v) = (Fintype.card (Pairing w) : ℝ) := by
  unfold weight
  rw [sum_comm,Finset.mul_sum]
  have one (f : Pairing w) :
      scale m n * (∑ v : Circuit m n, if fits w v f then (1:ℝ) else 0) = 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,treeCount]
    have h : (0:ℝ) < n := by positivity
    have e : m+1 = 2*(starts f).card := by rw [mul_comm,twice]
    have sq : Real.sqrt n ^ (m+1) = (n:ℝ) ^ (starts f).card := by
      conv_lhs => rw [e,pow_mul,Real.sq_sqrt h.le]
    rw [scale, Nat.cast_pow,one_div_pow,sq,pow_succ (n:ℝ)]
    field_simp
  simp_rw [one]
  simp

def errorBound (w : Fin (m+1) → Bool) (B : ℝ) :=
  (Fintype.card (Pattern m) : ℝ) * 4 ^ half m *
    (bound m B + (Fintype.card (Pairing w) : ℝ))

include mz ind hz hu hb in
private lemma unscaled (hn : 0 < n) :
    ‖(∑ v : Circuit m n, ∫ ω, monoTerm w Z v ω) - ∑ v : Circuit m n, weight w v‖ ≤
      errorBound w B * (n:ℝ)^half m := by
  let D := bound m B + (Fintype.card (Pairing w) : ℝ)
  have dn : 0 ≤ D := by unfold D bound; positivity
  rw [← sum_sub_distrib,← sum_subset (subset_univ (bad w n))
    (fun v _ hv => sub_eq_zero.mpr (outside w mz ind hz hu v hv))]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _v ∈ bad w n, D := by
      apply sum_le_sum
      intro v _
      apply le_trans (norm_sub_le _ _)
      apply add_le_add
      · simpa using norm_integral_le_of_norm_le_const (μ := volume)
          (Filter.Eventually.of_forall (mono_bound w hb v))
      · unfold weight
        apply le_trans (norm_sum_le _ _)
        have h (f : Pairing w) : ‖if fits w v f then (1:ℝ) else 0‖ ≤ 1 := by
          split <;> simp
        simpa using sum_le_sum (s := univ) (fun f _ => h f)
    _ ≤ (Fintype.card (Pattern m) : ℝ) * (4*(n:ℝ))^(half m) * D := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count w hn) dn
    _ = _ := by rw [mul_pow]; unfold D errorBound; ring

private lemma decay (hn : 0 < n) (C : ℝ) (hc : 0 ≤ C) :
    scale m n * (C * (n:ℝ)^half m) ≤ C / Real.sqrt n := by
  have np : (0:ℝ) < n := by positivity
  have sq : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hn))
  have p : Real.sqrt n ^ (2*half m + 1) ≤ Real.sqrt n ^ (2+(m+1)) :=
    pow_le_pow_right₀ sq (by unfold half; omega)
  rw [pow_succ,pow_mul,pow_add,Real.sq_sqrt np.le] at p
  rw [scale,one_div_pow,div_mul_div_comm,mul_one,div_mul_eq_mul_div,one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left p hc

include mz ind hz hu hb in
private lemma approx (l : List Bool) (b : Bool) (hn : 0 < n) :
    ‖(∫ ω, traceVar Z n (b::l) ω) - (Fintype.card (Pairing (b::l).get) : ℝ)‖ ≤
      errorBound (b::l).get B / Real.sqrt n := by
  let W : Fin (l.length+1) → Bool := (b::l).get
  simp_rw [expand]
  rw [integral_const_mul, integral_finsetSum _ (fun v _ => mono_int W mz hb v)]
  erw [← mainTerm W hn,← mul_sub,norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ scale l.length n by unfold scale; positivity)]
  have pos : 0 ≤ errorBound W B := by unfold errorBound bound; positivity
  exact le_trans (mul_le_mul_of_nonneg_left (unscaled W mz ind hb hz hu hn)
    (by unfold scale; positivity)) (decay hn _ pos)

include mz ind hz hu hb in
private lemma limit (word : List Bool) :
    Tendsto (fun n : ℕ => ∫ ω, traceVar Z n word ω) atTop
      (nhds (Fintype.card (Pairing word.get) : ℝ)) := by
  cases word with
  | nil =>
    have card : Fintype.card (Pairing ([] : List Bool).get) = 1 := by
      let f : Pairing ([] : List Bool).get :=
        ⟨id,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
          fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
      exact Fintype.card_eq_one_iff.mpr ⟨f,fun g =>
        Subtype.ext (funext fun i => Fin.elim0 i)⟩
    rw [card,Nat.cast_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (n:ℝ) ≠ 0 := by positivity
    simp [traceVar,Matrix.trace_one,h]
  | cons b l =>
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop 0).mono fun n hn => approx mz ind hb hz hu l b hn) ?_
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end CircularMean
open CircularMean

theorem OMA.solution : OMA.R_arxiv_2008_05916_R2_H1_R1.H1 := by
  intro Ω _ _ x y B mx my ind _ _ bx byy ex ey word
  let Z : Key → Ω → ℝ := Sum.elim x y
  have mz : ∀ i, Measurable (Z i) := Sum.rec mx my
  have hb : ∀ i ω, |Z i ω| ≤ B := Sum.rec bx byy
  have hz : ∀ i, (∫ ω, Z i ω) = 0 := by
    rintro (a|a)
    · exact (ex a).1
    · exact (ey a).1
  have hu : ∀ i, (∫ ω, (Z i ω)^2) = 1 := by
    rintro (a|a)
    · exact (ex a).2
    · exact (ey a).2
  exact limit mz ind hb hz hu word
