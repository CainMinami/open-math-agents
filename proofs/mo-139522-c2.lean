import OMAStatements.S_mo_139522_c2

open Equiv Finset OMA.S_mo_139522_c2
namespace Grouping
variable {V : Type} [Fintype V] [DecidableEq V]
variable {s : Finset V} {p q : Perm V} {a x : V}

def box (s : Finset V) (p : Perm V) :=
  univ.filter fun q : Perm V => ∀ i, i ∉ s → q i = p i

@[simp] lemma mem_box : q ∈ box s p ↔ ∀ i, i ∉ s → q i = p i := by simp [box]
@[simp] lemma self_box : p ∈ box s p := by simp
@[simp] lemma full (p : Perm V) : box univ p = univ := by ext; simp
omit [Fintype V] in
@[simp] lemma first (p : Perm V) (a x : V) : child p a x a = p x := by simp [child]

lemma idx (ha : a ∈ s) (hq : q ∈ box s p) : p.symm (q a) ∈ s := by
  by_contra h
  have e := mem_box.mp hq _ h
  rw [apply_symm_apply] at e
  exact h ((q.injective e).symm ▸ ha)

lemma subbox (ha : a ∈ s) (hx : x ∈ s) :
    q ∈ box (s.erase a) (child p a x) ↔ q ∈ box s p ∧ p.symm (q a) = x := by
  have hfix : ∀ i, i ∉ s → child p a x i = p i := by
    intro i hi
    exact congrArg p (swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction))
  constructor
  · intro h
    refine ⟨mem_box.mpr fun i hi => ?_, ?_⟩
    · exact (mem_box.mp h i (by simp [hi])).trans (hfix i hi)
    · rw [mem_box.mp h a (by simp), first, symm_apply_apply]
  · rintro ⟨h, e⟩
    apply mem_box.mpr
    intro i hi
    by_cases he : i = a
    · subst i
      rw [first, ← e, apply_symm_apply]
    · have hn : i ∉ s := fun ht => hi (mem_erase.mpr ⟨he, ht⟩)
      exact (mem_box.mp h i hn).trans (hfix i hn).symm

variable {M : Type} [AddCommMonoid M]
lemma splitBox (ha : a ∈ s) (p : Perm V) (f : Perm V → M) :
    ∑ q ∈ box s p, f q = ∑ x ∈ s, ∑ q ∈ box (s.erase a) (child p a x), f q := by
  rw [← sum_fiberwise_of_maps_to (g := fun q : Perm V => p.symm (q a))
    (fun q h => idx ha (p := p) (q := q) h) f]
  refine sum_congr rfl fun x hx => ?_
  have e : {q ∈ box s p | p.symm (q a) = x} = box (s.erase a) (child p a x) := by
    ext q
    rw [mem_filter, subbox ha hx]
  rw [e]

lemma sizeBox (s : Finset V) (p : Perm V) : (box s p).card = s.card.factorial := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have h : box ∅ p = {p} := by ext q; simp [Equiv.ext_iff]
    simp [h]
  | @insert a s ha ih =>
    have h := splitBox (mem_insert_self a s) p (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, erase_insert ha, ih, card_insert_of_notMem ha] at h
    rw [h, card_insert_of_notMem ha, Nat.factorial_succ]

variable (B : SimpleGraph V) [DecidableRel B.Adj] (L : Plan V)

lemma good (s : Finset V) (p : Perm V) (a x : V) :
    let g := (hit B L s p a x).getD 1
    g (p x) = p (dest B L s p a x) ∧ (∀ i, i ∉ s → g (p i) = p i) ∧
      (∀ i j, B.Adj (g i) (g j) ↔ B.Adj i j) := by
  unfold dest hit
  split
  · simp
  · generalize L.headD [] = l
    induction l with
    | nil => simp [pick]
    | cons d ds ih =>
      rw [pick]
      dsimp only
      split
      · simpa using ‹_ ∧ _ ∧ _›
      · exact ih

@[simp] lemma center (s : Finset V) (p : Perm V) (a : V) : dest B L s p a a = a := by
  simp [dest]

lemma stays (s : Finset V) (p : Perm V) (a x : V) :
    dest B L s p a x = x ↔ hit B L s p a x = none := by
  by_cases e : x = a
  · simp [e, hit]
  · cases h : hit B L s p a x <;> simp [dest, h, Ne.symm e]

lemma routes (p : Perm V) (ha : a ∈ s) (hx : x ∈ s) :
    dest B L s p a x ∈ branches B L s p a := by
  simp only [branches, mem_filter]
  by_cases h : dest B L s p a x = x
  · rw [h]; exact ⟨hx,h⟩
  · have e : dest B L s p a x = a := by unfold dest at *; split at * <;> simp_all
    rw [e]; exact ⟨ha,center ..⟩

lemma mult_eq (p : Perm V) (a : V) (hx : x ∈ s) (he : dest B L s p a x = x) :
    mult B L s p a x = (s.filter fun i => dest B L s p a i = x).card
      := by
  unfold mult
  split
  · subst x; rfl
  · rename_i h
    · have e : (s.filter fun i => dest B L s p a i = x) = {x} := by
        ext i
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          unfold dest at hi
          split at hi
          · exact (h hi.symm).elim
          · exact hi
        · rintro rfl; exact ⟨hx,he⟩
      simp [e]

variable {t : List V}

def Valid (t : List V) (s : Finset V) := t.Nodup ∧ ∀ i ∈ t, i ∈ s

omit [Fintype V] in
lemma tailOK (h : Valid (a :: t) s) : a ∈ s ∧ Valid t (s.erase a) := by
  obtain ⟨hn, hm⟩ := h
  obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
  refine ⟨hm a (by simp), ht, fun i hi => mem_erase.mpr ⟨?_,hm i (by simp [hi])⟩⟩
  rintro rfl
  contradiction

lemma moved (ha : a ∈ s) (hx : x ∈ s) (q p : Perm V) :
    let g := (hit B L s p a x).getD 1
    g * q ∈ box (s.erase a) (child p a (dest B L s p a x)) ↔
      q ∈ box (s.erase a) (child p a x) := by
  have hd := (mem_filter.mp (routes B L p ha hx)).1
  let g := (hit B L s p a x).getD 1
  obtain ⟨he, hf, _⟩ := good B L s p a x
  have eq : ∀ i, i ∉ s → ((g * q) i = p i ↔ q i = p i) := by
    intro i hi
    change g (q i) = p i ↔ _
    exact (iff_of_eq (congrArg (g (q i) = ·) (hf i hi).symm)).trans g.injective.eq_iff
  simp only [subbox ha hd, subbox ha hx, mem_box, symm_apply_eq]
  apply and_congr
  · exact forall_congr' fun i => forall_congr' (eq i)
  · change g (q a) = p (dest B L s p a x) ↔ _
    rw [← he]
    exact g.injective.eq_iff

lemma step (hx : p.symm (q a) = x) (t : List V) (s : Finset V) :
    reprOf B L (a :: t) s p q =
      reprOf B L.tail t (s.erase a) (child p a (dest B L s p a x))
        ((hit B L s p a x).getD 1 * q) := by
  simp only [reprOf, hx]

lemma keep (hx : p.symm (q a) = x) (he : dest B L s p a x = x) (t : List V) :
    reprOf B L (a :: t) s p q =
      reprOf B L.tail t (s.erase a) (child p a x) q := by
  rw [step B L hx, he, (stays ..).mp he]
  simp

lemma inside (ht : Valid t s) (hq : q ∈ box s p) :
    reprOf B L t s p q ∈ box s p := by
  induction t generalizing L s q p with
  | nil => simp [reprOf]
  | cons a t ih =>
    obtain ⟨ha, hv⟩ := tailOK ht
    have hx := idx ha hq
    have hd := (mem_filter.mp (routes B L p ha hx)).1
    rw [step B L (rfl : p.symm (q a) = _)]
    exact ((subbox ha hd).mp (ih L.tail hv ((moved B L ha hx q p).mpr
      ((subbox ha hx).mpr ⟨hq,rfl⟩)))).1

lemma headIndex (ht : Valid (a :: t) s) (hq : q ∈ box s p) :
    p.symm (reprOf B L (a :: t) s p q a) = dest B L s p a (p.symm (q a)) := by
  obtain ⟨ha, hv⟩ := tailOK ht
  have hx := idx ha hq
  have hd := (mem_filter.mp (routes B L p ha hx)).1
  rw [step B L (rfl : p.symm (q a) = _)]
  exact ((subbox ha hd).mp (inside B L.tail hv ((moved B L ha hx q p).mpr
    ((subbox ha hx).mpr ⟨hq,rfl⟩)))).2

lemma anchor (t : List V) (s : Finset V) (p : Perm V) : reprOf B L t s p p = p := by
  induction t generalizing L s with
  | nil => rfl
  | cons a t ih =>
    rw [keep B L (p.symm_apply_apply a) (center ..)]
    have e : child p a a = p := by ext i; simp [child]
    rw [e]; exact ih L.tail (s.erase a)

lemma congrActive (t : List V) (s : Finset V) (p : Perm V) {r : Perm V}
    (h : ∀ i ∈ t, q i = r i) : reprOf B L t s p q = reprOf B L t s p r := by
  induction t generalizing L s p q r with
  | nil => rfl
  | cons a t ih =>
    simp only [reprOf, h a (by simp)]
    apply ih
    intro i hi
    simp only [Perm.mul_apply, h i (by simp [hi])]

lemma untouched (ht : Valid t s) (hq : q ∈ box s p) :
    ∀ i ∈ t, reprOf B [] t s p q i = q i := by
  induction t generalizing s p with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha,hv⟩ := tailOK ht
    have hx := idx ha hq
    have hd : dest B [] s p a (p.symm (q a)) = p.symm (q a) := by simp [dest,hit,pick]
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact p.symm.injective ((headIndex B [] ht hq).trans hd)
    · rw [keep B [] rfl hd]
      exact ih hv ((subbox ha hx).mpr ⟨hq,rfl⟩) i hi

lemma coarsen (K : Plan V) (ht : Valid t s) (hq : q ∈ box s p) :
    reprOf B (L ++ K) t s p (reprOf B L t s p q) = reprOf B (L ++ K) t s p q := by
  induction t generalizing L s p q with
  | nil => rfl
  | cons a t ih =>
    cases L with
    | nil => exact congrActive B _ _ _ _ (untouched B ht hq)
    | cons d ds =>
      obtain ⟨ha,hv⟩ := tailOK ht
      have hx := idx ha hq
      have hd := (mem_filter.mp (routes B (d :: ds) p ha hx)).2
      rw [keep B ((d :: ds) ++ K) (headIndex B (d :: ds) ht hq) hd]
      rw [step B (d :: ds) (rfl : p.symm (q a) = _),
          step B ((d :: ds) ++ K) (rfl : p.symm (q a) = _)]
      exact ih ds hv ((moved B (d :: ds) ha hx q p).mpr ((subbox ha hx).mpr ⟨hq,rfl⟩))

lemma related (A : SimpleGraph V) (ht : Valid t s)
    (iso : ∀ i ∈ s, i ∉ t → ∀ j, ¬ A.Adj i j) (hq : q ∈ box s p) :
    Related A B q (reprOf B L t s p q) := by
  induction t generalizing L s p q with
  | nil =>
    let u := q⁻¹ * p
    have fix : ∀ i j, A.Adj i j → u i = i := by
      intro i j h
      have hn : i ∉ s := fun hi => iso i hi (by simp) j h
      simp [u, ← mem_box.mp hq i hn]
    refine ⟨u, 1, ?_, by simp, ?_⟩
    · intro i j
      constructor
      · intro h
        have hi := u.injective (fix _ _ h)
        have hj := u.injective (fix _ _ h.symm)
        rwa [hi,hj] at h
      · intro h
        rwa [fix i j h, fix j i h.symm]
    · simp [reprOf, u]
  | cons a t ih =>
    obtain ⟨ha,hv⟩ := tailOK ht
    have hx := idx ha hq
    have hq' := (moved B L ha hx q p).mpr ((subbox ha hx).mpr ⟨hq,rfl⟩)
    have hi : ∀ i ∈ s.erase a, i ∉ t → ∀ j, ¬ A.Adj i j := by
      intro i he hn
      obtain ⟨hne,hs⟩ := mem_erase.mp he
      exact iso i hs (by simp [hne,hn])
    obtain ⟨u,v,hu,hv',he⟩ := ih L.tail hv hi hq'
    rw [step B L (rfl : p.symm (q a) = _)]
    refine ⟨u,v * (hit B L s p a (p.symm (q a))).getD 1,hu,?_,?_⟩
    · intro i j
      exact (hv' _ _).trans ((good B L s p a (p.symm (q a))).2.2 i j)
    · rw [he, mul_assoc v _ q]

/- The contribution of any discarded branch equals that of its destination,
   via left multiplication by the checked target automorphism. -/
lemma transfer (f : Perm V → M) (ha : a ∈ s) (hx : x ∈ s) (p : Perm V) (t : List V) :
    ∑ q ∈ box (s.erase a) (child p a x), f (reprOf B L (a :: t) s p q) =
    ∑ q ∈ box (s.erase a) (child p a (dest B L s p a x)),
      f (reprOf B L.tail t (s.erase a) (child p a (dest B L s p a x)) q) := by
  let g := (hit B L s p a x).getD 1
  refine sum_bij' (fun q _ => g * q) (fun q _ => g⁻¹ * q)
    (fun q h => (moved B L ha hx q p).mpr h) ?_ (by simp) (by simp) ?_
  · intro q h
    apply (moved B L ha hx _ p).mp
    change g * (g⁻¹ * q) ∈ _
    simpa using h
  · intro q h
    exact congrArg f (step B L ((subbox ha hx).mp h).2 t s)

lemma weighted (f : Perm V → M) (ht : Valid t s) (p : Perm V) (w : ℕ) :
    walk B L (fun r n => n • f r) t s p w =
      w • ∑ q ∈ box s p, f (reprOf B L t s p q) := by
  induction t generalizing L s p w with
  | nil => simp only [walk, reprOf, sum_const, sizeBox, mul_smul]
  | cons a t ih =>
    obtain ⟨ha,hv⟩ := tailOK ht
    let H := fun y => ∑ q ∈ box (s.erase a) (child p a y),
      f (reprOf B L.tail t (s.erase a) (child p a y) q)
    have e : ∑ q ∈ box s p, f (reprOf B L (a :: t) s p q) =
        ∑ x ∈ s, H (dest B L s p a x) := by
      rw [splitBox ha]
      exact sum_congr rfl fun x hx => transfer B L f ha hx p t
    rw [walk, e, ← sum_fiberwise_of_maps_to (g := dest B L s p a)
      (fun x hx => routes B L p ha hx) (fun x => H (dest B L s p a x)), ← sum_nsmul]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hs,he⟩ := mem_filter.mp hy
    have hy' : ∑ x ∈ s with dest B L s p a x = y, H (dest B L s p a x) =
        ∑ _x ∈ s with dest B L s p a _x = y, H y := by
      exact sum_congr rfl fun x hx => congrArg H (mem_filter.mp hx).2
    rw [ih L.tail hv, mul_smul, hy', sum_const, mult_eq B L p a hs he]

/- The traversal visits precisely the fixed representatives, even for a
   callback that is nonlinear in the multiplicity. -/
lemma outputs (emit : Perm V → ℕ → M) (ht : Valid t s) (p : Perm V) (w : ℕ) :
    walk B L emit t s p w =
      ∑ q ∈ box s p, if reprOf B L t s p q = q then emit q (w * mass B L t s p q) else 0 := by
  induction t generalizing L s p w with
  | nil =>
    rw [walk, sum_eq_single_of_mem p self_box]
    · simp [anchor, mass]
    · intro q _ h
      exact if_neg (show reprOf B L [] s p q ≠ q from Ne.symm h)
  | cons a t ih =>
    obtain ⟨ha,hv⟩ := tailOK ht
    rw [walk, branches, sum_filter, splitBox ha]
    refine sum_congr rfl fun x hx => ?_
    by_cases he : dest B L s p a x = x
    · rw [if_pos he, ih L.tail hv]
      refine sum_congr rfl fun q hq => ?_
      have eq := ((subbox ha hx).mp hq).2
      rw [keep B L eq he, mass]
      simp only [eq, mul_assoc]
    · rw [if_neg he]
      symm
      refine sum_eq_zero fun q hq => if_neg ?_
      obtain ⟨hq',eq⟩ := (subbox ha hx).mp hq
      intro h
      have d := headIndex B L ht hq'
      rw [h,eq] at d
      exact he d.symm

lemma cost (ht : Valid t s) (p : Perm V) (w : ℕ) :
    1 ≤ walk B L (fun _ _ => (1 : ℕ)) t s p w ∧
    nodes B L t s p ≤ (t.length + 1) * walk B L (fun _ _ => (1 : ℕ)) t s p w := by
  induction t generalizing L s p w with
  | nil => simp [walk,nodes]
  | cons a t ih =>
    obtain ⟨ha,hv⟩ := tailOK ht
    let C := fun x => walk B L.tail (fun _ _ => (1 : ℕ)) t (s.erase a)
      (child p a x) (w * mult B L s p a x)
    have pos : 0 < ∑ x ∈ branches B L s p a, C x := by
      apply sum_pos
      · exact fun x _ => (ih L.tail hv _ _).1
      · exact ⟨a, mem_filter.mpr ⟨ha,center ..⟩⟩
    rw [walk, nodes, List.length_cons, Nat.succ_mul]
    refine ⟨pos, ?_⟩
    rw [add_comm 1, mul_sum]
    exact Nat.add_le_add (sum_le_sum fun x _ => (ih L.tail hv _ _).2) pos

lemma pickBound (s : Finset V) (p : Perm V) (a x : V) (ds : List (Recipe V)) :
    (pick B s p a x ds).2 ≤ ds.length := by
  induction ds with
  | nil => simp [pick]
  | cons d ds ih =>
    rw [pick, List.length_cons]
    dsimp only
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

lemma checkBound (ht : Valid t s) (p : Perm V) (w : ℕ) :
    checks B L t s p ≤ 2 * Fintype.card V * (L.map List.length).sum *
      walk B L (fun _ _ => (1 : ℕ)) t s p w := by
  induction t generalizing L s p w with
  | nil => simp [checks]
  | cons a t ih =>
    have hp := (cost B L ht p w).1
    have hv := (tailOK ht).2
    have decomp : (L.map List.length).sum =
        (L.headD []).length + (L.tail.map List.length).sum := by cases L <;> simp
    rw [checks, decomp, mul_add, add_mul]
    apply Nat.add_le_add
    · apply le_trans _ (Nat.le_mul_of_pos_right _ hp)
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      trans ∑ _x ∈ s.erase a, (L.headD []).length
      · exact sum_le_sum fun x _ => pickBound B s p a x _
      · rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_univ _)
    · rw [walk, mul_sum]
      exact sum_le_sum fun x _ => ih L.tail hv _ _

lemma totalEmit (emit : Perm V → ℕ → M) (h : t.Nodup) (p : Perm V) :
    walk B L emit t univ p 1 = ∑ r ∈ reps B L t p, emit r (mass B L t univ p r) := by
  rw [outputs B L emit (s := univ) (t := t) ⟨h,by simp⟩, full, reps, sum_filter]
  simp only [one_mul]

lemma distribution (f : Perm V → M) (h : t.Nodup) (p : Perm V) :
    ∑ r ∈ reps B L t p, mass B L t univ p r • f r =
      ∑ q, f (reprOf B L t univ p q) := by
  have e := weighted B L f (t := t) (s := univ) ⟨h,by simp⟩ p 1
  rw [totalEmit B L _ h, one_smul, full] at e
  exact e

lemma fiberSize (h : t.Nodup) {r : Perm V} (hr : r ∈ reps B L t p) :
    mass B L t univ p r = (univ.filter fun q => reprOf B L t univ p q = r).card := by
  have e := distribution B L (fun q => if q = r then (1 : ℕ) else 0) h p
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', hr, if_true] at e
  simpa only [sum_boole, Nat.cast_id] using e

lemma stillFixed (K : Plan V) (ht : Valid t s) (hq : q ∈ box s p)
    (he : reprOf B (L ++ K) t s p q = q) : reprOf B L t s p q = q := by
  induction t generalizing L K s p with
  | nil => exact he
  | cons a t ih =>
    obtain ⟨ha,hv⟩ := tailOK ht
    have hx := idx ha hq
    have hd := headIndex B (L ++ K) ht hq
    rw [he] at hd
    rw [keep B (L ++ K) rfl hd.symm] at he
    have hq' := (subbox ha hx).mpr ⟨hq,rfl⟩
    cases L with
    | nil =>
      have e : dest B [] s p a (p.symm (q a)) = p.symm (q a) := by simp [dest,hit,pick]
      rw [keep B [] rfl e]
      exact ih [] K.tail hv hq' he
    | cons d ds =>
      rw [keep B (d :: ds) rfl hd.symm]
      exact ih ds K hv hq' he

lemma improvement (K : Plan V) (ht : t.Nodup) (p : Perm V) :
    let R := reprOf B L t univ p
    let T := reprOf B (L ++ K) t univ p
    let P := reps B L t p
    let Q := reps B (L ++ K) t p
    (∀ q, T (R q) = T q) ∧ Q ⊆ P ∧ Q.card ≤ P.card ∧
    (R ≠ T → Q.card < P.card) ∧
    (∀ a tail, t = a :: tail → ∀ x ∈ branches B L univ p a,
      x ∉ branches B (L ++ K) univ p a → Q.card < P.card) := by
  intro R T P Q
  have hv : Valid t univ := ⟨ht,by simp⟩
  have hc : ∀ q, T (R q) = T q := fun q => coarsen B L K hv (by simp)
  have hs : Q ⊆ P := by
    intro q hq
    exact mem_filter.mpr ⟨mem_univ _,stillFixed B L K hv (by simp)
      (mem_filter.mp hq).2⟩
  have strict : R ≠ T → Q.card < P.card := by
    intro hn
    apply card_lt_card
    refine ⟨hs,fun h => hn ?_⟩
    funext q
    have hi : R q ∈ P := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simpa only [List.append_nil] using coarsen B L [] hv (p := p) (q := q) (by simp)
    exact (mem_filter.mp (h hi)).2.symm.trans (hc q)
  refine ⟨hc, hs, card_le_card hs, strict, ?_⟩
  intro a tail e x hx hx'
  apply strict
  intro eq
  have he : reprOf B L t univ p (child p a x) =
      reprOf B (L ++ K) t univ p (child p a x) := congrFun eq _
  rw [e] at he hv
  have h1 := headIndex B L hv (q := child p a x) (p := p) (by simp)
  have h2 := headIndex B (L ++ K) hv (q := child p a x) (p := p) (by simp)
  rw [he,h2,first,symm_apply_apply] at h1
  exact hx' (mem_filter.mpr ⟨mem_univ _,h1.trans (mem_filter.mp hx).2⟩)


/- Exact baseline and a bound using the isolated vertices on both sides. -/
lemma baseline (ht : Valid t s) (p : Perm V) (w : ℕ) :
    walk B [] (fun _ _ => (1 : ℕ)) t s p w * (s.card - t.length).factorial =
      s.card.factorial := by
  induction t generalizing s p w with
  | nil => simp [walk]
  | cons a t ih =>
    obtain ⟨ha,hv⟩ := tailOK ht
    have e : branches B [] s p a = s := by ext; simp [branches,dest,hit,pick]
    have k : (s.erase a).card + 1 = s.card := by
      rw [card_erase_of_mem ha]
      have := card_pos.mpr (show s.Nonempty from ⟨a,ha⟩)
      omega
    have d : s.card - (a :: t).length = (s.erase a).card - t.length := by
      rw [List.length_cons]; omega
    rw [walk, e, d, sum_mul]
    trans ∑ _x ∈ s, (s.erase a).card.factorial
    · exact sum_congr rfl fun x _ => ih hv _ _
    · rw [sum_const,smul_eq_mul, ← k, Nat.factorial_succ]

omit [Fintype V] [DecidableRel B.Adj] in
lemma swapIso (C : Finset V) (iso : ∀ i, i ∉ C → ∀ j, ¬ B.Adj i j)
    {u v : V} (hu : u ∉ C) (hv : v ∉ C) (i j : V) :
    B.Adj (swap u v i) (swap u v j) ↔ B.Adj i j := by
  have fix : ∀ i j, B.Adj i j → swap u v i = i := by
    intro i j h
    apply swap_apply_of_ne_of_ne
    · rintro rfl; exact iso _ hu j h
    · rintro rfl; exact iso _ hv j h
  constructor
  · intro h
    have hi := (swap u v).injective (fix _ _ h)
    have hj := (swap u v).injective (fix _ _ h.symm)
    rwa [hi,hj] at h
  · intro h
    rwa [fix i j h, fix j i h.symm]

lemma sparseChoice (C : Finset V) (iso : ∀ i, i ∉ C → ∀ j, ¬ B.Adj i j)
    (ha : a ∈ s) (hp : p a ∉ C) (hx : x ∈ branches B ([swap] :: L) s p a) :
    x = a ∨ p x ∈ C := by
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  by_cases h : x = a
  · exact Or.inl h
  right
  by_contra hn
  let g := swap (p x) (p a)
  have hg : g (p x) = p a ∧ (∀ i, i ∉ s → g (p i) = p i) ∧
      (∀ i j, B.Adj (g i) (g j) ↔ B.Adj i j) := by
    refine ⟨swap_apply_left .., ?_, swapIso B C iso hn hp⟩
    intro i hi
    apply swap_apply_of_ne_of_ne
    · exact fun e => hi (p.injective e ▸ hs)
    · exact fun e => hi (p.injective e ▸ ha)
  have e := (stays ..).mp he
  unfold g at hg
  simp only [hit, if_neg h, List.headD_cons, pick, if_pos hg] at e
  contradiction

lemma sparse (C : Finset V) (iso : ∀ i, i ∉ C → ∀ j, ¬ B.Adj i j)
    (u v : List V) (ht : Valid (u ++ v) s) (hp : ∀ i ∈ u, p i ∉ C) (w : ℕ) :
    walk B (List.replicate u.length [swap]) (fun _ _ => (1 : ℕ)) (u ++ v) s p w *
        (s.card - (u ++ v).length).factorial ≤
      (C.card + 1) ^ u.length * (s.card - u.length).factorial := by
  induction u generalizing p s w with
  | nil => simpa using (baseline B (t := v) (by simpa using ht) p w).le
  | cons a u ih =>
    rw [List.cons_append] at ht
    obtain ⟨ha,hv⟩ := tailOK ht
    let D : Plan V := List.replicate u.length [swap]
    let S := branches B ([swap] :: D) s p a
    have hc : ∀ x ∈ S, x = a ∨ p x ∈ C :=
      fun _ hx => sparseChoice B D C iso ha (hp a (by simp)) hx
    have bd : S.card ≤ C.card + 1 := by
      have hsub : S.image p ⊆ insert (p a) C := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_insert.mpr ((hc x hx).imp_left (congrArg p))
      rw [← card_image_of_injective S p.injective]
      exact (card_le_card hsub).trans (card_insert_le ..)
    have hp' : ∀ x ∈ S, ∀ i ∈ u, child p a x i ∉ C := by
      intro x hx i hi
      have hia : i ≠ a := by
        rintro rfl
        exact (List.nodup_cons.mp ht.1).1 (List.mem_append.mpr (Or.inl hi))
      have hpi := hp i (by simp [hi])
      have hix : i ≠ x := by
        rintro rfl
        exact (hc i hx).elim hia hpi
      simpa only [child, Perm.mul_apply, swap_apply_of_ne_of_ne hia hix] using hpi
    have d : s.card - (a :: (u ++ v)).length = (s.erase a).card - (u ++ v).length := by
      rw [card_erase_of_mem ha, List.length_cons]; omega
    have d' : s.card - (u.length + 1) = (s.erase a).card - u.length := by
      rw [card_erase_of_mem ha]; omega
    rw [List.cons_append, d, List.length_cons, List.replicate_succ, walk, sum_mul, d']
    trans ∑ _x ∈ S, (C.card + 1) ^ u.length * ((s.erase a).card - u.length).factorial
    · exact sum_le_sum fun x hx => ih hv (hp' x hx) _
    · rw [sum_const,smul_eq_mul,pow_succ',mul_assoc]
      exact Nat.mul_le_mul_right _ bd

end Grouping
open Grouping

theorem OMA.solution : type_of% @OMA.S_mo_139522_c2.main := by
  intro V _ _ A B _ t ht isolated p L K R W P
  have hv : Valid t univ := ⟨ht,by simp⟩
  have hr : ∀ q, Related A B q (R q) :=
    fun q => related B L A hv (fun i _ => isolated i) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, improvement B L K ht p⟩
  · intro q
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hr q⟩
    simpa only [List.append_nil] using coarsen B L [] hv (p := p) (q := q) (by simp)
  · intro r h
    have e := fiberSize B L ht (p := p) h
    refine ⟨?_,e⟩
    change 0 < mass B L t univ p r
    rw [e]
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩⟩
  · intro M _ emit
    exact totalEmit B L emit ht p
  · simpa [W,P,Fintype.card_perm] using distribution B L (fun _ => (1 : ℕ)) ht p
  · intro M _ f hf
    rw [weighted B L f hv, one_smul, full]
    exact sum_congr rfl fun q _ => hf _ _ (hr q)
  · have h := (cost B L hv p 1).2
    rw [totalEmit B L _ ht] at h
    simpa [P] using h
  · have h := checkBound B L hv p 1
    rw [totalEmit B L _ ht] at h
    simpa [P] using h
  · have h := baseline B hv p 1
    rw [totalEmit B [] _ ht] at h
    simpa using h
  · intro C iso u v eq hp
    subst t
    have h := sparse B C iso u v hv hp 1
    rw [totalEmit B _ _ ht] at h
    simpa using h
