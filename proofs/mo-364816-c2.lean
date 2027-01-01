import OMAStatements.S_mo_364816_c2

namespace OMA.S_mo_364816_c2
variable {n : ℕ} {t u v : Table n}

private theorem reflIso (t : Table n) : Iso t t := ⟨Equiv.refl _, fun _ _ => rfl⟩

private theorem transIso (h : Iso t u) (k : Iso u v) : Iso t v := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := k
  exact ⟨e.trans d, fun a b => (he a b).trans (hd _ _)⟩

private theorem degree_eq (e : Equiv.Perm (Fin n))
    (h : ∀ a b, t a b = u (e a) (e b)) (a : Fin n) :
    degree t a = degree u (e a) := by
  unfold degree
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simpa [← h] using hx
  · exact fun _ _ _ _ he => e.injective he
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x, by simpa [← h] using hy, rfl⟩

private theorem match_sound (xs seen : List (Fin n)) (f : Fin n → Fin n)
    (h : matchIso t u f seen xs = true) : Iso t u := by
  induction xs generalizing seen f with
  | nil =>
    simp only [matchIso, decide_eq_true_eq] at h
    have hi : Function.Injective f := fun {_ _} => h.1 _ _
    exact ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, h.2⟩
  | cons a xs ih =>
    simp only [matchIso, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨_,_,_,hm⟩ := h
    exact ih _ _ hm

private theorem match_complete (e : Equiv.Perm (Fin n))
    (h : ∀ a b, t a b = u (e a) (e b)) (xs seen : List (Fin n)) (f : Fin n → Fin n)
    (hn : xs.Nodup) (hs : ∀ x ∈ seen, x ∉ xs)
    (hf : ∀ x, x ∉ xs → f x = e x) : matchIso t u f seen xs = true := by
  induction xs generalizing seen f with
  | nil =>
    have he : f = ⇑e := funext fun x => hf x (by simp)
    subst f
    rw [matchIso, decide_eq_true_eq]
    exact ⟨fun _ _ he => e.injective he, h⟩
  | cons a xs ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    rw [matchIso, List.any_eq_true]
    refine ⟨e a, List.mem_finRange _, (Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true (degree_eq e h a), ?_⟩, ?_⟩⟩
    · apply List.all_eq_true.mpr
      intro x hx
      have hx' := hs x hx
      have ne : x ≠ a := fun he => hx' (by simp [he])
      apply decide_eq_true
      rw [hf x hx']
      exact ⟨e.injective.ne ne, h _ _, h _ _⟩
    · apply ih _ _ hn'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact fun hm => hs x hx (List.mem_cons_of_mem _ hm)
      · intro x hx
        by_cases he : x = a
        · simp [he]
        · rw [Function.update_of_ne he, hf x (by simp [he,hx])]

private theorem same_iff : sameShape t u = true ↔ Iso t u := by
  constructor
  · exact match_sound _ _ _
  · rintro ⟨e,h⟩
    exact match_complete e h _ [] id (List.nodup_finRange _) (by simp)
      (by simp [List.mem_finRange])

private theorem reduce_spec (ts : List (Table n)) :
    (∀ x ∈ reduceIso ts, x ∈ ts) ∧
    (∀ x ∈ ts, ∃ y ∈ reduceIso ts, Iso x y) ∧
    (reduceIso ts).Pairwise (fun x y => ¬ Iso x y) := by
  induction ts with
  | nil => simp [reduceIso]
  | cons a ts ih =>
    obtain ⟨sub,cov,pw⟩ := ih
    rw [reduceIso]
    split
    next h =>
      refine ⟨fun x hx => List.mem_cons_of_mem _ (sub x hx), ?_, pw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa only [List.any_eq_true, same_iff] using h
      · exact cov x hx
    next h =>
      refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_,pw⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub x hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_,List.mem_cons_self,reflIso _⟩
        · obtain ⟨y,hy,hi⟩ := cov x hx
          exact ⟨y,List.mem_cons_of_mem _ hy,hi⟩
      · exact fun x hx hi => h (List.any_eq_true.mpr ⟨x,hx,same_iff.mpr hi⟩)

private theorem mem_pairs (a b : Fin n) : (a,b) ∈ pairs n :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

private def Below (t : Table n) (g : Graph n) := ∀ a b, (a,b) ∈ g → t a b = true
private def Diag (g : Graph n) := ∀ a, (a,a) ∈ g

private theorem close_mem (g : Graph n) (p : Edge n) (a b : Fin n) (h : (a,b) ∈ g) :
    (a,b) ∈ closeEdge g p := by
  unfold closeEdge
  split
  · exact h
  · exact List.mem_append_left _ h

private theorem close_self (g : Graph n) (hd : Diag g) (a b : Fin n) :
    (a,b) ∈ closeEdge g (a,b) := by
  unfold closeEdge
  split
  · assumption
  next hn =>
    apply List.mem_append_right
    exact List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (hd a)⟩,
       List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (hd b)⟩⟩,decide_eq_true hn⟩

private theorem close_below (hp : PO t) {g : Graph n} (hg : Below t g)
    {p : Edge n} (he : t p.1 p.2 = true) : Below t (closeEdge g p) := by
  unfold closeEdge
  split
  · exact hg
  intro a b hab
  rcases List.mem_append.mp hab with h | h
  · exact hg _ _ h
  obtain ⟨hl,hu⟩ := List.mem_product.mp (List.mem_filter.mp h).1
  have l : (a,p.1) ∈ g := of_decide_eq_true (List.mem_filter.mp hl).2
  have r : (p.2,b) ∈ g := of_decide_eq_true (List.mem_filter.mp hu).2
  exact hp.2.2 _ _ _ (hp.2.2 _ _ _ (hg _ _ l) he) (hg _ _ r)


private def Models (t : Table n) (S : DataSet n) := ∀ q ∈ S, realizes t q

private theorem block_iff {S : DataSet n} {a b : Fin n} :
    blocked S a b = true ↔ ∃ q ∈ S, hits q a b := by
  simp [blocked,hits]

private theorem block_apart {S : DataSet n} (hm : Models t S) {a b : Fin n}
    (h : blocked S a b = true) : Apart t a b := by
  obtain ⟨q,hq,hh⟩ := block_iff.mp h
  have k := (hm q hq).1
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact k
  · exact ⟨k.2,k.1⟩

private theorem consistent_of {S : DataSet n} {g : Graph n}
    (hp : PO t) (hm : Models t S) (hg : Below t g) : consistent S g = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ hab
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · have hn : blocked S a b ≠ true := by
      intro hb
      have h := (block_apart hm hb).1
      rw [hg _ _ hab] at h
      contradiction
    simpa using hn
  · apply decide_eq_true
    exact or_iff_not_imp_left.mpr fun h h' => h (hp.2.1 _ _ (hg _ _ hab) (hg _ _ h'))

private def Safe (S : DataSet n) (g : Graph n) :=
  Diag g ∧ ∀ u, PO u → Models u S → Below u g

private theorem force_safe {S : DataSet n} {g : Graph n} (hs : Safe S g) (q : Quad n) :
    Safe (q :: S) (forceQuad g q) := by
  rcases q with ⟨a,b,j,m⟩
  simp only [forceQuad,List.foldl_cons,List.foldl_nil]
  constructor
  · intro x
    exact close_mem _ _ _ _ (close_mem _ _ _ _ (close_mem _ _ _ _
      (close_mem _ _ _ _ (hs.1 x))))
  · intro u hp hm
    have hg := hs.2 u hp (fun r hr => hm r (List.mem_cons_of_mem _ hr))
    obtain ⟨_,h1,h2,h3,h4,_⟩ := hm _ List.mem_cons_self
    apply close_below hp _ h4
    apply close_below hp _ h3
    apply close_below hp _ h2
    exact close_below hp hg h1

private def Covers (t : Table n) (S qs : DataSet n) :=
  ∀ a b, Apart t a b → blocked S a b = true ∨
    ∃ q ∈ qs, hits q a b ∧ realizes t q

private theorem select_path {S qs : DataSet n} {g : Graph n} {R : DataSet n}
    (hp : PO t) (hs : Safe S g) (hm : Models t S)
    (hr : S ⊆ R) (hq : qs ⊆ R) (hc : Covers t S qs) :
    ∃ D k, (D,k) ∈ chooseData S g qs ∧ Safe D k ∧ Models t D ∧ D ⊆ R ∧
      ∀ a b, Apart t a b → blocked D a b = true := by
  induction qs generalizing S g with
  | nil =>
    refine ⟨S,g,by simp [chooseData],hs,hm,hr,?_⟩
    intro a b hab
    simpa using hc a b hab
  | cons q qs ih =>
    have tail : qs ⊆ R := fun _ h => hq (List.mem_cons_of_mem _ h)
    by_cases take : realizes t q ∧ blocked S q.1 q.2.1 ≠ true
    · have hs' := force_safe hs q
      have hm' : Models t (q :: S) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact take.1
        · exact hm x hx
      have hr' : q :: S ⊆ R := List.cons_subset.mpr ⟨hq List.mem_cons_self,hr⟩
      have hc' : Covers t (q :: S) qs := by
        intro a b hab
        rcases hc a b hab with h | ⟨r,hrq,hh,hreal⟩
        · obtain ⟨r,hrq,hh⟩ := block_iff.mp h
          exact Or.inl (block_iff.mpr ⟨r,List.mem_cons_of_mem _ hrq,hh⟩)
        rcases List.mem_cons.mp hrq with rfl | hrq
        · exact Or.inl (block_iff.mpr ⟨_,List.mem_cons_self,hh⟩)
        · exact Or.inr ⟨r,hrq,hh,hreal⟩
      obtain ⟨D,k,hk,hrest⟩ := ih hs' hm' hr' tail hc'
      refine ⟨D,k,?_,hrest⟩
      rw [chooseData]
      apply List.mem_append_left
      have ok := consistent_of hp hm' (hs'.2 t hp hm')
      simpa [ok,take.2] using hk
    · have hc' : Covers t S qs := by
        intro a b hab
        rcases hc a b hab with h | ⟨r,hrq,hh,hreal⟩
        · exact Or.inl h
        rcases List.mem_cons.mp hrq with he | hrq
        · subst r
          have hb : blocked S q.1 q.2.1 = true := by
            by_contra hn
            exact take ⟨hreal,hn⟩
          left
          rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact hb
          obtain ⟨w,hw,hw'⟩ := block_iff.mp hb
          exact block_iff.mpr ⟨w,hw,Or.symm hw'⟩
        · exact Or.inr ⟨r,hrq,hh,hreal⟩
      obtain ⟨D,k,hk,hrest⟩ := ih hs hm hr tail hc'
      exact ⟨D,k,by rw [chooseData]; exact List.mem_append_right _ hk,hrest⟩


private theorem degree_lt (hp : PO t) {a b : Fin n} (hab : t a b = true) (hne : a ≠ b) :
    degree t a < degree t b := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp.2.2 _ _ _ (Finset.mem_filter.mp hx).2 hab⟩
  · intro sub
    have hb := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hp.1 b⟩)
    exact hne (hp.2.1 _ _ hab (Finset.mem_filter.mp hb).2)

private def Fixes (S : DataSet n) (e : Equiv.Perm (Fin n)) :=
  ∀ x, active S x = true → e x = x

private theorem sorted_perm (S : DataSet n) (d : Fin n → ℕ) :
    ∃ e : Equiv.Perm (Fin n), Fixes S e ∧
      ∀ a b, a < b → active S a ≠ true → active S b ≠ true → d (e a) ≤ d (e b) := by
  classical
  let w (e : Equiv.Perm (Fin n)) (x : Fin n) := x.val * d (e x)
  let F := Finset.univ.filter (Fixes S)
  have hF : F.Nonempty := ⟨Equiv.refl _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun _ _ => rfl⟩⟩
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image F (fun e => ∑ x, w e x) hF
  have fix := (Finset.mem_filter.mp he).2
  refine ⟨e,fix,?_⟩
  intro a b hab ha hb
  let f := (Equiv.swap a b).trans e
  have eq : ∀ x, x ≠ a → x ≠ b → f x = e x := by
    intro x xa xb
    simp [f, Equiv.swap_apply_of_ne_of_ne xa xb]
  have hf : f ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro x hx
    rw [eq x (by rintro rfl; contradiction) (by rintro rfl; contradiction),fix x hx]
  have hm := hmax f hf
  have hba : b ∈ (Finset.univ.erase a) := Finset.mem_erase.mpr ⟨hab.ne',Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ (w f) (Finset.mem_univ a),
      ← Finset.sum_erase_add _ (w e) (Finset.mem_univ a),
      ← Finset.sum_erase_add _ (w f) hba, ← Finset.sum_erase_add _ (w e) hba] at hm
  have heq : ∑ x ∈ (Finset.univ.erase a).erase b, w f x =
      ∑ x ∈ (Finset.univ.erase a).erase b, w e x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_erase] at hx
    simp [w,eq x hx.2.1 hx.1]
  rw [heq, add_assoc,add_assoc, Nat.add_le_add_iff_left] at hm
  simp [w,f] at hm
  by_contra! h
  have hv : a.val < b.val := hab
  nlinarith [Nat.mul_pos (Nat.sub_pos_of_lt hv) (Nat.sub_pos_of_lt h)]


private theorem fixed_quad {S : DataSet n} {e : Equiv.Perm (Fin n)} (hf : Fixes S e)
    {q : Quad n} (hq : q ∈ S) :
    e q.1 = q.1 ∧ e q.2.1 = q.2.1 ∧ e q.2.2.1 = q.2.2.1 ∧ e q.2.2.2 = q.2.2.2 := by
  rcases q with ⟨a,b,j,m⟩
  refine ⟨hf _ ?_,hf _ ?_,hf _ ?_,hf _ ?_⟩ <;>
    apply List.any_eq_true.mpr <;> exact ⟨_,hq,by simp⟩

private def Ready (t : Table n) (S : DataSet n) :=
  PO t ∧ Models t S ∧ (∀ a b, Apart t a b → blocked S a b = true) ∧
  ∀ a b, a < b → active S a ≠ true → active S b ≠ true → t a b = true

private theorem normalize {S : DataSet n} (hp : PO t) (hm : Models t S)
    (hc : ∀ a b, Apart t a b → blocked S a b = true) :
    ∃ u, Iso t u ∧ Ready u S := by
  obtain ⟨e,hf,hs⟩ := sorted_perm S (degree t)
  let u : Table n := fun a b => t (e a) (e b)
  have hu : PO u := ⟨fun a => hp.1 _, fun a b h k => e.injective (hp.2.1 _ _ h k),
    fun a b c h k => hp.2.2 _ _ _ h k⟩
  have hm' : Models u S := by
    intro q hq
    obtain ⟨h1,h2,h3,h4⟩ := fixed_quad hf hq
    obtain ⟨hi,hj,hk,hl,hm0,hub,hlb⟩ := hm q hq
    simp only [realizes, Apart, bounds, u,h1,h2,h3,h4]
    exact ⟨hi,hj,hk,hl,hm0,fun z => hub (e z),fun z => hlb (e z)⟩
  have hc' : ∀ a b, Apart u a b → blocked S a b = true := by
    intro a b hab
    obtain ⟨q,hq,hh⟩ := block_iff.mp (hc (e a) (e b) hab)
    obtain ⟨h1,h2,_⟩ := fixed_quad hf hq
    refine block_iff.mpr ⟨q,hq,?_⟩
    rcases hh with ⟨x,y⟩ | ⟨x,y⟩
    · exact Or.inl ⟨e.injective (h1.trans x),e.injective (h2.trans y)⟩
    · exact Or.inr ⟨e.injective (h1.trans x),e.injective (h2.trans y)⟩
  refine ⟨u,⟨e.symm,by simp [u]⟩,hu,hm',hc',?_⟩
  intro a b hab ha hb
  by_contra h
  have hn : u b a ≠ true := fun hba =>
    (hs a b hab ha hb).not_gt (degree_lt hp hba (e.injective.ne hab.ne'))
  obtain ⟨q,hq,hh⟩ := block_iff.mp (hc' a b ⟨by simpa using h,by simpa using hn⟩)
  apply ha
  apply List.any_eq_true.mpr
  refine ⟨q,hq,?_⟩
  rcases q with ⟨x,y,j,m⟩
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp


private theorem ready_valid {S R : DataSet n} (hr : S ⊆ pool R) (h : Ready t S) :
    Valid R t := by
  refine ⟨h.1,?_⟩
  intro a b hab
  obtain ⟨q,hq,hh⟩ := block_iff.mp (h.2.2.1 a b hab)
  exact ⟨q,hr hq,hh,h.2.1 q hq⟩

private def Done (t : Table n) (g : Graph n) (a b : Fin n) :=
  (t a b = true → (a,b) ∈ g) ∧ (t b a = true → (b,a) ∈ g)

private theorem one_step {S : DataSet n} {g : Graph n} (hr : Ready t S)
    (hd : Diag g) (hg : Below t g) (a b : Fin n) (hab : a < b) :
    ∃ k ∈ choices S g (a,b), g ⊆ k ∧ Below t k ∧ Done t k a b := by
  have leftDone : ∀ k : Graph n, t a b = true → (a,b) ∈ k → Done t k a b :=
    fun _ ht hk => ⟨fun _ => hk,fun hu => False.elim (hab.ne (hr.1.2.1 _ _ ht hu))⟩
  have rightDone : ∀ k : Graph n, t b a = true → (b,a) ∈ k → Done t k a b :=
    fun _ ht hk => ⟨fun hu => False.elim (hab.ne (hr.1.2.1 _ _ hu ht)),fun _ => hk⟩
  have sub : ∀ p, g ⊆ closeEdge g p := by
    rintro p ⟨x,y⟩ hx
    exact close_mem _ _ _ _ hx
  simp only [choices]
  split
  next h =>
    refine ⟨g,List.mem_cons_self,List.Subset.refl _,hg,?_⟩
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h | h
    · obtain ⟨x,y⟩ := block_apart hr.2.1 h
      simp [Done,x,y]
    · exact leftDone g (hg _ _ h) h
    · exact rightDone g (hg _ _ h) h
  next h =>
    by_cases ht : t a b = true
    · have hk : Below t (closeEdge g (a,b)) := close_below hr.1 hg ht
      refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(a,b),?_,rfl⟩,
        consistent_of hr.1 hr.2.1 hk⟩,sub _,hk,leftDone _ ht (close_self _ hd _ _)⟩
      split <;> simp
    · have ht' : t b a = true := by
        by_contra hn
        have hb := hr.2.2.1 a b ⟨by simpa using ht,by simpa using hn⟩
        simp [hb] at h
      have hk : Below t (closeEdge g (b,a)) := close_below hr.1 hg ht'
      refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(b,a),?_,rfl⟩,
        consistent_of hr.1 hr.2.1 hk⟩,sub _,hk,rightDone _ ht' (close_self _ hd _ _)⟩
      split
      · simp
      next hn =>
        simp only [Bool.or_eq_true, not_or] at hn
        exact False.elim (ht (hr.2.2.2 a b hab hn.1 hn.2))


private theorem orient_complete {S : DataSet n} (hr : Ready t S) (ps : Graph n)
    (g : Graph n) (hd : Diag g) (hg : Below t g) (hs : ∀ p ∈ ps, p.1 < p.2)
    (hc : ∀ a b, a < b → (a,b) ∈ ps ∨ Done t g a b) : t ∈ orient S g ps := by
  induction ps generalizing g with
  | nil =>
    have he : t = tabulate g := by
      funext a b
      unfold tabulate
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      refine ⟨?_,hg _ _⟩
      intro ht
      rcases lt_trichotomy a b with h | rfl | h
      · exact ((hc a b h).resolve_left (by simp)).1 ht
      · exact hd _
      · exact ((hc b a h).resolve_left (by simp)).2 ht
    rw [orient,List.mem_singleton]
    exact he
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨k,hk,sub,hb,done⟩ := one_step hr hd hg a b (hs _ List.mem_cons_self)
    rw [orient,List.mem_flatMap]
    refine ⟨k,hk,ih k (fun x => sub (hd x)) hb
      (fun p hp => hs p (List.mem_cons_of_mem _ hp)) ?_⟩
    intro x y hxy
    rcases hc x y hxy with h | h
    · rcases List.mem_cons.mp h with he | he
      · cases he
        exact Or.inr done
      · exact Or.inl he
    · exact Or.inr ⟨fun h' => sub (h.1 h'),fun h' => sub (h.2 h')⟩

private theorem schedule_iff {S : DataSet n} {a b : Fin n} :
    (a,b) ∈ schedule S ↔ a < b := by
  simp only [schedule,List.mem_append,List.mem_filter,mem_pairs,decide_eq_true_eq,
    true_and]
  cases (active S a || active S b) <;> simp

private theorem candidate_complete {R : DataSet n} (hv : Valid R t) :
    ∃ u ∈ candidates R, Iso t u := by
  let diag : Graph n := (List.finRange n).map fun a => (a,a)
  have hs : Safe [] diag := by
    constructor
    · exact fun a => List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩
    · intro u hp _ a b hab
      obtain ⟨x,_,he⟩ := List.mem_map.mp hab
      cases he
      exact hp.1 _
  have hc : Covers t [] (pool R) := fun a b h => Or.inr (hv.2 a b h)
  obtain ⟨S,g,hpath,hsafe,hm,hsub,hcov⟩ :=
    select_path hv.1 hs (by simp [Models]) (List.nil_subset (pool R))
      (List.Subset.refl _) hc
  obtain ⟨u,hi,hr⟩ := normalize hv.1 hm hcov
  refine ⟨u,List.mem_flatMap.mpr ⟨(S,g),hpath,List.mem_filter.mpr
    ⟨?_,?_⟩⟩,hi⟩
  · apply orient_complete hr _ _ hsafe.1 (hsafe.2 u hr.1 hr.2.1)
    · exact fun p hp => schedule_iff.mp hp
    · exact fun a b h => Or.inl (schedule_iff.mpr h)
  · rw [Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr fun q hq => decide_eq_true (hr.2.1 q hq),
      decide_eq_true (ready_valid hsub hr)⟩

private theorem candidate_valid {R : DataSet n} (ht : t ∈ candidates R) : Valid R t := by
  obtain ⟨⟨S,g⟩,_,h⟩ := List.mem_flatMap.mp ht
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp h).2).2

private theorem chain_bound (ps g : Graph n) : (orient [] g ps).length ≤ 1 := by
  induction ps generalizing g with
  | nil => simp [orient]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    rw [orient]
    simp only [choices,active,List.any_nil,Bool.false_or,Bool.false_eq_true,if_false]
    split
    · simpa using ih g
    · rw [List.map_cons,List.map_nil,List.filter_cons]
      split
      · simpa using ih (closeEdge g (a,b))
      · simp

private theorem reject_conflict (S : DataSet n) (g : Graph n) (a b : Fin n)
    (hb : blocked S a b = true) (hg : (a,b) ∈ g) : consistent S g = false := by
  by_contra! h
  have he : consistent S g = true := by simpa using h
  have hx := List.all_eq_true.mp he (a,b) hg
  simp [hb] at hx

end OMA.S_mo_364816_c2

open OMA.S_mo_364816_c2

theorem OMA.solution : type_of% @OMA.S_mo_364816_c2.main := by
  intro n R
  obtain ⟨sub,cov,pw⟩ := reduce_spec (candidates R)
  refine ⟨fun t ht => candidate_valid (sub t ht),?_,pw,chain_bound _,reject_conflict⟩
  intro t ht
  obtain ⟨u,hu,hi⟩ := candidate_complete ht
  obtain ⟨v,hv,hj⟩ := cov u hu
  exact ⟨v,hv,transIso hi hj⟩
