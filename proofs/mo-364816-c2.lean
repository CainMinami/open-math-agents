import OMAStatements.S_mo_364816_c2

namespace OMA.S_mo_364816_c2
variable {n : ℕ} {t u v : Table n}

theorem transIso : Iso t u → Iso u v → Iso t v
  | ⟨e,he⟩, ⟨d,hd⟩ => ⟨e.trans d, fun a b => (he a b).trans (hd _ _)⟩

theorem match_sound (xs seen : List (Fin n)) (f : Fin n → Fin n)
    (h : matchIso t u f seen xs = true) : Iso t u := by
  induction xs generalizing seen f with
  | nil =>
    simp only [matchIso, decide_eq_true_eq] at h
    exact ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun _ _ => h.1 _ _), h.2⟩
  | cons a xs ih =>
    simp only [matchIso, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨_,_,_,hm⟩ := h
    exact ih _ _ hm

theorem match_complete (e : Equiv.Perm (Fin n))
    (h : ∀ a b, t a b = u (e a) (e b)) (xs seen : List (Fin n)) (f : Fin n → Fin n)
    (hn : xs.Nodup) (hs : ∀ x ∈ seen, x ∉ xs)
    (hf : ∀ x, x ∉ xs → f x = e x) : matchIso t u f seen xs = true := by
  induction xs generalizing seen f with
  | nil =>
    obtain rfl : f = e := funext fun x => hf x (by simp)
    exact decide_eq_true ⟨fun _ _ => e.injective.eq_iff.1, h⟩
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    simp only [matchIso, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨e a, List.mem_finRange _, ⟨Finset.card_equiv e (by simp [h]), fun x hx => ?_⟩,
      ih _ _ hn.2 (fun x hx => ?_) fun x hx => ?_⟩
    · rw [hf x (hs x hx)]
      exact ⟨e.injective.ne fun k => hs x hx (by simp [k]), h _ _, h _ _⟩
    · obtain _ | ⟨_,hx⟩ := hx
      exacts [hn.1, fun hm => hs x hx (.tail _ hm)]
    · obtain rfl | k := eq_or_ne x a
      · simp
      · rw [Function.update_of_ne k, hf x (by simp [k,hx])]

theorem same_iff : sameShape t u = true ↔ Iso t u :=
  ⟨match_sound _ _ _, fun ⟨e,h⟩ =>
    match_complete e h _ [] id (List.nodup_finRange _) (by simp) (by simp)⟩

def Below (t : Table n) (g : Graph n) := ∀ a b, (a,b) ∈ g → t a b = true
def Diag (g : Graph n) := ∀ a, (a,a) ∈ g

theorem close_mem {g : Graph n} {p : Edge n} {a b : Fin n} (h : (a,b) ∈ g) :
    (a,b) ∈ closeEdge g p := by
  unfold closeEdge
  split <;> simp [h]

theorem close_self (g : Graph n) (hd : Diag g) (a b : Fin n) :
    (a,b) ∈ closeEdge g (a,b) := by
  unfold closeEdge
  split <;> simp [*, hd a, hd b]

theorem close_below (hp : PO t) {g : Graph n} (hg : Below t g)
    {p : Edge n} (he : t p.1 p.2 = true) : Below t (closeEdge g p) := by
  unfold closeEdge
  split
  · exact hg
  intro a b hab
  simp only [List.mem_append, List.mem_filter, List.pair_mem_product, decide_eq_true_eq] at hab
  obtain h | ⟨⟨⟨_,l⟩,_,r⟩,_⟩ := hab
  exacts [hg _ _ h, hp.2.2 _ _ _ (hp.2.2 _ _ _ (hg _ _ l) he) (hg _ _ r)]

def Models (t : Table n) (S : DataSet n) := ∀ q ∈ S, realizes t q

theorem block_iff {S : DataSet n} {a b : Fin n} :
    blocked S a b = true ↔ ∃ q ∈ S, hits q a b := by
  simp [blocked,hits]

theorem block_apart {S : DataSet n} (hm : Models t S) {a b : Fin n}
    (h : blocked S a b = true) : Apart t a b := by
  obtain ⟨q,hq,hh⟩ := block_iff.1 h
  have k := (hm q hq).1
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  exacts [k, k.symm]

theorem consistent_of {S : DataSet n} {g : Graph n}
    (hp : PO t) (hm : Models t S) (hg : Below t g) : consistent S g = true := by
  refine List.all_eq_true.2 fun ⟨a,b⟩ hab => ?_
  have hn : blocked S a b = false := Bool.eq_false_iff.2 fun hb => by
    simpa [hg _ _ hab] using (block_apart hm hb).1
  simp only [hn, Bool.not_false, Bool.true_and, decide_eq_true_eq]
  exact (em _).imp_right fun h h' => h (hp.2.1 _ _ (hg _ _ hab) (hg _ _ h'))

def Safe (S : DataSet n) (g : Graph n) :=
  Diag g ∧ ∀ u, PO u → Models u S → Below u g

theorem force_safe {S : DataSet n} {g : Graph n} (hs : Safe S g) (q : Quad n) :
    Safe (q :: S) (forceQuad g q) := by
  refine ⟨fun x => close_mem <| close_mem <| close_mem <| close_mem <| hs.1 x, fun u hp hm => ?_⟩
  obtain ⟨_,h1,h2,h3,h4,_⟩ := hm q (.head _)
  exact close_below hp (close_below hp (close_below hp (close_below hp
    (hs.2 u hp fun r hr => hm r (.tail _ hr)) h1) h2) h3) h4

theorem select_path {S qs R : DataSet n} {g : Graph n}
    (hp : PO t) (hs : Safe S g) (hm : Models t S) (hr : S ⊆ R) (hq : qs ⊆ R) :
    ∃ D k, (D,k) ∈ chooseData S g qs ∧ Safe D k ∧ Models t D ∧ D ⊆ R ∧ S ⊆ D ∧
      ∀ q ∈ qs, realizes t q → ∀ a b, hits q a b → blocked D a b = true := by
  induction qs generalizing S g with
  | nil => exact ⟨S,g,.head _,hs,hm,hr,.refl _,nofun⟩
  | cons q qs ih =>
    rw [List.cons_subset] at hq
    rw [chooseData]
    by_cases take : realizes t q ∧ blocked S q.1 q.2.1 ≠ true
    · have hs' := force_safe hs q
      have hm' : Models t (q :: S) := List.forall_mem_cons.2 ⟨take.1,hm⟩
      obtain ⟨D,k,hk,h1,h2,h3,h4,h5⟩ := ih hs' hm' (List.cons_subset.2 ⟨hq.1,hr⟩) hq.2
      refine ⟨D,k,List.mem_append_left _ ?_,h1,h2,h3,fun x hx => h4 (.tail _ hx),
        List.forall_mem_cons.2 ⟨fun _ _ _ h => block_iff.2 ⟨q,h4 (.head _),h⟩,h5⟩⟩
      simpa [consistent_of hp hm' (hs'.2 t hp hm'),take.2] using hk
    · obtain ⟨D,k,hk,h1,h2,h3,h4,h5⟩ := ih hs hm hr hq.2
      refine ⟨D,k,List.mem_append_right _ hk,h1,h2,h3,h4,
        List.forall_mem_cons.2 ⟨fun h a b hab => ?_,h5⟩⟩
      obtain ⟨w,hw,hh⟩ := block_iff.1 (by_contra fun hb => take ⟨h,hb⟩)
      refine block_iff.2 ⟨w,h4 hw,?_⟩
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      exacts [hh, hh.symm]

def Fixes (S : DataSet n) (e : Equiv.Perm (Fin n)) :=
  ∀ x, active S x = true → e x = x

theorem sorted_perm (S : DataSet n) (d : Fin n → ℕ) :
    ∃ e : Equiv.Perm (Fin n), Fixes S e ∧
      ∀ a b, a < b → active S a ≠ true → active S b ≠ true → d (e a) ≤ d (e b) := by
  let φ := monoEquivOfFin {x // active S x ≠ true} rfl
  let f i := d (φ i)
  refine ⟨.ofSubtype (φ.symm.toEquiv.trans ((Tuple.sort f).trans φ.toEquiv)),
    fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_not_intro hx), fun a b h ha hb => ?_⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem (a := a) _ ha, Equiv.Perm.ofSubtype_apply_of_mem (a := b) _ hb]
  exact Tuple.monotone_sort f (φ.symm.monotone
    (show (⟨a,ha⟩ : {x // active S x ≠ true}) ≤ ⟨b,hb⟩ from h.le))

theorem fixed_quad {S : DataSet n} {e : Equiv.Perm (Fin n)} (hf : Fixes S e)
    {q : Quad n} (hq : q ∈ S) :
    e q.1 = q.1 ∧ e q.2.1 = q.2.1 ∧ e q.2.2.1 = q.2.2.1 ∧ e q.2.2.2 = q.2.2.2 := by
  obtain ⟨a,b,j,m⟩ := q
  refine ⟨hf _ ?_,hf _ ?_,hf _ ?_,hf _ ?_⟩ <;> exact List.any_eq_true.2 ⟨_,hq,by simp⟩

def Ready (t : Table n) (S : DataSet n) :=
  PO t ∧ Models t S ∧ (∀ a b, Apart t a b → blocked S a b = true) ∧
  ∀ a b, a < b → active S a ≠ true → active S b ≠ true → t a b = true

theorem normalize {S : DataSet n} (hp : PO t) (hm : Models t S)
    (hc : ∀ a b, Apart t a b → blocked S a b = true) :
    ∃ u, Iso t u ∧ Ready u S := by
  obtain ⟨e,hf,hs⟩ := sorted_perm S (degree t)
  let u : Table n := fun a b => t (e a) (e b)
  have hu : PO u := ⟨fun a => hp.1 _, fun a b h k => e.injective (hp.2.1 _ _ h k),
    fun a b c h k => hp.2.2 _ _ _ h k⟩
  have hm' : Models u S := fun q hq => by
    simp only [realizes, Apart, bounds, u, fixed_quad hf hq]
    obtain ⟨hi,hj,hk,hl,hm0,hub,hlb⟩ := hm q hq
    exact ⟨hi,hj,hk,hl,hm0,fun z => hub (e z),fun z => hlb (e z)⟩
  have hc' : ∀ a b, Apart u a b → blocked S a b = true := fun a b hab => by
    obtain ⟨q,hq,hh⟩ := block_iff.1 (hc (e a) (e b) hab)
    obtain ⟨h1,h2,_⟩ := fixed_quad hf hq
    rw [hits, ← h1, ← h2] at hh
    exact block_iff.2 ⟨q,hq,by simpa [hits] using hh⟩
  refine ⟨u,⟨e.symm,by simp [u]⟩,hu,hm',hc',fun a b hab ha hb => by_contra fun h => ?_⟩
  obtain ⟨⟨x,y,j,m⟩,hq,hh⟩ := block_iff.1 (hc' a b ⟨Bool.eq_false_iff.2 h,
    Bool.eq_false_iff.2 fun k => (hs a b hab ha hb).not_gt (Finset.card_lt_card
      ⟨fun z hz => by
        simp at hz ⊢
        exact hp.2.2 _ _ _ hz k,
      fun sub => e.injective.ne hab.ne' (hp.2.1 _ _ k (by
        simpa using @sub (e a) (by simp [hp.1])))⟩)⟩)
  exact ha (List.any_eq_true.2 ⟨_,hq,by rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp⟩)

def Done (t : Table n) (g : Graph n) (a b : Fin n) :=
  (t a b = true → (a,b) ∈ g) ∧ (t b a = true → (b,a) ∈ g)

theorem one_step {S : DataSet n} {g : Graph n} (hr : Ready t S)
    (hd : Diag g) (hg : Below t g) (a b : Fin n) (hab : a < b) :
    ∃ k ∈ choices S g (a,b), g ⊆ k ∧ Below t k ∧ Done t k a b := by
  have done : ∀ (k : Graph n) x y, x ≠ y → t x y = true → (x,y) ∈ k → Done t k x y :=
    fun _ _ _ ne ht hk => ⟨fun _ => hk, fun hu => absurd (hr.1.2.1 _ _ ht hu) ne⟩
  simp only [choices]
  split
  next h =>
    refine ⟨g,.head _,.refl _,hg,?_⟩
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h | h
    · obtain ⟨x,y⟩ := block_apart hr.2.1 h
      simp [Done,x,y]
    · exact done g _ _ hab.ne (hg _ _ h) h
    · exact (done g _ _ hab.ne' (hg _ _ h) h).symm
  next h =>
    refine Exists.elim (?_ : ∃ p : Edge n, p ∈ _ ∧ t p.1 p.2 = true ∧ Done t (closeEdge g p) a b)
      fun p ⟨hm,ht,dn⟩ => have hk := close_below hr.1 hg ht
      ⟨_,List.mem_filter.2 ⟨List.mem_map_of_mem hm,consistent_of hr.1 hr.2.1 hk⟩,
        fun _ => close_mem,hk,dn⟩
    by_cases ht : t a b = true
    · exact ⟨(a,b),by split <;> simp,ht,done _ _ _ hab.ne ht (close_self _ hd _ _)⟩
    · have ht' : t b a = true := by_contra fun hn => h (by
        simp [hr.2.2.1 a b ⟨Bool.eq_false_iff.2 ht,Bool.eq_false_iff.2 hn⟩])
      refine ⟨(b,a),?_,ht',(done _ _ _ hab.ne' ht' (close_self _ hd _ _)).symm⟩
      split
      · simp
      next hn =>
        rw [Bool.or_eq_true,not_or] at hn
        exact absurd (hr.2.2.2 a b hab hn.1 hn.2) ht

theorem orient_complete {S : DataSet n} (hr : Ready t S) (ps : Graph n)
    (g : Graph n) (hd : Diag g) (hg : Below t g) (hs : ∀ p ∈ ps, p.1 < p.2)
    (hc : ∀ a b, a < b → (a,b) ∈ ps ∨ Done t g a b) : t ∈ orient S g ps := by
  induction ps generalizing g with
  | nil =>
    refine List.mem_singleton.2 (funext₂ fun a b => Bool.eq_iff_iff.2
      ⟨fun ht => decide_eq_true ?_, fun h => hg _ _ (of_decide_eq_true h)⟩)
    rcases lt_trichotomy a b with h | rfl | h
    exacts [((hc a b h).resolve_left (by simp)).1 ht, hd _,
      ((hc b a h).resolve_left (by simp)).2 ht]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨k,hk,sub,hb,done⟩ := one_step hr hd hg a b (hs _ (.head _))
    refine List.mem_flatMap.2 ⟨k,hk,ih k (fun x => sub (hd x)) hb (fun p hp => hs p (.tail _ hp))
      fun x y hxy => ?_⟩
    obtain h | h := hc x y hxy
    · obtain _ | ⟨_,he⟩ := h
      exacts [.inr done, .inl he]
    · exact .inr (h.imp (sub <| · ·) (sub <| · ·))

theorem schedule_iff {S : DataSet n} {a b : Fin n} :
    (a,b) ∈ schedule S ↔ a < b := by
  simp [schedule,pairs]
  grind

theorem candidate_complete {R : DataSet n} (hv : Valid R t) :
    ∃ u ∈ candidates R, Iso t u := by
  have hs : Safe [] ((List.finRange n).map fun a => (a,a)) :=
    ⟨fun a => List.mem_map_of_mem (List.mem_finRange a), fun u hp _ a b hab => by
      obtain ⟨x,_,⟨⟩⟩ := List.mem_map.1 hab
      exact hp.1 _⟩
  obtain ⟨S,g,hpath,hsafe,hm,hsub,_,hcov⟩ :=
    select_path hv.1 hs nofun (List.nil_subset (pool R)) (.refl _)
  obtain ⟨u,hi,hr⟩ := normalize hv.1 hm fun a b h =>
    let ⟨q,hq,hh,k⟩ := hv.2 a b h
    hcov q hq k a b hh
  exact ⟨u,List.mem_flatMap.2 ⟨(S,g),hpath,List.mem_filter.2
    ⟨orient_complete hr _ _ hsafe.1 (hsafe.2 u hr.1 hr.2.1) (fun _ => schedule_iff.1)
      fun _ _ h => .inl (schedule_iff.2 h), (Bool.and_eq_true _ _).mpr
    ⟨List.all_eq_true.2 fun q hq => decide_eq_true (hr.2.1 q hq), decide_eq_true
      ⟨hr.1,fun a b hab =>
        let ⟨q,hq,hh⟩ := block_iff.1 (hr.2.2.1 a b hab)
        ⟨q,hsub hq,hh,hr.2.1 q hq⟩⟩⟩⟩⟩,hi⟩

theorem chain_bound (ps g : Graph n) : (orient [] g ps).length ≤ 1 := by
  induction ps generalizing g with
  | nil => simp [orient]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [orient,choices,active,List.any_nil,Bool.false_or,Bool.false_eq_true,if_false]
    split
    · simpa using ih g
    · simp only [List.map_cons,List.map_nil,List.filter_cons]
      split <;> simp [ih]

end OMA.S_mo_364816_c2

open OMA.S_mo_364816_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_364816_c2.main := by
  classical
  intro n R
  have reduce : ∀ ts : List (Table n), reduceIso ts = ts.pwFilter (¬Iso · ·) := fun ts => by
    induction ts with
    | nil => rfl
    | cons a ts ih =>
      rw [reduceIso, ih]
      split <;> rename_i h <;> simp [same_iff] at h
      exacts [(List.pwFilter_cons_of_neg (by simpa)).symm, (List.pwFilter_cons_of_pos (by simpa)).symm]
  rw [enumerate, reduce]
  refine ⟨fun t ht => ?_, fun t ht => ?_, List.pairwise_pwFilter _, chain_bound _,
    fun S g a b hb hg => List.all_eq_false.2 ⟨_,hg,by simp [hb]⟩⟩
  · obtain ⟨⟨S,g⟩,_,h⟩ := List.mem_flatMap.1 (List.pwFilter_subset _ ht)
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.1 h).2).2
  · obtain ⟨u,hu,hi⟩ := candidate_complete ht
    by_contra! h
    exact (List.forall_mem_pwFilter (R := (¬Iso · ·))
      (fun k => not_and_or.1 fun j => k (transIso j.1 j.2)) u _).1
      (fun v hv k => h v hv (transIso hi k)) u hu ⟨.refl _,fun _ _ => rfl⟩
