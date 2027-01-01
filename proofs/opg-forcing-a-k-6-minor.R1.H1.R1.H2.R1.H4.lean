import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @Qwert-ly

namespace TriangleMinor

open Set
open scoped Classical
open OMA.S_opg_forcing_a_k_6_minor

variable {V : Type} {G : SimpleGraph V} {U W : Set V} {x y z : V}

private inductive Path (G : SimpleGraph V) (U : Set V) (x : V) : V → Prop
  | self (hx : x ∈ U) : Path G U x x
  | step {y' z' : V} (p : Path G U x y') (e : G.Adj y' z') (hz : z' ∈ U) : Path G U x z'

private theorem Path.left (p : Path G U x y) : x ∈ U := by
  induction p with
  | self h => exact h
  | step _ _ _ ih => exact ih

private theorem Path.right (p : Path G U x y) : y ∈ U := by
  cases p with
  | self h => exact h
  | step _ _ h => exact h

private theorem Path.weaken (p : Path G U x y) (h : U ⊆ W) : Path G W x y := by
  induction p with
  | self a => exact .self (h a)
  | step _ e b ih => exact .step ih e (h b)

private theorem Path.join (p : Path G U x y) (q : Path G U y z) : Path G U x z := by
  induction q with
  | self => exact p
  | step _ e b ih => exact .step ih e b

private theorem Path.rev (p : Path G U x y) : Path G U y x := by
  induction p with
  | self a => exact .self a
  | step p e b ih => exact (Path.step (.self b) e.symm p.right).join ih

private def Coh (G : SimpleGraph V) (U : Set V) :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → Path G U x y

private def comp (G : SimpleGraph V) (U : Set V) (x : V) : Set V :=
  {y | Path G U x y}

private theorem inside : comp G U x ⊆ U := fun _ p => Path.right p

private theorem own (a : x ∈ U) : x ∈ comp G U x := Path.self a

private theorem along (a : y ∈ comp G U x) (e : G.Adj y z) (b : z ∈ U) :
    z ∈ comp G U x := Path.step a e b

private theorem follow {P : V → Prop} (p : Path G U x y) (a : P x)
    (f : ∀ u v, u ∈ U → v ∈ U → G.Adj u v → P u → P v) : P y := by
  induction p with
  | self => exact a
  | step p e b ih => exact f _ _ p.right b e ih

private theorem restricted (p : Path G U x y) : Path G (comp G U x) x y := by
  induction p with
  | self a => exact .self (own a)
  | step p e b ih => exact .step ih e (along ih.right e b)

private theorem coherent : Coh G (comp G U x) :=
  fun _ a _ b => (restricted a).rev.join (restricted b)

private theorem Coh.add (h : Coh G U) (a : x ∈ U) (e : G.Adj x y) :
    Coh G (insert y U) := by
  have key : ∀ z ∈ insert y U, Path G (insert y U) x z := by
    rintro z (rfl | hz)
    · exact .step (.self (Or.inr a)) e (Or.inl rfl)
    · exact (h a hz).weaken (subset_insert _ _)
  exact fun _ c _ d => (key _ c).rev.join (key _ d)

private theorem asConnected (h : Coh G U) (n : U.Nonempty) : (G.induce U).Connected := by
  obtain ⟨a, ha⟩ := n
  refine { preconnected := ?_, nonempty := ⟨⟨a, ha⟩⟩ }
  rintro ⟨b,hb⟩ ⟨c,hc⟩
  have p := h hb hc
  induction p with
  | self => exact .refl _
  | @step y z p e hz ih =>
    exact (ih p.right).trans (SimpleGraph.Adj.reachable
      (show (G.induce U).Adj ⟨y,p.right⟩ ⟨z,hz⟩ from e))

private def Touch (G : SimpleGraph V) (U : Set V) (v : V) := ∃ u ∈ U, G.Adj u v

private theorem crossing (p : Path G U x y) (a : x ∉ W) (b : y ∈ W) :
    ∃ v ∈ W, ∃ u ∈ U \ W, G.Adj u v := by
  induction p with
  | self => exact (a b).elim
  | @step u v p e hv ih =>
    by_cases hu : u ∈ W
    · exact ih hu
    · exact ⟨v,b,u,⟨p.right,hu⟩,e⟩

variable [Finite V]

private theorem positiveCard {A : Set V} : 0 < A.ncard ↔ A.Nonempty :=
  Set.ncard_pos (Set.toFinite A)

private theorem bigger {s t : Set V} (h : s ⊆ t) (a : x ∈ t) (b : x ∉ s) :
    s.ncard < t.ncard := ncard_lt_ncard ⟨h, fun k => b (k a)⟩

private theorem maximize {P : Set V → Prop} (h : ∃ s, P s) :
    ∃ s, P s ∧ ∀ t, P t → t.ncard ≤ s.ncard := by
  obtain ⟨s,a,b⟩ := Set.exists_max_image {s | P s} Set.ncard (Set.toFinite _) h
  exact ⟨s,a,b⟩

private theorem minimize {P : Set V → Prop} (h : ∃ s, P s) :
    ∃ s, P s ∧ ∀ t, P t → s.ncard ≤ t.ncard := by
  obtain ⟨s,a,b⟩ := Set.exists_min_image {s | P s} Set.ncard (Set.toFinite _) h
  exact ⟨s,a,b⟩

-- Moving the frontier of a connected set one vertex at a time.
private theorem peel (h : Coh G U) {K L : Set V} (r : V) (hr : r ∈ U)
    (_hk : K ⊆ U) (large : 1 < K.ncard)
    (ports : ∀ v ∈ U, ∀ t ∈ K, t ≠ v →
      ∃ w ∈ L, w ∈ comp G (U \ {v}) t) :
    ∃ v ∈ L, v ∈ U ∧ v ≠ r ∧ K \ {v} ⊆ comp G (U \ {v}) r := by
  have other : ∀ v, ∃ t ∈ K, t ≠ v := by
    intro v
    by_contra! a
    have le := ncard_le_ncard (show K ⊆ {v} from fun t ht => a t ht)
    rw [ncard_singleton] at le
    omega
  let P := fun S : Set V => ∃ v ∈ L, v ∈ U ∧ v ≠ r ∧ S = comp G (U \ {v}) r
  obtain ⟨t,ht,ne⟩ := other r
  obtain ⟨w,hw,pw⟩ := ports r hr t ht ne
  obtain ⟨S,⟨v,hv,av,nv,rfl⟩,mx⟩ := maximize (P := P)
    ⟨_,w,hw,(inside pw).1,(inside pw).2,rfl⟩
  refine ⟨v,hv,av,nv,?_⟩
  rintro u ⟨hu,nu⟩
  by_contra no
  obtain ⟨b,hb,pb⟩ := ports v av u hu nu
  have nb : b ∉ comp G (U \ {v}) r :=
    fun p => no (Path.join p (Path.rev pb))
  have br : b ≠ r := by
    rintro rfl
    exact nb (own ⟨hr,Ne.symm nv⟩)
  have sub : comp G (U \ {v}) r ⊆ comp G (U \ {b}) r := by
    intro i hi
    exact (restricted hi).weaken fun j hj => ⟨(inside hj).1, fun e =>
      nb (show b ∈ comp G (U \ {v}) r from (show j = b from e) ▸ hj)⟩

  have reach : v ∈ comp G (U \ {b}) r := by
    have key : ∀ i ∈ U, i ∈ comp G (U \ {v}) r ∨ v ∈ comp G (U \ {b}) r := by
      intro i ai
      apply follow (P := fun l => l ∈ comp G (U \ {v}) r ∨ v ∈ comp G (U \ {b}) r)
        (h hr ai) (Or.inl (own ⟨hr,Ne.symm nv⟩))
      rintro l m _ am edge (hl | done')
      · by_cases eq : m = v
        · subst m
          exact Or.inr (along (sub hl) edge ⟨av,Ne.symm (inside pb).2⟩)
        · exact Or.inl (along hl edge ⟨am,eq⟩)
      · exact Or.inr done'
    exact (key v av).resolve_left fun a => (inside a).2 rfl
  exact (Nat.not_le_of_lt (bigger sub reach (fun p => (inside p).2 rfl)))
    (mx _ ⟨b,hb,(inside pb).1,br,rfl⟩)

private theorem grow {K A₀ : Set V} {s r : V} {k : ℕ}
    (ca : Coh G A₀) (sa : s ∈ A₀) (au : A₀ ⊆ U) (rr : r ∈ U \ A₀)
    (hk : 0 < k) (init : K ⊆ A₀ ∪ comp G (U \ A₀) r)
    (mass : k ≤ (K ∩ comp G (U \ A₀) r).ncard)
    (avoid : ∀ v ∈ U \ A₀, ∀ t ∈ K, t ≠ v → Path G (U \ {v}) s t) :
    ∃ A B : Set V, A₀ ⊆ A ∧ r ∈ B ∧ A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
      Coh G A ∧ Coh G B ∧ K ⊆ A ∪ B ∧ B = comp G (U \ A) r ∧ (K ∩ B).ncard = k := by
  let P := fun B : Set V => ∃ A : Set V, A₀ ⊆ A ∧ A ⊆ U ∧ Coh G A ∧
    r ∈ U \ A ∧ B = comp G (U \ A) r ∧ K ⊆ A ∪ B ∧ k ≤ (K ∩ B).ncard
  obtain ⟨B,⟨A,sub,su,co,ra,eq,cov,le⟩,mn⟩ :=
    minimize (P := P) ⟨_,A₀,Subset.rfl,au,ca,rr,rfl,init,mass⟩
  have cb : Coh G B := eq.symm ▸ (show Coh G (comp G (U \ A) r) from coherent)
  have bs : B ⊆ U \ A := by rw [eq]; exact inside
  have rb : r ∈ B := by rw [eq]; exact own ra
  have close : ∀ i ∈ B, ∀ j ∈ U \ A, G.Adj i j → j ∈ B := by
    rw [eq]
    exact fun _ ai _ aj e => along ai e aj
  refine ⟨A,B,sub,rb,su,fun _ a => (bs a).1,
    disjoint_left.mpr (fun _ a b => (bs b).2 a),co,cb,cov,eq,?_⟩
  by_contra ne
  let L := {v | Touch G A v}
  have ports : ∀ v ∈ B, ∀ t ∈ K ∩ B, t ≠ v →
      ∃ w ∈ L, w ∈ comp G (B \ {v}) t := by
    intro v hv t ht nt
    let D := comp G (B \ {v}) t
    have ns : s ∉ D := fun a => (bs (inside a).1).2 (sub sa)
    have p := avoid v ⟨(bs hv).1,fun a => (bs hv).2 (sub a)⟩ t ht.1 nt
    obtain ⟨w,hw,i,hi,e⟩ := crossing p ns (own ⟨ht.2,nt⟩)
    refine ⟨w,⟨i,?_,e⟩,hw⟩
    by_contra a
    exact hi.2 (along hw e.symm ⟨close w (inside hw).1 i ⟨hi.1.1,a⟩ e.symm,hi.1.2⟩)
  obtain ⟨v,⟨i,ai,e⟩,hv,nv,keep⟩ := peel cb r rb inter_subset_right
    (show 1 < (K ∩ B).ncard by omega) ports
  let D := comp G (U \ insert v A) r
  have rd : r ∈ U \ insert v A := ⟨ra.1,fun a => a.elim (Ne.symm nv) ra.2⟩
  have db : D ⊆ B := by
    intro j hj
    rw [eq]
    exact Path.weaken hj (fun _ a => ⟨a.1,fun b => a.2 (Or.inr b)⟩)
  have vd : v ∉ D := fun a => (inside a).2 (Or.inl rfl)
  have kd : (K ∩ B) \ {v} ⊆ K ∩ D := by
    intro j hj
    refine ⟨hj.1.1,Path.weaken (keep hj) ?_⟩
    exact fun _ a => ⟨(bs a.1).1,fun b => b.elim a.2 (bs a.1).2⟩
  have m := ncard_le_ncard_sdiff_add_ncard (K ∩ B) {v}
  rw [ncard_singleton] at m
  have l := ncard_le_ncard kd
  apply (Nat.not_le_of_lt (bigger db hv vd))
  apply mn
  refine ⟨insert v A,sub.trans (subset_insert _ _),insert_subset (bs hv).1 su,
    co.add ai e,rd,rfl,?_,by omega⟩
  intro j aj
  by_cases jv : j = v
  · exact Or.inl (Or.inl jv)
  exact (cov aj).elim (fun a => Or.inl (Or.inr a)) (fun b => Or.inr (kd ⟨⟨aj,b⟩,jv⟩).2)

private theorem splitSides {K : Set V} {h : V} {k : ℕ}
    (hu : h ∉ U) (ks : K ⊆ U) (hk : 0 < k) (big : 2*k ≤ K.ncard)
    (robust : ∀ v, ∀ x ∈ K, x ≠ v → ∀ y ∈ K, y ≠ v →
      Path G (U \ {v}) x y)
    (root : ∀ v ∈ U, ∀ x ∈ K, x ≠ v → Path G (insert h U \ {v}) h x) :
    ∃ A B : Set V, A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧ Coh G A ∧ Coh G B ∧
      Touch G A h ∧ Touch G B h ∧ k ≤ (K ∩ A).ncard ∧ k ≤ (K ∩ B).ncard ∧
      ∃ b ∈ B, Touch G A b := by
  have nh : ∀ x ∈ U, x ≠ h := by
    rintro _ a rfl
    exact hu a
  have conn : ∀ x ∈ K, ∀ y ∈ K, Path G U x y := fun x a y b =>
    (robust h x a (nh x (ks a)) y b (nh y (ks b))).weaken sdiff_subset
  obtain ⟨x,y,hx,hy,ne⟩ := (one_lt_ncard_iff (Set.toFinite K)).mp (show 1 < K.ncard by omega)
  obtain ⟨r,hr,u,au,e⟩ := crossing (root y (ks hy) x hx ne)
    (show h ∉ comp G U x from fun a => hu (inside a)) (own (ks hx))
  have er : G.Adj r h := by
    rcases au.1.1 with eq | a
    · change u = h at eq
      exact eq ▸ e.symm
    · exact (au.2 (along hr e.symm a)).elim
  have single : Coh G {h} := by
    intro i ai j aj
    have e : i = j := (show i = h from ai).trans (show j = h from aj).symm
    cases e
    exact .self ai
  have un : insert h U \ {h} = U := by
    ext i
    exact ⟨fun a => a.1.resolve_left a.2,fun a => ⟨Or.inr a,nh i a⟩⟩
  have inc : K ⊆ comp G (insert h U \ {h}) r := by
    rw [un]
    exact fun z hz => (Path.rev hr).join (conn x hx z hz)
  obtain ⟨A,B,ha,rb,asub,bsub,dis,ca,cb,cov,_,num⟩ :=
    grow (U := insert h U) (K := K) (k := K.ncard - 1) single
      (show h ∈ ({h} : Set V) from rfl) (singleton_subset_iff.mpr (Or.inl rfl))
      (show r ∈ insert h U \ {h} by rw [un]; exact inside hr) (by omega)
      (inc.trans subset_union_right) (by rw [inter_eq_self_of_subset_left inc]; omega)
      (by rw [un]; exact root)
  have ha := ha (show h ∈ ({h} : Set V) from rfl)
  have bu : B ⊆ U := fun _ a => (bsub a).resolve_left (fun eq =>
    disjoint_left.mp dis ha (eq ▸ a))
  have ex : ∃ t ∈ K, t ∉ B := by
    by_contra! allB
    rw [inter_eq_self_of_subset_left (show K ⊆ B from allB)] at num
    omega
  obtain ⟨t,ht,nt⟩ := ex
  have ta := (cov ht).resolve_right nt
  let D := comp G (A ∩ U) t
  have td : t ∈ D := own ⟨ta,ks ht⟩
  have td' : Touch G D h := by
    have no : h ∉ D := fun a => hu (inside a).2
    obtain ⟨i,hi,j,hj,ej⟩ := crossing (ca ha ta) no td
    rcases asub hj.1 with eq | ju
    · exact ⟨i,hi,eq ▸ ej.symm⟩
    · exact (hj.2 (along hi ej.symm ⟨hj.1,ju⟩)).elim
  have bd : B ⊆ U \ D :=
    fun i a => ⟨bu a,fun b => disjoint_left.mp dis (inside b).1 a⟩
  have bc : B ⊆ comp G (U \ D) r := fun _ a => (cb rb a).weaken bd
  have cover : K ⊆ D ∪ comp G (U \ D) r := by
    intro i ai
    by_cases ib : i ∈ B
    · exact Or.inr (bc ib)
    have le := ncard_le_ncard (show insert i (insert t (K ∩ B)) ⊆ K from
      insert_subset ai (insert_subset ht inter_subset_left))
    by_cases it : i = t
    · exact Or.inl (it.symm ▸ td)
    rw [ncard_insert_of_notMem (show i ∉ insert t (K ∩ B) from
      fun a => a.elim it (fun b => ib b.2)),
      ncard_insert_of_notMem (show t ∉ K ∩ B from fun a => nt a.2)] at le
    omega
  have le := ncard_le_ncard (inter_subset_inter (Subset.rfl : K ⊆ K) bc)
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk
  have hkbig : k + 1 ≤ K.ncard := (show k + 1 ≤ 2*k by omega).trans big
  have hkB : k ≤ (K ∩ B).ncard := by
    rw [num]
    exact Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hkbig)
  have mass : k ≤ (K ∩ comp G (U \ D) r).ncard := hkB.trans le
  obtain ⟨E,F,te,rf,eu,fu,df,ce,cf,ef,eqF,nf⟩ :=
    grow (G := G) (k := k) coherent td (fun _ a => (inside a).2) (bd rb)
      hk cover mass (fun v av => robust v t ht (fun eq => av.2 (eq ▸ td)))
  have ne' : k ≤ (K ∩ E).ncard := by
    have a := ncard_le_ncard (show K ⊆ (K ∩ E) ∪ (K ∩ F) from
      fun i ai => (ef ai).elim (fun b => Or.inl ⟨ai,b⟩) (fun b => Or.inr ⟨ai,b⟩))
    have b := ncard_union_le (K ∩ E) (K ∩ F)
    omega
  obtain ⟨a,ad,ea⟩ := td'
  refine ⟨E,F,eu,fu,df,ce,cf,⟨a,te ad,ea⟩,⟨r,rf,er⟩,ne',nf.ge,?_⟩
  obtain ⟨b,bf,c,hc,ec⟩ := crossing ((conn t ht x hx).join hr)
    (disjoint_left.mp df (te td)) rf
  refine ⟨b,bf,c,?_,ec⟩
  by_contra no
  rw [eqF] at bf
  exact hc.2 (eqF.symm ▸ (show c ∈ comp G (U \ E) r from along bf ec.symm ⟨hc.1,no⟩))


-- A connected set with a small boundary is extended until a further
-- extension would leave no triangle beyond the boundary.
private def Rim (G : SimpleGraph V) (U X : Set V) :=
  {v | v ∈ U ∧ v ∉ X ∧ Touch G X v}

private def Far (G : SimpleGraph V) (U X : Set V) :=
  (U \ X) \ Rim G U X

private def Allowed (G : SimpleGraph V) (L U : Set V) (k : ℕ) (X : Set V) :=
  X ⊆ U ∧ Coh G X ∧ (Rim G U X).ncard ≤ k+1 ∧ (L ∩ Far G U X).Nonempty

omit [Finite V] in
private theorem noTouch {X : Set V} (a : x ∈ Far G U X) : ¬ Touch G X x :=
  fun t => a.2 ⟨a.1.1,a.1.2,t⟩

private theorem extendImpossible {X C : Set V} {k : ℕ} {L : Set V}
    (_good : Allowed G L U k X)
    (mx : ∀ Y, Allowed G L U k Y → Y.ncard ≤ X.ncard)
    (small : C.ncard ≤ k+1) (_xc : Disjoint X C)
    (a : x ∈ (U \ C) \ X)
    (joinX : ∀ i ∈ X, Path G (U \ C) x i)
    (b : y ∈ (U \ C) ∩ L) (no : ¬ Path G (U \ C) x y) : False := by
  let Y := comp G (U \ C) x
  have sub : X ⊆ Y := fun i ai => joinX i ai
  have rim : Rim G U Y ⊆ C := by
    rintro v ⟨uv,nv,i,hi,e⟩
    by_contra nv'
    exact nv (along hi e ⟨uv,nv'⟩)
  exact (Nat.not_le_of_lt (bigger sub (own a.1) a.2)) (mx Y
    ⟨fun _ h => (inside h).1,coherent,(ncard_le_ncard rim).trans small,
      y,b.2,⟨b.1.1,no⟩,fun h => b.1.2 (rim h)⟩)

private theorem fromRim {X C : Set V} {k : ℕ} {L : Set V}
    (good : Allowed G L U k X)
    (mx : ∀ Y, Allowed G L U k Y → Y.ncard ≤ X.ncard)
    (small : C.ncard ≤ k+1) (xc : Disjoint X C)
    (a : x ∈ Rim G U X \ C) (b : y ∈ (U \ C) ∩ L) :
    Path G (U \ C) x y := by
  by_contra no
  refine extendImpossible good mx small xc ⟨⟨a.1.1,a.2⟩,a.1.2.1⟩ ?_ b no
  obtain ⟨i,hi,e⟩ := a.1.2.2
  have sub : X ⊆ U \ C := fun j hj => ⟨good.1 hj,disjoint_left.mp xc hj⟩
  intro j hj
  exact (Path.step (U := U \ C) (.self ⟨a.1.1,a.2⟩) e.symm (sub hi)).join
    ((good.2.1 hi hj).weaken sub)

private theorem few {s : Set V} (le : s.ncard ≤ 1) {a b : V} (ha : a ∈ s) (hb : b ∈ s) :
    a = b := by
  by_contra ne
  have p := ncard_le_ncard (show ({a,b} : Set V) ⊆ s from
    insert_subset ha (singleton_subset_iff.mpr hb))
  rw [ncard_pair ne] at p
  omega

private theorem smallSide {S D : Set V} (small : S.ncard ≤ 3) (C : Set V)
    (d : Disjoint C D) : (S ∩ C).ncard ≤ 1 ∨ (S ∩ D).ncard ≤ 1 := by
  have l := ncard_le_ncard (show (S ∩ C) ∪ (S ∩ D) ⊆ S from
    union_subset inter_subset_left inter_subset_left)
  have dis : Disjoint (S ∩ C) (S ∩ D) := d.mono inter_subset_right inter_subset_right
  rw [ncard_union_eq dis] at l
  omega

private def Terminals (G : SimpleGraph V) (L U : Set V) (k : ℕ) (q : V) (K : Set V) :=
  ∀ C : Set V, C ⊆ U \ L → C.ncard ≤ k →
    ∀ x ∈ K ∩ U, x ∉ C → ∀ y ∈ K ∩ U, y ∉ C →
      Path G (U \ insert q C) x y

private def Room (G : SimpleGraph V) (L U X : Set V) (q t : V) :=
  ∀ D : Set V, t ∈ D → (Rim G U X ∩ D).ncard ≤ 1 →
    (∀ i ∈ L ∩ U, i ≠ q → G.Adj t i → i ∉ X → i ∈ D) →
    ∃ i ∈ L ∩ Far G U X, i ≠ q ∧ i ∈ D

private theorem roomFailure {L : Set V}
    (bip : ∀ i j, G.Adj i j → (i ∈ L ↔ j ∉ L))
    (twomore : ∀ q ∈ L, ∀ t, G.Adj q t →
      2 ≤ (G.neighborSet t \ {q}).ncard)
    {U X : Set V} {k : ℕ} (_bound : k ≤ 2)
    (good : Allowed G L U k X)
    (mx : ∀ Y, Allowed G L U k Y → Y.ncard ≤ X.ncard)
    (closed : ∀ t ∈ U, t ∉ L → G.neighborSet t ⊆ U)
    (q : V) (aq : q ∈ L ∩ Far G U X) (t : V) (at' : t ∈ G.neighborSet q ∩ U)
    (bad : ¬ Room G L U X q t) :
    t ∈ Rim G U X ∧ (∀ j ∈ L ∩ Far G U X, j = q) := by
  let S := Rim G U X
  let R := Far G U X
  have size : S.ncard ≤ k+1 := good.2.2.1
  have ru : R ⊆ U := fun _ a => a.1.1
  have cover : ∀ i ∈ R, G.neighborSet i ∩ U ⊆ R ∪ S := by
    intro i ai j aj
    by_cases b : j ∈ S
    · exact Or.inr b
    exact Or.inl ⟨⟨aj.2,fun h => noTouch ai ⟨j,h,(show G.Adj i j from aj.1).symm⟩⟩,b⟩
  have two : ∀ q ∈ L ∩ R, ∀ t ∈ G.neighborSet q ∩ U,
      G.neighborSet t \ {q} ⊆ L ∩ U := by
    intro q aq t at' i ai
    have nt := (bip q t at'.1).mp aq.1
    exact ⟨(bip _ _ (show G.Adj t i from ai.1).symm).mpr nt,closed t at'.2 nt ai.1⟩
  unfold Room at bad
  push Not at bad
  obtain ⟨D,td,sd,inc,no⟩ := bad
  have tx : t ∉ X := fun a => noTouch aq.2 ⟨t,a,(show G.Adj q t from at'.1).symm⟩
  have lands : ∀ i ∈ G.neighborSet t \ {q}, i ∉ X → i ∈ S ∩ D := by
    intro i ai nx
    have iu := two q aq t at' ai
    have id' := inc i iu ai.2 ai.1 nx
    exact ⟨by
      by_contra ns
      exact no i ⟨iu.1,⟨iu.2,nx⟩,ns⟩ ai.2 id',id'⟩
  have ts : t ∈ S := by
    by_contra ns
    have le := ncard_le_ncard (show G.neighborSet t \ {q} ⊆ S ∩ D from
      fun i ai => lands i ai (fun ix => ns ⟨at'.2,tx,i,ix,
        (show G.Adj t i from ai.1).symm⟩))
    have lo := twomore q aq.1 t at'.1
    change (S ∩ D).ncard ≤ 1 at sd
    omega
  have inX : G.neighborSet t \ {q} ⊆ X := by
    intro i ai
    by_contra ix
    exact (show G.Adj t i from ai.1).ne (few sd ⟨ts,td⟩ (lands i ai ix))
  refine ⟨ts,?_⟩
  intro j aj
  by_contra ne
  obtain ⟨i,hi,e⟩ := ts.2.2
  have sub : Rim G U (insert t X) ⊆ insert q (S \ {t}) := by
    rintro v ⟨uv,nv,w,hw,ew⟩
    by_cases vq : v = q
    · exact Or.inl vq
    have wx := hw.resolve_left fun eq =>
      nv (Or.inr (inX ⟨eq ▸ ew,vq⟩))
    exact Or.inr ⟨⟨uv,fun a => nv (Or.inr a),w,wx,ew⟩,fun a => nv (Or.inl a)⟩
  have le := ncard_le_ncard sub
  have lt := bigger (sdiff_subset : S \ {t} ⊆ S) ts (fun h => h.2 rfl)
  have plus := ncard_insert_le q (S \ {t})
  have jt : j ≠ t := fun eq => aj.2.2 (eq.symm ▸ ts)
  apply (Nat.not_le_of_lt (bigger (subset_insert t X) (Or.inl rfl) tx))
  apply mx
  exact ⟨insert_subset at'.2 good.1,good.2.1.add hi e,by omega,
    j,aj.1,⟨ru aj.2,fun a => a.elim jt aj.2.1.2⟩,
    fun a => (sub a).elim ne (fun h => aj.2.2 h.1)⟩

private theorem proveTerminals {L : Set V} {OK : V → Set V → Prop}
    (bip : ∀ i j, G.Adj i j → (i ∈ L ↔ j ∉ L))
    (twomore : ∀ q ∈ L, ∀ t, G.Adj q t →
      2 ≤ (G.neighborSet t \ {q}).ncard)
    (ok : ∀ q K, OK q K → K ⊆ G.neighborSet q)
    {U X : Set V} {k : ℕ} (bound : k ≤ 2)
    (good : Allowed G L U k X)
    (mx : ∀ Y, Allowed G L U k Y → Y.ncard ≤ X.ncard)
    (closed : ∀ t ∈ U, t ∉ L → G.neighborSet t ⊆ U)
    {q : V} {K : Set V} (aq : q ∈ L ∩ Far G U X) (hK : OK q K)
    (innerCase : X.Nonempty → Rim G U X ⊆ U \ L → (Rim G U X).ncard ≤ k →
      Terminals G L (Far G U X) (k-(Rim G U X).ncard) q K)
    (rm : ∀ t ∈ K ∩ U, Room G L U X q t) : Terminals G L U k q K := by
  let S := Rim G U X
  let R := Far G U X
  have size : S.ncard ≤ k+1 := good.2.2.1
  have ru : R ⊆ U := fun _ a => a.1.1
  have cover : ∀ i ∈ R, G.neighborSet i ∩ U ⊆ R ∪ S := by
    intro i ai j aj
    by_cases b : j ∈ S
    · exact Or.inr b
    exact Or.inl ⟨⟨aj.2,fun h => noTouch ai ⟨j,h,(show G.Adj i j from aj.1).symm⟩⟩,b⟩
  have two : ∀ q ∈ L ∩ R, ∀ t ∈ G.neighborSet q ∩ U,
      G.neighborSet t \ {q} ⊆ L ∩ U := by
    intro q aq t at' i ai
    have nt := (bip q t at'.1).mp aq.1
    exact ⟨(bip _ _ (show G.Adj t i from ai.1).symm).mpr nt,closed t at'.2 nt ai.1⟩
  intro C cu ck x ax nx y ay ny
  have far : ∀ i ∈ K ∩ U, i ∈ R ∪ S :=
    fun _ a => cover q aq.2 ⟨ok q K hK a.1,a.2⟩
  have high : ∀ i ∈ K ∩ U, i ∉ L := fun _ a => (bip _ _ (ok q K hK a.1)).mp aq.1
  have keep : ∀ i ∈ K ∩ U, i ∉ C → i ∈ (U \ insert q C) \ X := by
    intro i ai ni
    exact ⟨⟨ai.2,fun a => a.elim (fun e => high i ai (e.symm ▸ aq.1)) ni⟩,
      fun a => noTouch aq.2 ⟨i,a,(show G.Adj q i from ok q K hK ai.1).symm⟩⟩
  have low : ∀ i ∈ L ∩ U, i ≠ q → i ∈ U \ insert q C :=
    fun i ai ne => ⟨ai.2,fun a => a.elim ne (fun c => (cu c).2 ai.1)⟩
  have sm : (insert q C).ncard ≤ k+1 := (ncard_insert_le q C).trans (by omega)
  by_cases emp : X.Nonempty
  case neg =>
    have xd : Disjoint X (insert q C) := disjoint_left.mpr fun i a => (emp ⟨i,a⟩).elim
    obtain ⟨i,ai⟩ := positiveCard.mp (show 0 < (G.neighborSet y \ {q}).ncard by
      have := twomore q aq.1 y (ok q K hK ay.1)
      omega)
    have b := two q aq y ⟨ok q K hK ay.1,ay.2⟩ ai
    by_contra no
    exact extendImpossible good mx sm xd (keep x ax nx) (fun i a => (emp ⟨i,a⟩).elim)
      ⟨low i b ai.2,b.1⟩ (fun p => no (p.step (show G.Adj y i from ai.1).symm (keep y ay ny).1))
  by_cases sc : S ⊆ C
  · have sl := sc.trans cu
    have le := ncard_le_ncard sc
    have cut : C ∩ R ⊆ R \ L := fun _ a => ⟨a.2,(cu a.1).2⟩
    have csz := ncard_le_ncard (show S ∪ (C ∩ R) ⊆ C from union_subset sc inter_subset_left)
    have ds : Disjoint S (C ∩ R) := disjoint_left.mpr fun _ a b => b.2.2 a
    rw [ncard_union_eq ds] at csz
    have hS : (Rim G U X).ncard ≤ k := by
      change S.ncard ≤ k
      exact (Nat.le_add_right _ _).trans (csz.trans ck)
    have hC : (C ∩ R).ncard ≤ k - (Rim G U X).ncard := by
      change (C ∩ R).ncard ≤ k - S.ncard
      exact Nat.le_sub_of_add_le' (csz.trans ck)
    have p := innerCase emp sl hS _ cut hC
      x ⟨ax.1,(far x ax).resolve_right (fun s => nx (sc s))⟩ (fun a => nx a.1)
      y ⟨ay.1,(far y ay).resolve_right (fun s => ny (sc s))⟩ (fun a => ny a.1)
    exact p.weaken fun i ai => ⟨ru ai.1,fun a =>
      ai.2 (a.imp_right fun b => ⟨b,ai.1⟩)⟩
  obtain ⟨s,ss,ns⟩ := Set.not_subset.mp sc
  have nq : s ≠ q := fun eq => aq.2.2 (eq ▸ ss)
  by_cases xc : Disjoint X C
  · have cd : Disjoint X (insert q C) := disjoint_left.mpr fun i a b =>
      b.elim (fun e => aq.2.1.2 (e ▸ a)) (disjoint_left.mp xc a)
    have link : ∀ t ∈ K ∩ U, t ∉ C → Path G (U \ insert q C) s t := by
      intro t at' nt
      obtain ⟨i,ai⟩ := positiveCard.mp (show 0 < (G.neighborSet t \ {q}).ncard by
        have := twomore q aq.1 t (ok q K hK at'.1)
        omega)
      have b := two q aq t ⟨ok q K hK at'.1,at'.2⟩ ai
      exact (fromRim good mx sm cd ⟨ss,fun a => a.elim nq ns⟩
        ⟨low i b ai.2,b.1⟩).step (show G.Adj t i from ai.1).symm (keep t at' nt).1
    exact (link x ax nx).rev.join (link y ay ny)

  let W := (U \ insert q C) \ X
  have many : ∀ t ∈ K ∩ U, t ∉ C → (S ∩ comp G W t).ncard ≤ 1 → S \ C ⊆ comp G W t := by
    intro t at' nt le w aw
    by_contra nw
    let D := comp G W t
    have dt : t ∈ D := own (keep t at' nt)
    obtain ⟨j,aj,nj,dj⟩ := rm t at' D dt le
      (fun i ai ne e ix => along dt e ⟨low i ai ne,ix⟩)
    let F := insert q ((C \ X) ∪ (S ∩ D))
    have fc : Disjoint X F := by
      refine disjoint_left.mpr ?_
      rintro i ix (eq | c | d)
      · exact aq.2.1.2 (eq ▸ ix)
      · exact c.2 ix
      · exact d.1.2.1 ix
    have fl : F.ncard ≤ k+1 := by
      obtain ⟨b,bx,bc⟩ := Set.not_disjoint_iff.mp xc
      have lt := bigger (sdiff_subset : C \ X ⊆ C) bc (fun a => a.2 bx)
      have un := ncard_union_le (C \ X) (S ∩ D)
      have ins := ncard_insert_le q ((C \ X) ∪ (S ∩ D))
      change (S ∩ D).ncard ≤ 1 at le
      unfold F
      omega
    have wf : w ∉ F := by
      rintro (eq | c | d)
      · exact aq.2.2 (eq ▸ aw.1)
      · exact aw.2 c.1
      · exact nw d.2
    have jf : j ∉ F := by
      rintro (eq | c | d)
      · exact nj eq
      · exact (cu c.1).2 aj.1
      · exact aj.2.2 d.1
    have p := fromRim good mx fl fc ⟨aw.1,wf⟩ ⟨⟨ru aj.2,jf⟩,aj.1⟩
    apply nw
    apply follow (P := fun i => i ∈ D) p.rev dj
    intro i v ai av e di
    have vx : v ∉ X := fun a => ai.2 (Or.inr (Or.inr
      ⟨⟨ai.1,(inside di).2,v,a,e.symm⟩,di⟩))
    exact along di e ⟨⟨av.1,fun b => av.2 (b.elim Or.inl
      (fun c => Or.inr (Or.inl ⟨c,vx⟩)))⟩,vx⟩
  by_contra no
  have dis : Disjoint (comp G W x) (comp G W y) := disjoint_left.mpr
    (fun _ a b => no ((Path.join a (Path.rev b)).weaken sdiff_subset))
  have a := many x ax nx
  have b := many y ay ny
  have m : s ∈ S \ C := ⟨ss,ns⟩
  have sub : ∀ i, S ∩ comp G W i ⊆ S \ C :=
    fun _ _ d => ⟨d.1,fun c => (inside d.2).1.2 (Or.inr c)⟩
  rcases smallSide (S := S) (by omega) _ dis with l | l
  · have em : S ∩ comp G W y = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ h => disjoint_left.mp dis (a l (sub y h)) h.2)
    exact disjoint_left.mp dis (a l m) (b (by rw [em]; simp) m)
  · have em : S ∩ comp G W x = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ h => disjoint_left.mp dis h.2 (b l (sub x h)))
    exact disjoint_left.mp dis (a (by rw [em]; simp) m) (b l m)

private theorem chooseTriangle {L : Set V} {OK : V → Set V → Prop}
    (bip : ∀ i j, G.Adj i j → (i ∈ L ↔ j ∉ L))
    (enough : ∀ q ∈ L, 5 ≤ (G.neighborSet q).ncard)
    (twomore : ∀ q ∈ L, ∀ t, G.Adj q t →
      2 ≤ (G.neighborSet t \ {q}).ncard)
    (ok : ∀ q K, OK q K → K ⊆ G.neighborSet q)
    (pick : ∀ q ∈ L, OK q (G.neighborSet q))
    (exceptional : ∀ q ∈ L, ∀ b ∈ G.neighborSet q, ∀ S : Set V,
      S.ncard ≤ 2 → (∀ t ∈ G.neighborSet q, t ≠ b → G.neighborSet t \ {q} ⊆ S) →
      ∃ K, OK q K ∧ b ∉ K)
    (U : Set V) (k : ℕ) (bound : k ≤ 2) (has : (L ∩ U).Nonempty)
    (closed : ∀ t ∈ U, t ∉ L → G.neighborSet t ⊆ U)
    (lost : ∀ i ∈ U, (G.neighborSet i \ U).ncard + k ≤ 2) :
    ∃ q ∈ L ∩ U, ∃ K, OK q K ∧ Terminals G L U k q K := by
  obtain ⟨X,good,mx⟩ := maximize (P := Allowed G L U k) (by
    obtain ⟨q,lq,uq⟩ := has
    have emp : Rim G U ∅ = ∅ := by ext; simp [Rim,Touch]
    exact ⟨∅,empty_subset _,by simp [Coh],by rw [emp]; simp,
      q,lq,⟨uq,by simp⟩,by rw [emp]; simp⟩)
  let S := Rim G U X
  let R := Far G U X
  have size : S.ncard ≤ k+1 := good.2.2.1
  have ru : R ⊆ U := fun _ a => a.1.1
  have cover : ∀ i ∈ R, G.neighborSet i ∩ U ⊆ R ∪ S := by
    intro i ai j aj
    by_cases b : j ∈ S
    · exact Or.inr b
    exact Or.inl ⟨⟨aj.2,fun h => noTouch ai ⟨j,h,(show G.Adj i j from aj.1).symm⟩⟩,b⟩
  have two : ∀ q ∈ L ∩ R, ∀ t ∈ G.neighborSet q ∩ U,
      G.neighborSet t \ {q} ⊆ L ∩ U := by
    intro q aq t at' i ai
    have nt := (bip q t at'.1).mp aq.1
    exact ⟨(bip _ _ (show G.Adj t i from ai.1).symm).mpr nt,closed t at'.2 nt ai.1⟩
  have choiceData : ∃ q ∈ L ∩ R, ∃ K, OK q K ∧
      (X.Nonempty → S ⊆ U \ L → S.ncard ≤ k → Terminals G L R (k-S.ncard) q K) ∧
      (∀ t ∈ K ∩ U, Room G L U X q t) := by
    have room := roomFailure bip twomore bound good mx closed
    by_cases bad : ∃ q ∈ L ∩ R, ∃ t ∈ G.neighborSet q ∩ U, ¬ Room G L U X q t
    · obtain ⟨q,aq,t,at',bt⟩ := bad
      obtain ⟨ts,uniqueFar⟩ := room q aq t at' bt
      have noOther : ∀ i ∈ G.neighborSet q ∩ U, i ∉ S →
          G.neighborSet i \ {q} ⊆ S ∩ L := by
        intro i ai ns j aj
        have l := two q aq i ai aj
        have nr : j ∉ X := fun jx => ns ⟨ai.2,fun ix => noTouch aq.2
          ⟨i,ix,(show G.Adj q i from ai.1).symm⟩,j,jx,(show G.Adj i j from aj.1).symm⟩
        exact ⟨by
          by_contra a
          exact aj.2 (uniqueFar j ⟨l.1,⟨l.2,nr⟩,a⟩),l.1⟩
      have loss := lost q (ru aq.2)
      have ex : ∃ i ∈ G.neighborSet q ∩ U, i ∉ S := by
        by_contra! no
        have le := ncard_le_ncard (show G.neighborSet q ⊆ S ∪ (G.neighborSet q \ U) by
          intro i ai
          by_cases u : i ∈ U
          · exact Or.inl (no i ⟨ai,u⟩)
          · exact Or.inr ⟨ai,u⟩)
        have b := ncard_union_le S (G.neighborSet q \ U)
        have a := enough q aq.1
        omega
      obtain ⟨i,ai,ns⟩ := ex
      have lo := (twomore q aq.1 i ai.1).trans (ncard_le_ncard (noOther i ai ns))
      have nt := (bip q t at'.1).mp aq.1
      have ct := ncard_le_ncard (show insert t (S ∩ L) ⊆ S from insert_subset ts inter_subset_left)
      rw [ncard_insert_of_notMem (show t ∉ S ∩ L from fun a => nt a.2)] at ct
      have uniq : ∀ v ∈ G.neighborSet q, v ≠ t → v ∉ S := by
        intro v av vt vs
        have nv := (bip q v av).mp aq.1
        have le := ncard_le_ncard (show insert v (insert t (S ∩ L)) ⊆ S from
          insert_subset vs (insert_subset ts inter_subset_left))
        rw [ncard_insert_of_notMem (show v ∉ insert t (S ∩ L) from
          fun a => a.elim vt (fun b => nv b.2)),
          ncard_insert_of_notMem (show t ∉ S ∩ L from fun a => nt a.2)] at le
        omega
      have fu : G.neighborSet q ⊆ U := by
        intro v av
        by_contra nv
        have pos := positiveCard.mpr (show (G.neighborSet q \ U).Nonempty from ⟨v,av,nv⟩)
        omega
      obtain ⟨K,hK,out⟩ := exceptional q aq.1 t at'.1 (S ∩ L) (by omega)
        (fun v av vt => noOther v ⟨av,fu av⟩ (uniq v av vt))
      refine ⟨q,aq,K,hK,fun _ _ hs => False.elim (by omega),?_⟩
      intro v av
      have vt : v ≠ t := fun e => out (e ▸ av.1)
      by_contra n
      exact uniq v (ok q K hK av.1) vt (room q aq v ⟨ok q K hK av.1,av.2⟩ n).1
    push Not at bad
    by_cases recur : X.Nonempty ∧ S ⊆ U \ L ∧ S.ncard ≤ k
    · obtain ⟨⟨x,hx⟩,sl,sk⟩ := recur
      have cl : ∀ t ∈ R, t ∉ L → G.neighborSet t ⊆ R := by
        intro t at' nt i ai
        exact (cover t at' ⟨ai,closed t (ru at') nt ai⟩).resolve_right
          (fun a => (sl a).2 ((bip i t (show G.Adj t i from ai).symm).mpr nt))
      have ls : ∀ i ∈ R, (G.neighborSet i \ R).ncard + (k-S.ncard) ≤ 2 := by
        intro i ai
        have le := ncard_le_ncard (show G.neighborSet i \ R ⊆ (G.neighborSet i \ U) ∪ S by
          rintro j ⟨aj,nj⟩
          by_cases ju : j ∈ U
          · exact Or.inr ((cover i ai ⟨aj,ju⟩).resolve_left nj)
          · exact Or.inl ⟨aj,ju⟩)
        have b := ncard_union_le (G.neighborSet i \ U) S
        have l := lost i (ru ai)
        omega
      have lt : R.ncard < U.ncard := bigger ru (good.1 hx) (fun a => a.1.2 hx)
      obtain ⟨q,aq,K,hK,term⟩ := chooseTriangle bip enough twomore ok pick exceptional
        R (k-S.ncard) (by omega) good.2.2.2 cl ls
      exact ⟨q,aq,K,hK,fun _ _ _ => term,
        fun t a => bad q aq t ⟨ok q K hK a.1,a.2⟩⟩
    obtain ⟨q,aq⟩ := good.2.2.2
    exact ⟨q,aq,_,pick q aq.1,fun a b c => (recur ⟨a,b,c⟩).elim,bad q aq⟩
  obtain ⟨q,aq,K,hK,innerCase,rm⟩ := choiceData
  exact ⟨q,⟨aq.1,ru aq.2⟩,K,hK,
    proveTerminals bip twomore ok bound good mx closed aq hK innerCase rm⟩
termination_by U.ncard
decreasing_by exact lt


private def fan (J : SimpleGraph V) (H : Set V) (x : V) := J.neighborSet x ∩ H
private def pins (J : SimpleGraph V) (H Q : Set V) :=
  {t | t ∈ H ∧ Touch J Q t}
private def common (J : SimpleGraph V) (H Q : Set V) :=
  {t | t ∈ H ∧ ∀ x ∈ Q, J.Adj x t}

private structure Tri (J : SimpleGraph V) (H Q : Set V) : Prop where
  size : Q.ncard = 3
  low : ∀ x ∈ Q, x ∉ H
  clique : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → J.Adj x y
  isolated : ∀ x ∈ Q, ∀ y, J.Adj x y → y ∉ H → y ∈ Q
  five : ∀ x ∈ Q, (fan J H x).ncard = 5
  profile : ∃ d : ℕ, d ≤ 2 ∧ (pins J H Q).ncard = 5+d ∧
    (common J H Q).ncard = 5-2*d

private def cell (x : V) : Set V := {x}

omit [Finite V] in
private theorem injCell : Function.Injective (cell : V → Set V) := by
  intro i j e
  simpa [cell] using e

private def link (J : SimpleGraph V) (H : Set V) (Q T : Set V) :=
  Tri J H Q ∧ T ∈ cell '' pins J H Q

private def incidence (J : SimpleGraph V) (H : Set V) : SimpleGraph (Set V) where
  Adj Q T := link J H Q T ∨ link J H T Q
  symm := ⟨fun _ _ a => a.elim Or.inr Or.inl⟩
  loopless := ⟨by
    intro Q a
    have diag : link J H Q Q := a.elim id id
    obtain ⟨q,t,ht,e⟩ := diag
    exact q.low t (e ▸ (show t ∈ cell t from rfl)) ht.1⟩

variable {H Q T : Set V} {t : V}

omit [Finite V] in
private theorem notTri (a : t ∈ H) : ¬ Tri G H (cell t) :=
  fun h => h.low t rfl a

omit [Finite V] in
private theorem neighbors (q : Tri G H Q) :
    (incidence G H).neighborSet Q = cell '' pins G H Q := by
  ext Z
  constructor
  · rintro (a | ⟨_,i,hi,eq⟩)
    · exact a.2
    · exact (notTri hi.1 (eq.symm ▸ q)).elim
  · exact fun a => Or.inl ⟨q,a⟩

omit [Finite V] in
private theorem member (ht : t ∈ H) :
    Q ∈ (incidence G H).neighborSet (cell t) ↔ Tri G H Q ∧ Touch G Q t := by
  constructor
  · rintro (a | ⟨q,i,hi,e⟩)
    · exact (notTri ht a.1).elim
    · exact ⟨q,injCell e ▸ hi.2⟩
  · exact fun a => Or.inr ⟨a.1,t,⟨ht,a.2⟩,rfl⟩

omit [Finite V] in
private theorem same (q : Tri G H Q) (p : Tri G H T) (a : x ∈ Q) (b : x ∈ T) : Q = T := by
  have sub : ∀ A B, Tri G H A → Tri G H B → x ∈ A → x ∈ B → A ⊆ B := by
    intro A B h i u v j w
    by_cases e : x = j
    · exact e ▸ v
    · exact i.isolated x v j (h.clique x u j w e) (h.low j w)
  exact Subset.antisymm (sub Q T q p a b) (sub T Q p q b a)

private theorem commonPins (q : Tri G H Q) : common G H Q ⊆ pins G H Q := by
  obtain ⟨a,ha⟩ := positiveCard.mp (show 0 < Q.ncard by rw [q.size]; decide)
  exact fun _ h => ⟨h.1,a,ha,h.2 a ha⟩

private structure System (J : SimpleGraph V) (H : Set V) : Prop where
  cover : ∀ i, i ∉ H → ∃ Q, Tri J H Q ∧ i ∈ Q
  large : ∀ i ∈ H, 8 ≤ (J.neighborSet i).ncard
  stable : ∀ i ∈ H, ∀ j, J.Adj i j → j ∉ H
  pair : ∀ i j, J.Adj i j → ∃ w, J.Adj i w ∧ J.Adj j w ∧ w ∉ H

private theorem spread (sys : System G H) (q : Tri G H Q) (ht : t ∈ H)
    {S : Set (Set V)} (sm : S.ncard ≤ 2)
    (sub : (incidence G H).neighborSet (cell t) \ {Q} ⊆ S) :
    ∃ P R, P ∈ S ∧ R ∈ S ∧ P ≠ R ∧ Tri G H P ∧ Tri G H R ∧
      G.neighborSet t ⊆ Q ∪ P ∪ R := by
  let D := (incidence G H).neighborSet (cell t) \ {Q}
  have cover : ∀ A B, D ⊆ ({A,B} : Set (Set V)) → G.neighborSet t ⊆ Q ∪ A ∪ B := by
    intro A B inc i ai
    obtain ⟨P,p,ip⟩ := sys.cover i (sys.stable t ht i ai)
    by_cases e : P = Q
    · exact Or.inl (Or.inl (e ▸ ip))
    have link' := (member (G := G) (Q := P) ht).mpr
      ⟨p,i,ip,(show G.Adj t i from ai).symm⟩
    rcases inc ⟨link',e⟩ with eq | eq
    · exact Or.inl (Or.inr (eq ▸ ip))
    · change P = B at eq
      exact Or.inr (eq ▸ ip)
  have tri : ∀ A ∈ D, Tri G H A := fun _ a => ((member ht).mp a.1).1
  have lo := sys.large t ht
  have high : 1 < D.ncard := by
    by_contra! le
    have ex : ∃ A, Tri G H A ∧ D ⊆ ({A,A} : Set (Set V)) := by
      by_cases has : D.Nonempty
      · obtain ⟨A,a⟩ := has
        exact ⟨A,tri A a,fun _ b => Or.inl (few le b a)⟩
      · exact ⟨Q,q,fun i ai => (has ⟨i,ai⟩).elim⟩
    obtain ⟨A,hA,s⟩ := ex
    have l := ncard_le_ncard (cover A A s)
    rw [union_assoc,union_self] at l
    have u := ncard_union_le Q A
    rw [q.size,hA.size] at u
    omega
  obtain ⟨A,B,a,b,ne⟩ := (one_lt_ncard_iff (Set.toFinite D)).mp high
  refine ⟨A,B,sub a,sub b,ne,tri A a,tri B b,cover A B ?_⟩
  intro i ai
  by_contra no
  have l := ncard_le_ncard (show insert i ({A,B} : Set (Set V)) ⊆ S from
    insert_subset (sub ai) (insert_subset (sub a) (singleton_subset_iff.mpr (sub b))))
  rw [ncard_insert_of_notMem no,ncard_pair ne] at l
  omega

private theorem degreeBlocks (sys : System G H) (q : Tri G H Q) (ht : t ∈ H) :
    2 ≤ ((incidence G H).neighborSet (cell t) \ {Q}).ncard := by
  by_contra! l
  obtain ⟨P,R,p,r,ne,_⟩ := spread sys q ht (show ((incidence G H).neighborSet (cell t) \ {Q}).ncard ≤ 2 by omega) Subset.rfl
  exact ne (few (by omega) p r)


private def Usable (J : SimpleGraph V) (H Q : Set V) (K : Set (Set V)) :=
  ∃ Z ⊆ pins J H Q, K = cell '' Z ∧ (common J H Q ∩ Z).Nonempty ∧
    ∃ d : ℕ, (pins J H Q).ncard = 5+d ∧ 2*(d+1)+1 ≤ Z.ncard

private theorem ordinary (q : Tri G H Q) :
    Usable G H Q ((incidence G H).neighborSet Q) := by
  obtain ⟨d,dd,n,c⟩ := q.profile
  exact ⟨_,Subset.rfl,neighbors q,by
    rw [inter_eq_self_of_subset_left (commonPins q)]
    exact positiveCard.mp (by omega),d,n,by omega⟩

private theorem omitOne (sys : System G H) (q : Tri G H Q)
    {b : Set V} (ab : b ∈ (incidence G H).neighborSet Q)
    {S : Set (Set V)} (sm : S.ncard ≤ 2)
    (sub : ∀ t ∈ (incidence G H).neighborSet Q, t ≠ b →
      (incidence G H).neighborSet t \ {Q} ⊆ S) :
    ∃ K, Usable G H Q K ∧ b ∉ K := by
  rw [neighbors q] at ab sub
  obtain ⟨b,hb,rfl⟩ := ab
  let Z := pins G H Q \ {b}
  obtain ⟨d,dd,n,c⟩ := q.profile
  have z := ncard_le_ncard_sdiff_add_ncard (pins G H Q) {b}
  rw [ncard_singleton] at z
  change (pins G H Q).ncard ≤ Z.ncard + 1 at z
  have lt : d ≤ 1 := by
    by_contra! large
    have aux : ∀ t ∈ Z, ∀ P ∈ S, Tri G H P ∧ Touch G P t := by
      intro t ht P hp
      have s := sub (cell t) ⟨t,ht.1,rfl⟩ (fun e => ht.2 (injCell e))
      have sz := degreeBlocks sys q ht.1.1
      have inc : P ∈ (incidence G H).neighborSet (cell t) \ {Q} := by
        by_contra no
        have := bigger s hp no
        omega
      exact (member ht.1.1).mp inc.1
    obtain ⟨i,hi⟩ := positiveCard.mp (show 0 < Z.ncard by omega)
    obtain ⟨P,R,hp,hr,pr,p,r,_⟩ := spread sys q hi.1.1 sm
      (sub (cell i) ⟨i,hi.1,rfl⟩ (fun e => hi.2 (injCell e)))
    have pn := ncard_le_ncard (show Z ⊆ pins G H P from
      fun t ht => ⟨ht.1.1,(aux t ht P hp).2⟩)
    have cn : Z \ common G H Q ⊆ common G H P := by
      rintro t ⟨ht,nt⟩
      have all' : G.neighborSet t ⊆ Q ∪ P ∪ R := by
        intro j aj
        obtain ⟨A,a,ja⟩ := sys.cover j (sys.stable t ht.1.1 j aj)
        by_cases e : A = Q
        · exact Or.inl (Or.inl (e ▸ ja))
        have ha := sub (cell t) ⟨t,ht.1,rfl⟩ (fun e => ht.2 (injCell e))
          ⟨(member ht.1.1).mpr ⟨a,j,ja,(show G.Adj t j from aj).symm⟩,e⟩
        by_cases ap : A = P
        · exact Or.inl (Or.inr (ap ▸ ja))
        by_cases ar : A = R
        · exact Or.inr (ar ▸ ja)
        have le := ncard_le_ncard (show insert A ({P,R} : Set (Set V)) ⊆ S from
          insert_subset ha (insert_subset hp (singleton_subset_iff.mpr hr)))
        rw [ncard_insert_of_notMem (show A ∉ ({P,R} : Set (Set V)) from
          fun h => h.elim ap ar),ncard_pair pr] at le
        omega
      have miss : ∃ j ∈ Q, ¬ G.Adj j t := by
        by_contra! no
        exact nt ⟨ht.1.1,no⟩
      obtain ⟨j,aj,mj⟩ := miss
      refine ⟨ht.1.1,?_⟩
      intro u au
      by_contra mu
      have le := ncard_le_ncard (show G.neighborSet t ⊆ (Q \ {j}) ∪ (P \ {u}) ∪ R by
        intro v av
        have ev : G.Adj v t := (show G.Adj t v from av).symm
        exact (all' av).imp_left fun h => h.imp
          (fun a => ⟨a,fun e => mj ((show v = j from e) ▸ ev)⟩)
          (fun a => ⟨a,fun e => mu ((show v = u from e) ▸ ev)⟩))
      have a := bigger (sdiff_subset : Q \ {j} ⊆ Q) aj (fun h => h.2 rfl)
      have b' := bigger (sdiff_subset : P \ {u} ⊆ P) au (fun h => h.2 rfl)
      have l := ncard_union_le (Q \ {j}) (P \ {u})
      have l' := ncard_union_le ((Q \ {j}) ∪ (P \ {u})) R
      have g := sys.large t ht.1.1
      rw [q.size] at a
      rw [p.size] at b'
      rw [r.size] at l'
      omega
    obtain ⟨e,_,en,ec⟩ := p.profile
    have a := ncard_le_ncard cn
    have b' := ncard_le_ncard_sdiff_add_ncard Z (common G H Q)
    omega
  have a := ncard_le_ncard_sdiff_add_ncard (common G H Q) {b}
  rw [ncard_singleton] at a
  obtain ⟨t,ht⟩ := positiveCard.mp (show 0 < (common G H Q \ {b}).ncard by omega)
  refine ⟨cell '' Z,⟨Z,sdiff_subset,rfl,⟨t,ht.1,commonPins q ht.1,ht.2⟩,d,n,by omega⟩,?_⟩
  rintro ⟨j,hj,e⟩
  exact hj.2 (injCell e)

private theorem selectTri (sys : System G H) (existsQ : ∃ Q, Tri G H Q) :
    ∃ Q, Tri G H Q ∧ ∃ K, Usable G H Q K ∧
      Terminals (incidence G H) {P | Tri G H P} univ 2 Q K := by
  let L := {P | Tri G H P}
  have bip : ∀ i j, (incidence G H).Adj i j → (i ∈ L ↔ j ∉ L) := by
    rintro i j (⟨a,t,ht,rfl⟩ | ⟨a,t,ht,rfl⟩)
    · exact iff_of_true a (notTri (G := G) ht.1)
    · exact iff_of_false (notTri (G := G) ht.1) (not_not.mpr a)
  have many : ∀ Q ∈ L, 5 ≤ ((incidence G H).neighborSet Q).ncard := by
    intro Q q
    obtain ⟨d,_,n,_⟩ := Tri.profile q
    rw [neighbors q,ncard_image_of_injective _ injCell,n]
    omega
  have two : ∀ Q ∈ L, ∀ T, (incidence G H).Adj Q T →
      2 ≤ ((incidence G H).neighborSet T \ {Q}).ncard := by
    intro Q q T e
    have a : T ∈ (incidence G H).neighborSet Q := e
    rw [neighbors q] at a
    obtain ⟨i,hi,rfl⟩ := a
    exact degreeBlocks sys q hi.1
  obtain ⟨P,p⟩ := existsQ
  obtain ⟨Q,aq,K,u,f⟩ := chooseTriangle (OK := fun Q K => Tri G H Q ∧ Usable G H Q K)
    bip many two (by
      rintro Q K ⟨q,Z,s,rfl,_⟩
      rw [neighbors q]
      exact image_mono s)
    (fun _ q => ⟨q,ordinary q⟩) (by
      intro Q q b ab S sm sub
      obtain ⟨K,u,e⟩ := omitOne sys q ab sm sub
      exact ⟨K,⟨q,u⟩,e⟩)
    univ 2 le_rfl ⟨P,p,mem_univ _⟩ (by intro t _ _; exact subset_univ _)
    (by intro i _; simp)
  exact ⟨Q,aq.1,K,u.2,f⟩


private theorem liftPath (sys : System G H) (q : Tri G H Q) {Z : Set V}
    (zh : Z ⊆ H)
    (f : Terminals (incidence G H) {P | Tri G H P} univ 2 Q (cell '' Z))
    {D : Set V} (sm : D.ncard ≤ 2) (low : (D \ H).ncard ≤ 1)
    (ax : x ∈ Z) (nx : x ∉ D) (ay : y ∈ Z) (ny : y ∉ D) :
    Path G (Qᶜ \ D) x y := by
  let C := cell '' (D ∩ H)
  have sub : C ⊆ univ \ {P | Tri G H P} := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨mem_univ _,notTri hi.2⟩
  have size : C.ncard ≤ 2 := by
    unfold C
    rw [ncard_image_of_injective _ injCell]
    exact (ncard_le_ncard inter_subset_left).trans sm
  have keep : ∀ i ∈ H, cell i ∈ (univ \ insert Q C) → i ∈ Qᶜ \ D := by
    intro i hi a
    exact ⟨fun b => q.low i b hi,fun d => a.2 (Or.inr ⟨i,⟨d,hi⟩,rfl⟩)⟩
  have free : ∀ P, Tri G H P → P ∈ univ \ insert Q C → P \ D ⊆ Qᶜ \ D := by
    intro P p a j aj
    exact ⟨fun b => a.2 (Or.inl (same p q aj.1 b)),aj.2⟩
  have contact : ∀ P, Tri G H P → ∀ i, Touch G P i → ∃ j ∈ P \ D, G.Adj j i := by
    rintro P p i ⟨j,hj,e⟩
    by_cases dj : j ∈ D
    · obtain ⟨w,ej,ei,lw⟩ := sys.pair j i e
      have out : w ∉ D := fun dw => ej.ne (few low ⟨dj,p.low j hj⟩ ⟨dw,lw⟩)
      exact ⟨w,⟨p.isolated j hj w ej lw,out⟩,ei.symm⟩
    · exact ⟨j,⟨hj,dj⟩,e⟩
  have avoid : ∀ i ∉ D, cell i ∉ C := by
    rintro i d ⟨j,hj,e⟩
    exact d (injCell e ▸ hj.1)
  have path := f C sub size (cell x) ⟨⟨x,ax,rfl⟩,mem_univ _⟩ (avoid x nx)
    (cell y) ⟨⟨y,ay,rfl⟩,mem_univ _⟩ (avoid y ny)
  let R := fun A : Set V => ∀ i ∈ A \ D, Path G (Qᶜ \ D) x i
  have start : R (cell x) := by
    rintro i ⟨(eq : i = x),_⟩
    subst i
    exact .self (keep x (zh ax) path.left)
  have finish : R (cell y) := by
    apply follow (P := R) path start
    rintro P T a b (⟨p,i,hi,rfl⟩ | ⟨p,i,hi,rfl⟩) ih
    · obtain ⟨j,hj,e⟩ := contact P p i hi.2
      rintro u ⟨(eq : u = i),_⟩
      subst u
      exact (ih j hj).step e (keep i hi.1 b)
    · obtain ⟨j,hj,e⟩ := contact T p i hi.2
      have l := (ih i ⟨rfl,(keep i hi.1 a).2⟩).step e.symm (free T p b hj)
      intro u hu
      by_cases eq : j = u
      · exact eq ▸ l
      · exact l.step (p.clique j hj.1 u hu.1 eq) (free T p b hu)
  exact finish y ⟨rfl,ny⟩

private def Linked (J : SimpleGraph V) (A B : Set V) :=
  ∃ a ∈ A, ∃ b ∈ B, J.Adj a b

omit [Finite V] in
private theorem Linked.rev (a : Linked G U W) : Linked G W U := by
  obtain ⟨i,ai,j,aj,e⟩ := a
  exact ⟨j,aj,i,ai,e.symm⟩

omit [Finite V] in
private theorem assemble (q : Tri G H Q) {A B : Set V} {h : V}
    (ch : h ∈ common G H Q)
    (aa : A ⊆ Qᶜ \ {h}) (bb : B ⊆ Qᶜ \ {h}) (ab : Disjoint A B)
    (ca : Coh G A) (cb : Coh G B) (ta : Touch G A h) (tb : Touch G B h)
    (la : ∀ i ∈ Q, Touch G A i) (lb : ∀ i ∈ Q, Touch G B i)
    (l : ∃ b ∈ B, Touch G A b) : HasCompleteMinor G 6 := by
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := ncard_eq_three.mp q.size
  have qi : i ∈ Q := by rw [eq]; simp
  have qj : j ∈ Q := by rw [eq]; simp
  have qk : k ∈ Q := by rw [eq]; simp
  have nh : h ∉ Q := fun a => q.low h a ch.1
  have ih : i ≠ h := fun e => nh (e ▸ qi)
  have jh : j ≠ h := fun e => nh (e ▸ qj)
  have kh : k ≠ h := fun e => nh (e ▸ qk)
  have single : ∀ u : V, (G.induce ({u} : Set V)).Connected := by
    intro u
    refine asConnected ?_ ⟨u,rfl⟩
    intro x ax y ay
    have e : x = y := (show x = u from ax).trans (show y = u from ay).symm
    cases e
    exact .self ax
  have ac := asConnected ca (show A.Nonempty from ⟨ta.choose,ta.choose_spec.1⟩)
  have bc := asConnected cb (show B.Nonempty from ⟨tb.choose,tb.choose_spec.1⟩)
  have da : ∀ u ∈ Q, u ∉ A := fun _ a b => (aa b).1 a
  have db : ∀ u ∈ Q, u ∉ B := fun _ a b => (bb b).1 a
  have ha : h ∉ A := fun b => (aa b).2 rfl
  have hb : h ∉ B := fun b => (bb b).2 rfl
  have lab : Linked G A B := by
    obtain ⟨b,bB,a,aA,e⟩ := l
    exact ⟨a,aA,b,bB,e⟩
  have ss : ∀ a b, G.Adj a b → Linked G {a} {b} :=
    fun a b e => ⟨a,rfl,b,rfl,e⟩
  have sa : ∀ a, Touch G A a → Linked G A {a} := by
    rintro a ⟨t,u,e⟩
    exact ⟨t,u,a,rfl,e⟩
  have sb : ∀ a, Touch G B a → Linked G B {a} := by
    rintro a ⟨t,u,e⟩
    exact ⟨t,u,a,rfl,e⟩
  have eij := ss i j (q.clique i qi j qj ij)
  have eik := ss i k (q.clique i qi k qk ik)
  have ejk := ss j k (q.clique j qj k qk jk)
  have eih := ss i h (ch.2 i qi)
  have ejh := ss j h (ch.2 j qj)
  have ekh := ss k h (ch.2 k qk)
  have ai := sa i (la i qi)
  have aj := sa j (la j qj)
  have ak := sa k (la k qk)
  have ah := sa h ta
  have bi := sb i (lb i qi)
  have bj := sb j (lb j qj)
  have bk := sb k (lb k qk)
  have bh := sb h tb
  let F : Fin 6 → Set V := ![{i},{j},{k},{h},A,B]
  refine ⟨F,?_,?_,?_⟩
  · intro u
    fin_cases u
    · exact single i
    · exact single j
    · exact single k
    · exact single h
    · exact ac
    · exact bc
  · intro u v ne
    fin_cases u <;> fin_cases v
    · exact (ne rfl).elim
    · exact Set.disjoint_singleton.mpr ij
    · exact Set.disjoint_singleton.mpr ik
    · exact Set.disjoint_singleton.mpr ih
    · exact Set.disjoint_singleton_left.mpr (da i qi)
    · exact Set.disjoint_singleton_left.mpr (db i qi)
    · exact (Set.disjoint_singleton.mpr ij).symm
    · exact (ne rfl).elim
    · exact Set.disjoint_singleton.mpr jk
    · exact Set.disjoint_singleton.mpr jh
    · exact Set.disjoint_singleton_left.mpr (da j qj)
    · exact Set.disjoint_singleton_left.mpr (db j qj)
    · exact (Set.disjoint_singleton.mpr ik).symm
    · exact (Set.disjoint_singleton.mpr jk).symm
    · exact (ne rfl).elim
    · exact Set.disjoint_singleton.mpr kh
    · exact Set.disjoint_singleton_left.mpr (da k qk)
    · exact Set.disjoint_singleton_left.mpr (db k qk)
    · exact (Set.disjoint_singleton.mpr ih).symm
    · exact (Set.disjoint_singleton.mpr jh).symm
    · exact (Set.disjoint_singleton.mpr kh).symm
    · exact (ne rfl).elim
    · exact Set.disjoint_singleton_left.mpr ha
    · exact Set.disjoint_singleton_left.mpr hb
    · exact (Set.disjoint_singleton_left.mpr (da i qi)).symm
    · exact (Set.disjoint_singleton_left.mpr (da j qj)).symm
    · exact (Set.disjoint_singleton_left.mpr (da k qk)).symm
    · exact (Set.disjoint_singleton_left.mpr ha).symm
    · exact (ne rfl).elim
    · exact ab
    · exact (Set.disjoint_singleton_left.mpr (db i qi)).symm
    · exact (Set.disjoint_singleton_left.mpr (db j qj)).symm
    · exact (Set.disjoint_singleton_left.mpr (db k qk)).symm
    · exact (Set.disjoint_singleton_left.mpr hb).symm
    · exact (ab).symm
    · exact (ne rfl).elim
  · intro u v ne
    change Linked G (F u) (F v)
    fin_cases u <;> fin_cases v <;> simp [F]
    · exact (ne rfl).elim
    · exact eij
    · exact eik
    · exact eih
    · exact ai.rev
    · exact bi.rev
    · exact eij.rev
    · exact (ne rfl).elim
    · exact ejk
    · exact ejh
    · exact aj.rev
    · exact bj.rev
    · exact eik.rev
    · exact ejk.rev
    · exact (ne rfl).elim
    · exact ekh
    · exact ak.rev
    · exact bk.rev
    · exact eih.rev
    · exact ejh.rev
    · exact ekh.rev
    · exact (ne rfl).elim
    · exact ah.rev
    · exact bh.rev
    · exact ai
    · exact aj
    · exact ak
    · exact ah
    · exact (ne rfl).elim
    · exact lab
    · exact bi
    · exact bj
    · exact bk
    · exact bh
    · exact lab.rev
    · exact (ne rfl).elim

private theorem finish (sys : System G H) (ex : ∃ Q, Tri G H Q) :
    HasCompleteMinor G 6 := by
  obtain ⟨Q,q,K₀,⟨Z,zs,rfl,⟨h,ch,hz⟩,d,n,sz⟩,term⟩ := selectTri sys ex
  let K := Z \ {h}
  let U := Qᶜ \ {h}
  have zh : Z ⊆ H := fun _ a => (zs a).1
  have ks : K ⊆ U := fun _ a => ⟨fun b => q.low _ b (zh a.1),a.2⟩
  have hu : h ∉ U := fun a => a.2 rfl
  have size : 2*(d+1) ≤ K.ncard := by
    have l := ncard_le_ncard_sdiff_add_ncard Z {h}
    rw [ncard_singleton] at l
    unfold K
    omega
  have robust : ∀ v, ∀ x ∈ K, x ≠ v → ∀ y ∈ K, y ≠ v →
      Path G (U \ {v}) x y := by
    intro v x ax nx y ay ny
    have sm := ncard_insert_le h ({v} : Set V)
    rw [ncard_singleton] at sm
    have lo : ({h,v} \ H : Set V) ⊆ {v} := fun _ a =>
      a.1.resolve_left (fun e => a.2 (e.symm ▸ ch.1))
    have le := ncard_le_ncard lo
    rw [ncard_singleton] at le
    exact (liftPath sys q zh term (D := {h,v}) sm le ax.1
      (fun a => a.elim ax.2 nx) ay.1 (fun a => a.elim ay.2 ny)).weaken
        fun _ a => ⟨⟨a.1,fun e => a.2 (Or.inl e)⟩,fun e => a.2 (Or.inr e)⟩
  have root : ∀ v ∈ U, ∀ x ∈ K, x ≠ v → Path G (insert h U \ {v}) h x := by
    intro v av x ax nx
    have le := ncard_le_ncard (sdiff_subset : ({v} : Set V) \ H ⊆ {v})
    rw [ncard_singleton] at le
    apply (liftPath sys q zh term (D := {v}) (by simp) le hz (Ne.symm av.2) ax.1 nx).weaken
    intro i ai
    by_cases ih : i = h
    · exact ⟨Or.inl ih,ai.2⟩
    · exact ⟨Or.inr ⟨ai.1,ih⟩,ai.2⟩
  obtain ⟨A,B,aa,bb,ab,ca,cb,ta,tb,ma,mb,l⟩ :=
    splitSides hu ks (Nat.succ_pos d) size robust root
  have meet : ∀ W : Set V, d+1 ≤ (K ∩ W).ncard → ∀ i ∈ Q, Touch G W i := by
    intro W mw i ai
    by_contra no
    have sub : (K ∩ W) ∪ fan G H i ⊆ pins G H Q := by
      rintro t (a | a)
      · exact zs a.1.1
      · exact ⟨a.2,i,ai,a.1⟩
    have dis : Disjoint (K ∩ W) (fan G H i) := disjoint_left.mpr fun t a b =>
      no ⟨t,a.2,(show G.Adj i t from b.1).symm⟩
    have le := ncard_le_ncard sub
    rw [ncard_union_eq dis,q.five i ai,n] at le
    omega
  exact assemble q ch aa bb ab ca cb ta tb (meet A ma) (meet B mb) l

end TriangleMinor

open TriangleMinor

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1.H4 := by
  intro V _ _ J _ hmin hhigh hind hedge classify _
  classical
  let H := {i | 7 < J.degree i}
  have low : ∀ i, i ∉ H → J.degree i = 7 := by
    intro i hi
    change ¬ 7 < J.degree i at hi
    have := hmin i
    omega
  have degree : ∀ i, (J.neighborSet i).ncard = J.degree i := by
    intro i
    calc
      (J.neighborSet i).ncard = (↑(J.neighborFinset i) : Set V).ncard := by rw [J.coe_neighborFinset i]
      _ = (J.neighborFinset i).card := Set.ncard_coe_finset _
      _ = J.degree i := J.card_neighborFinset_eq_degree i
  have cover : ∀ i, i ∉ H → ∃ Q, Tri J H Q ∧ i ∈ Q := by
    intro i hi
    obtain ⟨a,b,c,ai,size,lows,clique,iso,d,dd,_,_,_,com,un⟩ := classify i (low i hi)
    let Q : Set V := ↑({a,b,c} : Finset V)
    have sz : Q.ncard = 3 := (Set.ncard_coe_finset ({a,b,c} : Finset V)).trans size
    have l : ∀ i ∈ Q, i ∉ H := fun j aj => Nat.not_lt.mpr (lows j aj).le
    have cl : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → J.Adj i j := clique
    have iso' : ∀ i ∈ Q, ∀ j, J.Adj i j → j ∉ H → j ∈ Q :=
      fun u au v e hv => iso u au v e (low v hv)
    refine ⟨Q,⟨sz,l,cl,iso',?_,d,dd,?_,?_⟩,ai⟩
    · intro j aj
      have eq : J.neighborSet j = (Q \ {j}) ∪ fan J H j := by
        ext v
        constructor
        · intro e
          by_cases vh : v ∈ H
          · exact Or.inr ⟨e,vh⟩
          · exact Or.inl ⟨iso' j aj v e vh,(show J.Adj j v from e).ne.symm⟩
        · exact fun h => h.elim (fun a => cl j aj v a.1 (Ne.symm a.2)) (fun a => a.1)
      have dis : Disjoint (Q \ {j}) (fan J H j) :=
        Set.disjoint_left.mpr fun _ a b => l _ a.1 b.2
      have s := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr aj)
      rw [Set.ncard_singleton,sz] at s
      have hn : (J.neighborSet j).ncard = (Q \ {j}).ncard + (fan J H j).ncard := by
        rw [eq, Set.ncard_union_eq dis]
      have hdeg : (J.neighborSet j).ncard = 7 := by
        rw [degree j, lows j aj]
      omega
    · rw [← un,← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [pins,Touch,Set.mem_ofPred_eq,Q,Finset.coe_insert,Finset.coe_singleton,
        Set.exists_mem_insert]
      simp [H,SimpleGraph.mem_neighborFinset]
      all_goals tauto
    · rw [← com,← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [common,Set.mem_ofPred_eq,Q,Finset.coe_insert,Finset.coe_singleton,
        Set.forall_mem_insert]
      simp [H,SimpleGraph.mem_neighborFinset]
      all_goals tauto
  have sys : System J H := by
    refine ⟨cover,?_,fun i hi j e => hind i j e hi,?_⟩
    · intro i hi
      rw [degree]
      exact hi
    · intro i j e
      obtain ⟨w,iw,jw,hw⟩ := hedge i j e
      exact ⟨w,iw,jw,Nat.not_lt.mpr hw.le⟩
  obtain ⟨h,hh⟩ := hhigh
  obtain ⟨i,ai⟩ := positiveCard.mp (show 0 < (J.neighborSet h).ncard by
    rw [degree]; omega)
  obtain ⟨Q,q,_⟩ := cover i (hind h i ai hh)
  exact finish sys ⟨Q,q⟩

