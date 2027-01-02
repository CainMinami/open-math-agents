import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1

/-!
Jackson's circumference bound at minimum semidegrees two and three.

Suffix indices count backwards from the terminal vertex.  The finite
arguments inspect only suffixes of maximum paths.  The ambient graph and
the part of a path preceding the suffix can be arbitrarily large.
-/

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
namespace JacksonSmall

variable {V : Type} {R : V → V → Prop} {d : ℕ}

/-- A simple path, listed in the direction of the arcs. -/
def Path (R : V → V → Prop) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain R

def MaxPath (R : V → V → Prop) (p : List V) : Prop :=
  Path R p ∧ ∀ q, Path R q → q.length ≤ p.length

/-- We only need the return-path condition on the predecessors
used to witness the indegree bound. -/
structure Bounds (R : V → V → Prop) (d : ℕ) : Prop where
  asym : ∀ {x y}, R x y → ¬ R y x
  out : ∀ (x : V) (s : List V), s.length < d → ∃ y, R x y ∧ y ∉ s
  inn : ∀ (x : V) (s : List V), s.length < d →
    ∃ y, R y x ∧ y ∉ s ∧ Relation.ReflTransGen R x y
  short : ∀ (x : V) (l : List V), (x :: l).Nodup →
    ((x :: l) ++ [x]).IsChain R → l.length + 1 ≤ 2 * d

theorem maximum [Fintype V] (R : V → V → Prop) : ∃ p, MaxPath R p := by
  classical
  let P := fun n => ∃ l, Path R l ∧ l.length = n
  obtain ⟨p, hp, he⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V))
    (show P 0 from ⟨[], ⟨by simp, by simp⟩, rfl⟩)
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [he]
  exact Nat.le_findGreatest hq.1.length_le_card ⟨q, hq, rfl⟩

theorem listCycle (G : Digraph V) (x : V) (l : List V) (h : (x :: l).Nodup)
    (e : ((x :: l) ++ [x]).IsChain G.Adj) :
    HasDirectedCycleOfLength G (l.length + 1) := by
  refine ⟨(x :: l).get, List.nodup_iff_injective_get.mp h, ?_⟩
  intro i
  obtain ⟨k, hk⟩ := i
  by_cases he : k < l.length
  · rw [finRotate_of_lt he]
    have a := (List.isChain_append.mp e).1.getElem k (by simp [he])
    exact a
  · have he' : k = l.length := by omega
    subst k
    change G.Adj _ ((x :: l).get (finRotate (l.length + 1) (Fin.last l.length)))
    rw [finRotate_last]
    have a := e.getElem l.length (by simp)
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)] at a
    simpa [List.get_eq_getElem] using a

theorem excluded (p : V → Prop) [Fintype V] [DecidablePred p] (s : List V)
    (hn : s.length < (Finset.univ.filter p).card) : ∃ y, p y ∧ y ∉ s := by
  classical
  by_contra! h
  have sub : Finset.univ.filter p ⊆ s.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (h x (Finset.mem_filter.mp hx).2)
  exact (Nat.not_le.mpr hn) ((Finset.card_le_card sub).trans (List.toFinset_card_le s))

/-- Ordered copies provide a suffix of a fixed size even when the
given graph is small. Every directed circuit lies in one copy. -/
def layers {m : ℕ} (R : V → V → Prop) (x y : Fin m × V) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ R x.2 y.2

theorem layer_mono {m : ℕ} {x y : Fin m × V}
    (h : layers R x y) : x.1.val ≤ y.1.val := by
  rcases h with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · rw [h]

theorem chainLocal {S : V → V → Prop} {l : List V} (h : l.IsChain R)
    (imp : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.IsChain S := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact imp _ (List.getElem_mem _) _ (List.getElem_mem _) (h.getElem i hi)

theorem layerBounds {m : ℕ} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hor : IsOriented G) (hs : IsStrong G)
    (deg : ∀ x, d ≤ indegree G x ∧ d ≤ outdegree G x)
    (no : ¬ ∃ k, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k) :
    Bounds (layers (m := m) G.Adj) d := by
  constructor
  · intro x y h k
    have eq := Fin.ext (Nat.le_antisymm (layer_mono h) (layer_mono k))
    exact hor _ _ (h.resolve_left (not_lt_of_ge eq.ge)).2
      (k.resolve_left (not_lt_of_ge eq.le)).2
  · intro x s h
    obtain ⟨y, a, b⟩ := excluded (G.Adj x.2) (s.map Prod.snd)
      (by rw [List.length_map]; exact lt_of_lt_of_le h (deg x.2).2)
    exact ⟨(x.1,y), Or.inr ⟨rfl, a⟩, fun hy => b (List.mem_map.mpr ⟨_, hy, rfl⟩)⟩
  · intro x s h
    obtain ⟨y, a, b⟩ := excluded (fun t => G.Adj t x.2) (s.map Prod.snd)
      (by rw [List.length_map]; exact lt_of_lt_of_le h (deg x.2).1)
    refine ⟨(x.1,y), Or.inr ⟨rfl, a⟩, fun hy => b (List.mem_map.mpr ⟨_, hy, rfl⟩), ?_⟩
    exact Relation.ReflTransGen.lift (r := G.Adj) (p := layers G.Adj)
      (fun z => (x.1,z)) (fun _ _ hx => Or.inr ⟨rfl, hx⟩) x.2 y (hs x.2 y)
  · intro x l hl he
    have pair : ((x :: l) ++ [x]).Pairwise (fun a b : Fin m × V => a.1.val ≤ b.1.val) := by
      have : Trans (fun a b : Fin m × V => a.1.val ≤ b.1.val)
          (fun a b : Fin m × V => a.1.val ≤ b.1.val) (fun a b : Fin m × V => a.1.val ≤ b.1.val) :=
        ⟨fun i j => Nat.le_trans i j⟩
      have he' : ((x :: l) ++ [x]).IsChain (fun a b => a.1.val ≤ b.1.val) :=
        he.imp (fun _ _ h => layer_mono h)
      exact he'.pairwise
    have hh : ∀ z ∈ (x :: l) ++ [x], z.1 = x.1 := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · have upper := (List.pairwise_append.mp pair).2.2 z hz x (by simp)
        rcases List.mem_cons.mp hz with rfl | hz
        · rfl
        · exact Fin.ext (Nat.le_antisymm upper
            ((List.pairwise_cons.mp (List.pairwise_append.mp pair).1).1 _ hz))
      · rw [List.mem_singleton.mp hz]
    have inj : ((x :: l).map Prod.snd).Nodup := by
      apply hl.map_on
      intro i hi j hj h
      exact Prod.ext ((hh i (List.mem_append_left _ hi)).trans
        (hh j (List.mem_append_left _ hj)).symm) h
    have proj : (((x :: l) ++ [x]).map Prod.snd).IsChain G.Adj := by
      rw [List.isChain_map]
      refine chainLocal he ?_
      intro a ha b hb h
      have eq := (hh a ha).trans (hh b hb).symm
      exact (h.resolve_left (not_lt_of_ge eq.ge)).2
    rw [List.map_append] at proj
    by_contra! h
    exact no ⟨(l.map Prod.snd).length + 1, by simpa using h, listCycle G x.2 (l.map Prod.snd) inj proj⟩

theorem large_path {m : ℕ} [Fintype V] (R : V → V → Prop) (v : V) :
    ∃ p, MaxPath (layers (m := m) R) p ∧ m ≤ p.length := by
  obtain ⟨p, h⟩ := maximum (layers (m := m) R)
  let f : Fin m → Fin m × V := fun i => (i,v)
  have good : Path (layers R) (List.ofFn f) := by
    refine ⟨List.nodup_ofFn.mpr (fun i j e => congrArg Prod.fst e), ?_⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact Or.inl (show i < i+1 from Nat.lt_succ_self i)
  exact ⟨p, h, by simpa using h.2 _ good⟩

/-! Simple paths and circuits. -/

variable {a b z : V} {l p q : List V}

theorem glue : (p ++ a :: q).IsChain R ↔
    (p ++ [a]).IsChain R ∧ (a :: q).IsChain R := by
  cases q with
  | nil => simp
  | cons b t => rw [List.isChain_append_cons_cons, List.isChain_cons_cons (a := a)]

theorem snoc : (p ++ [a,b]).IsChain R ↔ (p ++ [a]).IsChain R ∧ R a b := by
  rw [List.isChain_append_cons_cons]
  simp

theorem nd_join : (p ++ q).Nodup ↔ p.Nodup ∧ q.Nodup ∧ ∀ x ∈ p, x ∉ q := by
  rw [List.nodup_append]
  constructor
  · rintro ⟨h, k, e⟩
    exact ⟨h, k, fun x hx hy => e x hx x hy rfl⟩
  · rintro ⟨h, k, e⟩
    exact ⟨h, k, fun x hx y hy hxy => e x hx (hxy.symm ▸ hy)⟩

theorem step_bound (h : Bounds R d) (hp : Path R (p ++ [a])) (ha : R a b)
    (hb : b ∈ p) : ∃ i j, p = i ++ b :: j ∧ j.length + 2 ≤ 2 * d := by
  obtain ⟨i, j, rfl⟩ := List.append_of_mem hb
  refine ⟨i, j, rfl, ?_⟩
  rw [List.append_assoc] at hp
  have hn := (nd_join.mp hp.1).2.1
  have hc := (List.isChain_append.mp hp.2).2.1
  have e : ((b :: j ++ [a]) ++ [b]).IsChain R := by
    rw [List.append_assoc]
    exact snoc.mpr ⟨hc, ha⟩
  simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using
    h.short b (j ++ [a]) hn e

theorem toRefl (h : (a :: l ++ [b]).IsChain R) : Relation.ReflTransGen R a b := by
  induction l generalizing a with
  | nil => exact Relation.ReflTransGen.single h.rel
  | cons x xs ih =>
    exact (ih h.tail).head h.rel

theorem Path.left (h : Path R (p ++ q)) : Path R p :=
  ⟨(nd_join.mp h.1).1, (List.isChain_append.mp h.2).1⟩

theorem Path.right (h : Path R (p ++ q)) : Path R q :=
  ⟨(nd_join.mp h.1).2.1, (List.isChain_append.mp h.2).2.1⟩

theorem Path.snoc (h : Path R (p ++ [a])) (he : R a b) (hb : b ∉ p ++ [a]) :
    Path R ((p ++ [a]) ++ [b]) := by
  constructor
  · apply nd_join.mpr
    refine ⟨h.1, by simp, fun x hx e => ?_⟩
    exact hb ((List.mem_singleton.mp e) ▸ hx)
  · rw [List.append_assoc]
    exact JacksonSmall.snoc.mpr ⟨h.2, he⟩

theorem Path.to_mem (h : Path R (a :: p)) (hb : b ∈ p) :
    ∃ l, Path R ((a :: l) ++ [b]) ∧ ∀ z ∈ l, z ∈ p := by
  obtain ⟨i,j,rfl⟩ := List.append_of_mem hb
  refine ⟨i, ?_, fun _ hz => List.mem_append_left _ hz⟩
  have : Path R (((a :: i) ++ [b]) ++ j) := by simpa using h
  exact this.left

theorem simple (h : Relation.ReflTransGen R a b) (hne : a ≠ b) :
    ∃ l, Path R ((a :: l) ++ [b]) := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail x y hx hy ih =>
    by_cases e : a = x
    · subst x
      exact ⟨[], by simp [Path, hne, List.isChain_cons_cons, hy]⟩
    obtain ⟨l, hl⟩ := ih e
    by_cases h : y ∈ l ++ [x]
    · obtain ⟨p, hp, _⟩ := Path.to_mem (p := l ++ [x]) hl h
      exact ⟨p, hp⟩
    · exact ⟨l ++ [x], by
        have hy' : y ∉ (a :: l) ++ [x] := by
          rw [List.cons_append, List.mem_cons, not_or]
          exact ⟨hne.symm, h⟩
        have hs := hl.snoc hy hy'
        simpa using hs⟩

theorem lastSplit (S : V → Prop) (hl : ∃ z ∈ l, S z) :
    ∃ i k t, l = i ++ k :: t ∧ S k ∧ ∀ z ∈ t, ¬ S z := by
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    by_cases hi : ∃ y ∈ l, S y
    · obtain ⟨i,k,t,rfl,hk,ht⟩ := ih hi
      exact ⟨x::i,k,t,rfl,hk,ht⟩
    · have hx : S x := by simpa [hi] using hl
      exact ⟨[],x,l,rfl,hx,fun z hz h => hi ⟨z,hz,h⟩⟩

theorem circuit_bound (h : Bounds R d)
    (hp : Path R ((a :: p) ++ [b])) (hq : Path R ((b :: q) ++ [a]))
    (hd : ∀ z ∈ p, z ∉ q) : p.length + q.length + 2 ≤ 2 * d := by
  have hn : (a :: (p ++ b :: q)).Nodup := by
    have ep := nd_join.mp hp.1
    have eq := nd_join.mp hq.1
    refine nd_join.mpr ⟨ep.1,eq.1,?_⟩
    intro z hz he
    rcases List.mem_cons.mp hz with rfl | hz
    · exact eq.2.2 _ he (by simp)
    · rcases List.mem_cons.mp he with rfl | he
      · exact ep.2.2 _ (List.mem_cons_of_mem _ hz) (by simp)
      · exact hd z hz he
  have hc : ((a :: (p ++ b :: q)) ++ [a]).IsChain R := by
    have he : ((a :: p) ++ (b :: (q ++ [a]))).IsChain R := glue.mpr ⟨hp.2,hq.2⟩
    simpa using he
  have e := h.short a _ hn hc
  simp only [List.length_append, List.length_cons] at e
  omega

/-! Extension through vertices behind a single entrance. -/

theorem within_max [Fintype V] (D : V → Prop) (R : V → V → Prop)
    (hD : ∃ x, D x) :
    ∃ p, Path R p ∧ (∀ x ∈ p, D x) ∧ 0 < p.length ∧
      ∀ q, Path R q → (∀ x ∈ q, D x) → q.length ≤ p.length := by
  classical
  obtain ⟨x, hx⟩ := hD
  let P := fun n => ∃ l, Path R l ∧ (∀ x ∈ l, D x) ∧ l.length = n
  have card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have one : P 1 := ⟨[x], by simp [Path], by simpa, rfl⟩
  obtain ⟨p,hp,hd,he⟩ := Nat.findGreatest_spec (P := P) card one
  refine ⟨p,hp,hd,?_,fun q hq hDq => ?_⟩
  · rw [he]
    exact Nat.le_findGreatest card one
  · rw [he]
    exact Nat.le_findGreatest hq.1.length_le_card ⟨q,hq,hDq,rfl⟩

theorem internal_cycle [Fintype V] (h : Bounds R 3) (D : V → Prop) (a : V)
    (hD : ∃ x, D x)
    (cl : ∀ x, D x → ∀ y, R y x → Relation.ReflTransGen R x y → y ≠ a → D y) :
    ∃ x l, (x::l).Nodup ∧ ((x::l) ++ [x]).IsChain R ∧
      4 ≤ (x::l).length ∧ ∀ z ∈ x::l, D z := by
  obtain ⟨p,hp,hd,hl,hm⟩ := within_max D R hD
  match p with
  | [] => simp at hl
  | x :: t =>
    let s := t.drop 1 |>.take 1
    have sc : (a :: s).length < 3 := by simp [s]; omega
    obtain ⟨y, hy, hs, hr⟩ := h.inn x (a :: s) sc
    have dy := cl x (hd x (by simp)) y hy hr (fun e => hs (by simp [e]))
    have hx : y ≠ x := fun e => h.asym hy (e ▸ hy)
    have ht : y ∈ t := by
      by_contra e
      have g : Path R (y :: x :: t) :=
        ⟨List.nodup_cons.mpr ⟨by simp [hx,e],hp.1⟩,
         List.isChain_cons_cons.mpr ⟨hy,hp.2⟩⟩
      have le := hm _ g (by simpa [dy] using hd)
      simp at le
    obtain ⟨i,j,rfl⟩ := List.append_of_mem ht
    have hi : 2 ≤ i.length := by
      unfold s at hs
      match i with
      | [] => exact (h.asym hy hp.2.rel).elim
      | [_] => exact (hs (by simp)).elim
      | _ :: _ :: _ => simp
    have hp' : Path R (((x :: i) ++ [y]) ++ j) := by simpa using hp
    refine ⟨x, i ++ [y], hp'.left.1, ?_, by simp; omega, ?_⟩
    · change (((x :: i) ++ [y]) ++ [x]).IsChain R
      rw [List.append_assoc]
      exact snoc.mpr ⟨hp'.left.2,hy⟩
    · intro z hz
      have e : z ∈ ((x :: i) ++ [y]) ++ j := List.mem_append_left _ hz
      exact hd z (by simpa using e)

/-- Start reading a circuit at any of its vertices. -/
theorem start_at {x u : V} (hn : (x :: l).Nodup)
    (hc : ((x :: l) ++ [x]).IsChain R) (hu : u ∈ x :: l) :
    ∃ t, Path R (u::t) ∧ (u::t).length = (x::l).length ∧
      ∀ z, z ∈ u::t ↔ z ∈ x::l := by
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨_, ⟨hn, (List.isChain_append.mp hc).1⟩, rfl, fun _ => Iff.rfl⟩
  obtain ⟨i,j,rfl⟩ := List.append_of_mem hu
  change ((x :: i) ++ (u :: j)).Nodup at hn
  have h1 : ((x :: i) ++ ((u :: j) ++ [x])).IsChain R := by simpa using hc
  have h2 := (List.isChain_append.mp h1)
  refine ⟨j ++ (x :: i), ⟨List.nodup_append_comm.mp hn, ?_⟩, by simp; omega, ?_⟩
  · exact glue.mpr ⟨h2.2.1,h2.1⟩
  · intro z
    simp only [List.mem_cons, List.mem_append]
    tauto

/-- First visit to a selected set along a path. -/
theorem firstHit (S : V → Prop) (hb : S b) (h : Path R ((a :: l) ++ [b])) :
    ∃ u t, S u ∧ Path R ((a :: t) ++ [u]) ∧ (∀ z ∈ t, ¬ S z) ∧
      (∀ z ∈ t, z ∈ l) ∧ (u = b ∨ u ∈ l) := by
  induction l generalizing a with
  | nil => exact ⟨b,[],hb,h,by simp,by simp,Or.inl rfl⟩
  | cons x l ih =>
    by_cases hx : S x
    · have e : Path R ([a,x] ++ (l ++ [b])) := h
      exact ⟨x,[],hx,e.left,by simp,by simp,Or.inr (by simp)⟩
    obtain ⟨u,t,hs,hp,h1,h2,h3⟩ := ih (Path.right (p := [a]) h)
    refine ⟨u,x::t,hs,⟨?_,List.isChain_cons_cons.mpr ⟨h.2.rel,hp.2⟩⟩,
      ?_,?_,h3.imp_right (List.mem_cons_of_mem _)⟩
    · refine List.nodup_cons.mpr ⟨?_,hp.1⟩
      have ne := (List.nodup_cons.mp h.1).1
      intro hm
      apply ne
      change a ∈ x :: (l ++ [b])
      change a ∈ x :: (t ++ [u]) at hm
      simp at hm ⊢
      rcases hm with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (h2 _ e))
      · subst u
        tauto
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact h1 _ hz
    · intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right (h2 _))

theorem through_cycle {x a : V} (D : V → Prop) (ha : ¬ D a)
    (hd : ∀ y ∈ x :: l, D y) (hn : (x :: l).Nodup)
    (hc : ((x :: l) ++ [x]).IsChain R)
    (hp : Path R ((a :: p) ++ [x])) (hpd : ∀ y ∈ p, D y) :
    ∃ w, Path R (a::w) ∧ (x::l).length ≤ w.length ∧ ∀ y ∈ w, D y := by
  obtain ⟨u,t,hu,ht,h0,h1,_⟩ :=
    firstHit (fun y => y ∈ x::l) (by simp) hp
  obtain ⟨k,hk,hlen,hmem⟩ := start_at hn hc hu
  refine ⟨t ++ u :: k, ⟨?_,glue.mpr ⟨ht.2,hk.2⟩⟩,?_,?_⟩
  · refine nd_join.mpr ⟨ht.left.1,hk.1,?_⟩
    intro y hy h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ha (hd _ ((hmem _).mp h))
    · exact h0 _ hy ((hmem _).mp h)
  · rw [List.length_append, ← hlen]
    omega
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hpd _ (h1 _ hy)
    · exact hd _ ((hmem _).mp hy)

def Free (R : V → V → Prop) (u s z : V) : Prop :=
  Relation.ReflTransGen (fun i j => R i j ∧ j ≠ u) s z

def Behind (R : V → V → Prop) (s u z : V) : Prop :=
  z ≠ u ∧ Relation.ReflTransGen R s z ∧ ¬ Free R u s z

theorem Free.push {s u x y : V} (h : Free R u s x) (he : R x y) (hne : y ≠ u) :
    Free R u s y := Relation.ReflTransGen.tail h ⟨he,hne⟩

theorem Free.chain {s u x y : V} (h : Free R u s x)
    (he : ((x :: l) ++ [y]).IsChain R) (hn : u ∉ l ++ [y]) : Free R u s y := by
  induction l generalizing x with
  | nil => exact h.push he.rel (by simpa [ne_comm] using hn)
  | cons b t ih =>
    have hn' : u ∉ b :: (t ++ [y]) := hn
    rw [List.mem_cons, not_or] at hn'
    exact ih (h.push he.rel (Ne.symm hn'.1)) he.tail hn'.2

theorem Behind.connect {s u x : V} (h : Behind R s u x)
    (hs : Relation.ReflTransGen R s u) :
    ∃ t, Path R ((u::t) ++ [x]) ∧ ∀ z ∈ t, Behind R s u z := by
  have es : s ≠ x := by
    intro e
    subst x
    exact h.2.2 .refl
  obtain ⟨p,hp⟩ := simple h.2.1 es
  have hu : u ∈ s :: p := by
    by_contra ne
    have n : u ∉ p := fun e => ne (List.mem_cons_of_mem _ e)
    exact h.2.2 (Free.chain (s := s) (u := u) (x := s) .refl hp.2
      (by simp [n,h.1.symm]))
  obtain ⟨i,j,e⟩ := List.append_of_mem hu
  rw [e,List.append_assoc] at hp
  have hj := hp.right
  refine ⟨j,hj,?_⟩
  intro z hz
  obtain ⟨r,t,rfl⟩ := List.append_of_mem hz
  have hp' : Path R ((u::r) ++ ((z::t) ++ [x])) := by simpa using hj
  obtain ⟨hn1,hn2,hd⟩ := nd_join.mp hp'.1
  have nz := hd u (by simp)
  have eq : z ≠ u := by
    rintro rfl
    exact nz (by simp)
  have he' : ((u::r) ++ z :: (t ++ [x])).IsChain R := hp'.2
  refine ⟨eq,hs.trans (toRefl (glue.mp he').1),fun free => ?_⟩
  have hm : u ∉ t ++ [x] := fun e' => nz (List.mem_cons_of_mem _ e')
  exact h.2.2 (free.chain hp'.right.2 hm)

theorem escape [Fintype V] (h : Bounds R 3) {s u : V}
    (hs : Relation.ReflTransGen R s u)
    (hD : ∃ z, Behind R s u z) :
    ∃ w, Path R (u :: w) ∧ 4 ≤ w.length ∧ ∀ y ∈ w, Behind R s u y := by
  have cl : ∀ x, Behind R s u x → ∀ y, R y x →
      Relation.ReflTransGen R x y → y ≠ u → Behind R s u y := by
    intro x hx y he hy hn
    exact ⟨hn,hx.2.1.trans hy,fun e => hx.2.2 (e.push he hx.1)⟩
  obtain ⟨x,l,hn,hc,hl,hd⟩ := internal_cycle h _ u hD cl
  obtain ⟨p,hp,hpd⟩ := Behind.connect (hd x (by simp)) hs
  obtain ⟨w,hw,len,hdw⟩ := through_cycle _ (fun e => e.1 rfl) hd hn hc hp hpd
  exact ⟨w,hw,hl.trans len,hdw⟩

/-! Two independent entries into a terminal triangle. -/

variable {s x u v : V} {T : V → Prop}

def Closed (R : V → V → Prop) (T : V → Prop) (s x : V) : Prop :=
  ∀ a b, T a → R a b → T b ∨ b = s ∨ b = x

theorem avoid_tri (cl : Closed R T s x) (hu : ¬ T u) (us : u ≠ s) (ux : u ≠ x)
    (hc : (p ++ [u]).IsChain R)
    (hp : ∀ z ∈ p, z ≠ s ∧ z ≠ x) : ∀ z ∈ p, ¬ T z := by
  induction p with
  | nil => simp
  | cons y p ih =>
    have hi := ih hc.tail (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · intro e
      match p with
      | [] => exact (cl z u e hc.rel).elim hu (fun he => he.elim us ux)
      | t :: l =>
        have nk := hp t (by simp)
        exact (cl z t e hc.rel).elim (hi t (by simp)) (fun he => he.elim nk.1 nk.2)
    · exact hi z hz

theorem closed_reach (cl : Closed R T s x) (sx : R s x) (ha : T a)
    (r : Relation.ReflTransGen R a u) (hu : ¬ T u) : Relation.ReflTransGen R s u := by
  have go : T u ∨ Relation.ReflTransGen R s u := by
    clear hu
    induction r with
    | refl => exact Or.inl ha
    | tail e f ih =>
      rcases ih with hi | hi
      · rcases cl _ _ hi f with he | rfl | rfl
        · exact Or.inl he
        · exact Or.inr .refl
        · exact Or.inr (.single sx)
      · exact Or.inr (hi.tail f)
  exact go.resolve_left hu

def Gate (R : V → V → Prop) (s x u : V) : Prop :=
  ∀ t, Path R ((s :: t) ++ [u]) → ∃ i, s :: t = i ++ [x]

theorem gate_of_detour (h : Bounds R 3) (cl : Closed R T s x)
    (sx : R s x) (xv : R x v) (hu : ¬ T u)
    (us : u ≠ s) (ux : u ≠ x) (vs : v ≠ s) (vx : v ≠ x)
    {r w : List V} (rpath : Path R ((u :: r) ++ [s]))
    (rlen : r.length = 3) (rmem : ∀ z ∈ r, T z)
    (wpath : Path R ((u :: w) ++ [s])) (wlen : w.length = 5)
    (wmem : ∀ z ∈ w, T z ∨ z = x ∨ z = v)
    (nx : ¬ T x) (nv : ¬ T v) :
    Gate R s x u := by
  intro p hp
  obtain ⟨i,k,t,e,hk,ht⟩ := lastSplit (l := s::p)
    (fun z => z = s ∨ z = x ∨ z = v) ⟨s,by simp,Or.inl rfl⟩
  rw [e,List.append_assoc] at hp
  have kpath := hp.right
  have nt : ∀ z ∈ t, z ≠ s ∧ z ≠ x :=
    fun z hz => ⟨fun h => ht z hz (.inl h),fun h => ht z hz (.inr (.inl h))⟩
  have noT := avoid_tri cl hu us ux (p := t) kpath.2.tail nt
  have nr : ∀ z ∈ t, z ∉ r := fun z hz m => noT z hz (rmem z m)
  have sl : s ≠ x := by rintro rfl; exact h.asym sx sx
  have sn : s ∉ t ++ [u] := by
    intro m
    rcases List.mem_append.mp m with m | m
    · exact (nt _ m).1 rfl
    · exact us (List.mem_singleton.mp m).symm
  have xn : x ∉ t ++ [u] := by
    intro m
    rcases List.mem_append.mp m with m | m
    · exact (nt _ m).2 rfl
    · exact ux (List.mem_singleton.mp m).symm
  rcases hk with rfl | rfl | rfl
  · have bound := circuit_bound h kpath wpath (by
      intro z hz m
      exact (wmem z m).elim (noT z hz) (fun eq => ht _ hz (Or.inr eq)))
    omega
  · have pt : Path R ((s :: k :: t) ++ [u]) := by
      have ns : s ∉ k :: (t ++ [u]) := fun e =>
        (List.mem_cons.mp e).elim sl sn
      exact ⟨List.nodup_cons.mpr ⟨ns,kpath.1⟩,List.isChain_cons_cons.mpr ⟨sx,kpath.2⟩⟩
    have bound := circuit_bound h pt rpath (by
      intro z hz m
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nx (rmem _ m)
      · exact nr _ hz m)
    rw [List.length_cons] at bound
    have nil : t = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨i,by simpa [nil] using e⟩
  · have pt : Path R ((s :: x :: k :: t) ++ [u]) := by
      constructor
      · change (s :: x :: k :: (t ++ [u])).Nodup
        rw [List.nodup_cons,List.nodup_cons]
        exact ⟨by simp only [List.mem_cons,not_or]; exact ⟨sl,vs.symm,sn⟩,
          by rw [List.mem_cons,not_or]; exact ⟨vx.symm,xn⟩,kpath.1⟩
      · exact List.isChain_cons_cons.mpr ⟨sx,List.isChain_cons_cons.mpr ⟨xv,kpath.2⟩⟩
    have bound := circuit_bound h pt rpath (by
      intro z hz m
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nx (rmem _ m)
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nv (rmem _ m)
      · exact nr _ hz m)
    simp only [List.length_cons] at bound
    omega

theorem Gate.arc (g : Gate R s x u) (r : Relation.ReflTransGen R s u)
    (su : s ≠ u) : R x u := by
  obtain ⟨t,ht⟩ := simple r su
  obtain ⟨i,e⟩ := g _ ht
  have hc := ht.2
  rw [e,List.append_assoc] at hc
  exact (snoc.mp hc).2

theorem free_nodes (h : (a :: l).IsChain (fun i j => R i j ∧ j ≠ u)) :
    u ∉ l := by
  induction l generalizing a with
  | nil => simp
  | cons b p ih =>
    rw [List.mem_cons, not_or]
    exact ⟨Ne.symm h.rel.2,ih h.tail⟩

theorem Gate.prev (g : Gate R s x u) (su : s ≠ u) {z : V}
    (hz : R z u) (free : Free R u s z) : z = x := by
  by_cases zs : s = z
  · subst z
    have hp : Path R ((s :: []) ++ [u]) := by simp [Path,su,hz,List.isChain_cons_cons]
    obtain ⟨i,e⟩ := g [] hp
    exact (List.append_singleton_inj.mp (show [] ++ [s] = i ++ [x] from e)).2
  obtain ⟨p,hp⟩ := simple free zs
  have ep : Path R ((s::p) ++ [z]) := ⟨hp.1,hp.2.imp (fun _ _ e => e.1)⟩
  have ne : u ∉ s :: (p ++ [z]) := by
    rw [List.mem_cons, not_or]
    exact ⟨su.symm,free_nodes (a := s) (l := p ++ [z]) hp.2⟩
  obtain ⟨i,e⟩ := g (p ++ [z]) (ep.snoc hz ne)
  exact (List.append_singleton_inj.mp (show (s::p) ++ [z] = i ++ [x] from e)).2

theorem Gate.behind (g : Gate R s x u) (h : Bounds R 3) (r : Relation.ReflTransGen R s u)
    (su : s ≠ u) : ∃ y, Behind R s u y := by
  obtain ⟨z,hz,hne,rz⟩ := h.inn u [x,s] (by simp)
  have nz : z ≠ u := by rintro rfl; exact h.asym hz hz
  refine ⟨z,nz,r.trans rz,?_⟩
  intro free
  exact hne (by simp [g.prev su hz free])

theorem reach_two {y : V} (sx : R s x) (xu : R x u) (xv : R x v)
    (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x)
    (hy : Relation.ReflTransGen R s y) : Free R u s y ∨ Free R v s y := by
  induction hy with
  | refl => exact Or.inl .refl
  | @tail a b _ e ih =>
    by_cases bu : b = u
    · subst b
      exact Or.inr ((Free.push .refl sx vx.symm).push xu uv)
    by_cases bv : b = v
    · subst b
      exact Or.inl ((Free.push .refl sx ux.symm).push xv uv.symm)
    exact ih.imp (fun t => t.push e bu) (fun t => t.push e bv)

theorem free_follow {y : V} (hc : (y :: p).IsChain R) (ne : u ∉ p)
    (hy : Free R u s y) : ∀ z ∈ p, Free R u s z := by
  induction p generalizing y with
  | nil => simp
  | cons a p ih =>
    rw [List.mem_cons, not_or] at ne
    have ha := hy.push hc.rel (Ne.symm ne.1)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · exact ih hc.tail ne.2 ha _ hz

theorem clean_side (hc : p.IsChain R) (nu : u ∉ p) (nv : v ∉ p)
    (h : ∀ z, Relation.ReflTransGen R s z → Free R u s z ∨ Free R v s z) :
    (∀ z ∈ p, ¬ Behind R s u z) ∨ (∀ z ∈ p, ¬ Behind R s v z) := by
  induction p with
  | nil => simp
  | cons y p ih =>
    rw [List.mem_cons,not_or] at nu nv
    by_cases e : Relation.ReflTransGen R s y
    · rcases h _ e with hu | hv
      · left
        intro z hz hb
        exact hb.2.2 ((List.mem_cons.mp hz).elim
          (fun he => he.symm ▸ hu) (free_follow hc nu.2 hu z))
      · right
        intro z hz hb
        exact hb.2.2 ((List.mem_cons.mp hz).elim
          (fun he => he.symm ▸ hv) (free_follow hc nv.2 hv z))
    · rcases ih hc.tail nu.2 nv.2 with hu | hv
      · left
        intro z hz hb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact e hb.2.1
        · exact hu z hz hb
      · right
        intro z hz hb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact e hb.2.1
        · exact hv z hz hb

theorem no_earlier (g : Gate R s x u) (su : s ≠ u)
    (hp : Path R (p ++ [u])) (nx : x ∉ p) : ∀ y ∈ p, ¬ Free R u s y := by
  induction p with
  | nil => simp
  | cons z p ih =>
    rw [List.mem_cons,not_or] at nx
    have ht := ih (Path.right (p := [z]) hp) nx.2
    intro y hy free
    rcases List.mem_cons.mp hy with rfl | hy
    · cases p with
      | nil => exact nx.1 (g.prev su hp.2.rel free).symm
      | cons t p =>
        have hne : t ≠ u := by
          intro e
          have n := (nd_join.mp hp.1).2.2 t (by simp)
          exact n (by simp [e])
        exact ht t (by simp) (free.push hp.2.rel hne)
    · exact ht y hy free

theorem clean_alt (g : Gate R s x u) (su : s ≠ u) (sx : R s x)
    (xu : R x u) (xv : R x v) (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x)
    (hp : Path R p) (nx : x ∉ p) (nv : v ∉ p) :
    (u ∉ p ∧ ∀ z ∈ p, ¬ Behind R s u z) ∨ (∀ z ∈ p, ¬ Behind R s v z) := by
  have split := fun z => reach_two (y := z) sx xu xv uv ux vx
  by_cases hu : u ∈ p
  · right
    obtain ⟨i,j,rfl⟩ := List.append_of_mem hu
    have hp' : Path R ((i ++ [u]) ++ j) := by simpa using hp
    have bad := no_earlier g su hp'.left (fun hz => nx (List.mem_append_left _ hz))
    have fv : Free R v s u := (Free.push .refl sx vx.symm).push xu uv
    have hh := free_follow hp.right.2
      (show v ∉ j from fun h => nv (List.mem_append_right _ (List.mem_cons_of_mem _ h))) fv
    intro z hz hd
    apply hd.2.2
    rcases List.mem_append.mp hz with hz | hz
    · exact (split z hd.2.1).resolve_left (bad z hz)
    · exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ fv) (hh z)
  exact (clean_side hp.2 hu nv split).imp_left (And.intro hu)

theorem too_long [Fintype V] (h : Bounds R 3) (g : Gate R s x u)
    (su : s ≠ u) (ux : u ≠ x) (xu : R x u)
    (hp : Path R (p ++ [s,x])) (nu : u ∉ p)
    (clean : ∀ z ∈ p, ¬ Behind R s u z) :
    ∃ q, Path R q ∧ p.length + 7 ≤ q.length := by
  have sx := (snoc.mp hp.2).2
  have r : Relation.ReflTransGen R s u := (.tail (.single sx) xu)
  obtain ⟨w,hw,hl,hd⟩ := escape h r (g.behind h r su)
  have ei : ((p ++ [s,x]) ++ [u]).IsChain R := by
    have e := (snoc (p := p ++ [s]) (a := x) (b := u)
      (R := R)).mpr ⟨by simpa using hp.2,xu⟩
    simpa using e
  refine ⟨(p ++ [s,x]) ++ (u :: w), ⟨?_,glue.mpr ⟨ei,hw.2⟩⟩,?_⟩
  · refine nd_join.mpr ⟨hp.1,hw.1,?_⟩
    intro y hy m
    rcases List.mem_cons.mp m with rfl | m
    · simp [nu,su.symm,ux] at hy
    have e := hd y m
    rcases List.mem_append.mp hy with hy | hy
    · exact clean y hy e
    · simp at hy
      rcases hy with rfl | rfl
      · exact e.2.2 .refl
      · exact e.2.2 (Free.push .refl sx ux.symm)
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega

/-- The two vertices immediately before the triangle are common out-neighbors.
Using two distinct entrances gives two possible lengthening arguments. -/
theorem triangle [Fintype V] (h : Bounds R 3) {c : V}
    (hp : MaxPath R (p ++ [s,x,v,c,b,a]))
    (ac : R a c) (ax : R a x) (as' : R a s) (bx : R b x) (bs : R b s)
    (cx : R c x) (cs : R c s)
    (cl : Closed R (fun y => y = a ∨ y = b ∨ y = c) s x) : False := by
  have ht := hp.1.right
  have nn := ht.1
  have hh := ht.2
  simp [List.isChain_cons_cons] at hh
  simp at nn
  obtain ⟨sx,xv,vc,cb,ba⟩ := hh
  obtain ⟨u,ua,une,ar⟩ := h.inn a [b,v] (by simp)
  simp at une
  have us : u ≠ s := by rintro rfl; exact h.asym ua as'
  have ux : u ≠ x := by rintro rfl; exact h.asym ua ax
  have uc : u ≠ c := by rintro rfl; exact h.asym ua ac
  have au : u ≠ a := by rintro rfl; exact h.asym ua ua
  have nv : ¬ (v = a ∨ v = b ∨ v = c) := by grind
  have nx : ¬ (x = a ∨ x = b ∨ x = c) := by grind
  have nu : ¬ (u = a ∨ u = b ∨ u = c) := by grind
  have vs : v ≠ s := by grind
  have vx : v ≠ x := by grind
  have gu : Gate R s x u := by
    apply gate_of_detour h cl sx xv nu us ux vs vx
      (r := [a,c,b]) (w := [a,x,v,c,b]) _ rfl _ _ rfl _ nx nv
    all_goals simp [Path,List.isChain_cons_cons] <;> grind
  have ru := closed_reach cl sx (a := a) (by simp) ar nu
  have xu := gu.arc ru us.symm
  have gv : Gate R s x v := by
    apply gate_of_detour h cl sx xu nv vs vx us ux
      (r := [c,b,a]) (w := [c,b,x,u,a]) _ rfl _ _ rfl _ nx nu
    all_goals simp [Path,List.isChain_cons_cons] <;> grind
  have hpp : Path R ((p ++ [s,x]) ++ [v,c,b,a]) := by simpa using hp.1
  have fresh : ∀ z ∈ [s,x,v,c,b,a], z ∉ p :=
    fun z hz m => (nd_join.mp hp.1.1).2.2 z m hz
  obtain ⟨q,hq,hl⟩ : ∃ q, Path R q ∧ p.length + 7 ≤ q.length := by
    rcases clean_alt gu us.symm sx xu xv une.2 ux vx hp.1.left
      (fresh x (by simp)) (fresh v (by simp)) with h1 | h2
    · exact too_long h gu us.symm ux xu hpp.left h1.1 h1.2
    · exact too_long h gv vs.symm vx xv hpp.left (fresh v (by simp)) h2
  have le := hp.2 q hq
  simp only [List.length_append,List.length_cons,List.length_nil] at le
  omega

/-! Finite certificates for suffixes of maximum paths.

We name sixteen vertices at the end of a path. Further names are
introduced only when a new vertex is outside the preceding stem. The
ambient graph is never subjected to a bound on the number of vertices.
-/

structure Frame (R : V → V → Prop) (d : ℕ) where
  stem : List V
  root : V
  bounds : Bounds R d
  start : Path R (stem ++ [root])
  limit : ∀ p, Path R p → p.length ≤ stem.length + 16

def flag (i : ℕ) : ℕ := 1 <<< i
def bit (a i : ℕ) : Bool := a.testBit i
def arc (g i j : ℕ) : Bool := bit g (32 * i + j)
def insertArc (g i j : ℕ) : ℕ := g ||| flag (32 * i + j)

theorem bit_add {g i j : ℕ} : bit (g ||| flag i) j = true ↔ bit g j = true ∨ j = i := by
  unfold flag bit
  rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,eq_comm (a := i)]

theorem arc_add {g i j k t : ℕ} (hj : j < 32) (ht : t < 32) :
    arc (insertArc g i j) k t = true ↔ arc g k t = true ∨ k = i ∧ t = j := by
  unfold arc insertArc
  rw [bit_add]
  apply or_congr_right
  omega

structure Layout (F : Frame R d) (n : ℕ) (f : ℕ → V) : Prop where
  low : 16 ≤ n
  high : n ≤ 32
  key : f 15 = F.root
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  off : ∀ i, i < n → f i ∉ F.stem

structure Draw (F : Frame R d) (n g : ℕ) (f : ℕ → V) : Prop extends Layout F n f where
  adj : ∀ i j, j < 32 → arc g i j = true → i < n ∧ j < n ∧ R (f i) (f j)

variable {F : Frame R d} {n g i j k : ℕ} {f : ℕ → V}

theorem Draw.edge (t : Draw F n g f) (hj : j < n) (h : arc g i j = true) :
    R (f i) (f j) := (t.adj _ _ (hj.trans_le t.high) h).2.2

theorem Draw.add (t : Draw F n g f) (hi : i < n) (hj : j < n) (he : R (f i) (f j)) :
    Draw F n (insertArc g i j) f := by
  refine ⟨t.toLayout,?_⟩
  intro k l hl e
  rcases (arc_add (hj.trans_le t.high) hl).mp e with ha | ⟨rfl,rfl⟩
  · exact t.adj _ _ hl ha
  · exact ⟨hi,hj,he⟩

theorem Draw.grow (t : Draw F n g f) (hn : n < 32) (hz : z ∉ F.stem)
    (fresh : ∀ i, i < n → z ≠ f i) :
    ∃ f', Draw F (n+1) g f' ∧ (∀ i, i < n → f' i = f i) ∧ f' n = z := by
  let f' := fun i => if i = n then z else f i
  have eq : ∀ i, i < n → f' i = f i := fun i hi => if_neg hi.ne
  have en : f' n = z := if_pos rfl
  have lo := t.low
  refine ⟨f',⟨⟨by omega,by omega,(eq _ (by omega)).trans t.key,?_,?_⟩,?_⟩,eq,en⟩
  · intro i j hi hj h
    by_cases a : i = n
    · subst i
      by_contra e
      have hj' : j < n := by omega
      rw [en,eq _ hj'] at h
      exact fresh _ hj' h
    by_cases b : j = n
    · subst j
      have hi' : i < n := by omega
      rw [en,eq _ hi'] at h
      exact (fresh _ hi' h.symm).elim
    rw [eq i (by omega),eq j (by omega)] at h
    exact t.inj i j (by omega) (by omega) h
  · intro i hi
    by_cases e : i = n
    · rwa [e,en]
    rw [eq i (by omega)]
    exact t.off _ (by omega)
  · intro i j hj h
    obtain ⟨ii,jj,e⟩ := t.adj _ _ hj h
    rw [eq _ ii,eq _ jj]
    exact ⟨by omega,by omega,e⟩

abbrev Arcs := List (ℕ × ℕ)

/-- A local obstruction consists of the fixed backbone and additional arcs.
The total number of names includes the backbone. -/
structure Pattern where
  count : ℕ
  extra : Arcs

def backbone : Arcs :=
  [(1,0),(2,1),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),
   (9,8),(10,9),(11,10),(12,11),(13,12),(14,13),(15,14)]

def pack : Arcs → ℕ
  | [] => 0
  | (i,j) :: t => insertArc (pack t) i j

def Pattern.data (p : Pattern) : ℕ := pack (p.extra ++ backbone)

def Blocked (F : Frame R d) (p : Pattern) : Prop :=
  ∀ f, Draw F p.count p.data f → False

def Rules (F : Frame R d) (rs : List Pattern) : Prop :=
  ∀ r ∈ rs, Blocked F r

theorem make_draw (hl : Layout F n f) (es : Arcs)
    (hp : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ R (f e.1) (f e.2)) :
    Draw F n (pack es) f := by
  induction es with
  | nil =>
    refine ⟨hl, fun i j _ hej => ?_⟩
    simp [arc,bit,pack] at hej
  | cons e t ih =>
    obtain ⟨i,j⟩ := e
    have h := hp _ (List.mem_cons_self ..)
    exact (ih (fun e he => hp _ (List.mem_cons_of_mem _ he))).add h.1 h.2.1 h.2.2

/-- Check a relabelling on the currently available names. -/
def checkNames (n : ℕ) (r : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, seen => decide (r k < n) && !bit seen (r k) &&
    checkNames n r k (seen ||| flag (r k))

theorem names_ok {r : ℕ → ℕ} {seen : ℕ} (e : checkNames n r k seen = true) :
    (∀ i, i < k → r i < n ∧ bit seen (r i) = false) ∧
    ∀ i j, i < k → j < k → r i = r j → i = j := by
  induction k generalizing seen with
  | zero => simp
  | succ k ih =>
    simp only [checkNames, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
    obtain ⟨⟨hb,hf⟩,he⟩ := e
    obtain ⟨h1,h2⟩ := ih he
    have diff : ∀ i, i < k → r i ≠ r k := by
      intro i hi h
      have h' := (h1 i hi).2
      have bad := bit_add (g := seen) (i := r k) (j := r i) |>.mpr (Or.inr h)
      simp [h'] at bad
    constructor
    · intro i hi
      by_cases h : i = k
      · subst i; exact ⟨hb,hf⟩
      obtain ⟨hl,hs⟩ := h1 i (by omega)
      refine ⟨hl,?_⟩
      by_contra! htrue
      have bad := (bit_add (g := seen) (i := r k) (j := r i)).mpr (Or.inl (Bool.eq_true_of_not_eq_false htrue))
      simp [hs] at bad
    · intro i j hi hj heq
      by_cases ei : i = k
      · subst i
        by_contra ne
        exact diff j (by omega) heq.symm
      by_cases ej : j = k
      · subst j
        exact (diff i (by omega) heq).elim
      exact h2 i j (by omega) (by omega) heq

def reuse (n g : ℕ) (r : ℕ → ℕ) (q : Pattern) : Bool :=
  decide (16 ≤ q.count) && decide (q.count ≤ 32) && (r 15 == 15) &&
  checkNames n r q.count 0 &&
  (q.extra ++ backbone).all (fun e =>
    decide (e.1 < q.count) && decide (e.2 < q.count) && arc g (r e.1) (r e.2))

theorem reuse_ok {r : ℕ → ℕ} {q : Pattern} (t : Draw F n g f)
    (hq : Blocked F q) (e : reuse n g r q = true) : False := by
  simp only [reuse, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,List.all_eq_true] at e
  obtain ⟨⟨⟨⟨hl,hh⟩,he⟩,hn⟩,he'⟩ := e
  obtain ⟨hb,hi⟩ := names_ok hn
  have ht : Layout F q.count (f ∘ r) := by
    refine ⟨hl,hh,by simp [he,t.key],?_,fun i h => t.off _ (hb _ h).1⟩
    intro u v hu hv h
    exact hi _ _ hu hv (t.inj _ _ (hb _ hu).1 (hb _ hv).1 h)
  apply hq (f ∘ r)
  apply make_draw ht
  intro a ha
  obtain ⟨⟨hx,hy⟩,harc⟩ := he' a ha
  exact ⟨hx,hy,t.edge (hb _ hy).1 harc⟩

/-- A trail is encoded backwards, least significant five bits first.
The test checks every name, arc, and freshness constraint. -/
def trailOK (n g : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | seen, x :: t =>
    decide (x < n) && !bit seen x &&
    (match t with | [] => true | y :: _ => arc g y x) &&
    trailOK n g (seen ||| flag x) t

theorem trailInfo {seen : ℕ} {l : List ℕ} (h : trailOK n g seen l = true) :
    l.Nodup ∧ (∀ i ∈ l, i < n ∧ bit seen i = false) ∧
    l.IsChain (fun i j => arc g j i = true) := by
  induction l generalizing seen with
  | nil => simp
  | cons x l ih =>
    simp only [trailOK, Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hx,hb⟩,he⟩,hr⟩ := h
    obtain ⟨hd,hf,hc⟩ := ih hr
    refine ⟨List.nodup_cons.mpr ⟨?_,hd⟩,?_,?_⟩
    · intro hm
      have eq := (hf _ hm).2
      have e := (bit_add (g := seen) (i := x) (j := x)).mpr (Or.inr rfl)
      simp [eq] at e
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨hx,hb⟩
      obtain ⟨hl,hz⟩ := hf i hi
      refine ⟨hl,?_⟩
      cases e : bit seen i with
      | false => rfl
      | true =>
        have ha := (bit_add (g := seen) (i := x) (j := i)).mpr (Or.inl e)
        simp [hz] at ha
    · cases l with
      | nil => simp
      | cons y ys => exact List.isChain_cons_cons.mpr ⟨he,hc⟩

theorem Draw.path {l : List ℕ} (t : Draw F n g f)
    (h : trailOK n g 0 l = true) : Path R (l.map f).reverse := by
  obtain ⟨hd,hb,hc⟩ := trailInfo h
  constructor
  · exact List.nodup_reverse.mpr (hd.map_on
      (fun i hi j hj => t.inj _ _ (hb i hi).1 (hb j hj).1))
  · rw [List.isChain_reverse,List.isChain_map]
    exact chainLocal hc (fun i hi j _ e => t.edge (hb i hi).1 e)

theorem Draw.fresh {l : List ℕ} (t : Draw F n g f)
    (h : trailOK n g 0 l = true) : ∀ z ∈ F.stem, z ∉ (l.map f).reverse := by
  intro z hz hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
  exact t.off i ((trailInfo h).2.1 i hi).1 hz

theorem Draw.fromRoot {l : List ℕ} (t : Draw F n g f)
    (h : trailOK n g 0 (l ++ [15]) = true) :
    Path R (F.stem ++ ((l ++ [15]).map f).reverse) := by
  constructor
  · exact nd_join.mpr ⟨F.start.left.1,(t.path h).1,t.fresh h⟩
  · have ht := (t.path h).2
    simp only [List.map_append,List.map_singleton,List.reverse_append,
      List.reverse_singleton,List.singleton_append,t.key] at ht ⊢
    exact glue.mpr ⟨F.start.2,ht⟩

theorem Draw.cycle {x y : ℕ} {l : List ℕ} (t : Draw F n g f)
    (h : trailOK n g 0 (x :: (l ++ [y])) = true) (he : arc g x y = true) :
    l.length + 2 ≤ 2 * d := by
  have hp := t.path h
  have hy := (trailInfo h).2.1 y (by simp)
  have e := t.edge hy.1 he
  simp only [List.map_cons,List.map_append,List.reverse_cons,List.reverse_append] at hp
  have hn : (f y :: (l.map f).reverse ++ [f x]).Nodup := hp.1
  have hh : ((f y :: (l.map f).reverse ++ [f x]) ++ [f y]).IsChain R := by
    rw [List.append_assoc]
    exact snoc.mpr ⟨hp.2,e⟩
  have hh' := F.bounds.short (f y) ((l.map f).reverse ++ [f x]) hn hh
  simp only [List.length_append,List.length_reverse,List.length_map,List.length_singleton] at hh'
  omega

theorem no_old (h : Bounds R d) (hp : Path R ((p ++ q) ++ [a]))
    (len : 2 * d ≤ q.length + 1) (e : R a b) : b ∉ p := by
  intro hm
  obtain ⟨i,j,rfl⟩ := List.append_of_mem hm
  have hw : Path R (i ++ ((b :: (j ++ q)) ++ [a])) := by simpa using hp
  have hc : (((b :: (j ++ q)) ++ [a]) ++ [b]).IsChain R := by
    rw [List.append_assoc]
    exact snoc.mpr ⟨hw.right.2,e⟩
  have hle := h.short b (j ++ q ++ [a]) hw.right.1 hc
  simp only [List.length_append,List.length_singleton] at hle
  omega

theorem Draw.candidates {u : List ℕ} {y : V} (t : Draw F n g f)
    (ok : trailOK n g 0 (i :: (u ++ [15])) = true)
    (len : 2 * d ≤ u.length + 2) (he : R (f i) y) :
    y ∉ F.stem ∧
    y ∉ ((u ++ [15]).drop (2 * d - 1)).map f ∧
    (u.length + 2 = 16 → y ∈ ((u ++ [15]).map f)) := by
  let r := u ++ [15]
  let cut := 2 * d - 1
  have hp : Path R ((F.stem ++ (r.map f).reverse) ++ [f i]) := by
    have hq := t.fromRoot (l := i::u) ok
    simpa [r] using hq
  have h1 : Path R (((F.stem ++ ((r.drop cut).map f).reverse) ++
      ((r.take cut).map f).reverse) ++ [f i]) := by
    have e : (r.map f).reverse =
        ((r.drop cut).map f).reverse ++ ((r.take cut).map f).reverse := by
      rw [← List.reverse_append, ← List.map_append, List.take_append_drop]
    rw [e] at hp
    simpa only [List.append_assoc] using hp
  have le : 2 * d ≤ ((r.take cut).map f).reverse.length + 1 := by
    simp only [r,cut,List.length_reverse,List.length_map,List.length_take,
      List.length_append,List.length_singleton]
    omega
  have ne := no_old F.bounds h1 le he
  rw [List.mem_append,List.mem_reverse,not_or] at ne
  refine ⟨ne.1,ne.2,?_⟩
  intro eq
  by_contra nm
  have ny : y ≠ f i := by
    rintro rfl
    exact F.bounds.asym he he
  have nmem : y ∉ (F.stem ++ (r.map f).reverse) ++ [f i] := by
    rw [List.mem_append,List.mem_append,List.mem_reverse,List.mem_singleton]
    exact fun h => h.elim (fun e => e.elim ne.1 nm) ny
  have c := F.limit _ (hp.snoc he nmem)
  simp only [r,List.length_append,List.length_reverse,List.length_map,List.length_singleton] at c
  omega

/-- Checking all smaller labels, with the last choice reserved for
a previously unnamed vertex. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => p k && allBelow p k

theorem below_ok {p : ℕ → Bool} (h : allBelow p n = true) (hj : j < n) :
    p j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases e : j = n
    · rw [e, h.1]
    exact ih h.2 (by omega)

/-- All admissible choices for one specified outgoing arc.
The supplied trail runs from the root to its tail. -/
def extendTest (d n g i : ℕ) (u : List ℕ) (block : ℕ → Bool)
    (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  let r := u ++ [15]
  decide (n < 32) && decide (2*d ≤ u.length+2) &&
  trailOK n g 0 (i :: r) &&
  allBelow (fun j =>
    (j == i) || arc g j i || block j ||
    (r.drop (2*d-1)).contains j ||
    ((u.length + 2 == 16) && !r.contains j) ||
    next (max n (j+1)) (insertArc g i j) j) (n+1)

theorem Draw.name {y : V} (t : Draw F n g f) (hn : n < 32) (hy : y ∉ F.stem) :
    ∃ j f', j ≤ n ∧ Draw F (max n (j+1)) g f' ∧
      (∀ k, k < n → f' k = f k) ∧ f' j = y := by
  by_cases e : ∃ j, j < n ∧ f j = y
  · obtain ⟨j,hj,rfl⟩ := e
    exact ⟨j,f,hj.le,by rwa [max_eq_left hj],fun _ _ => rfl,rfl⟩
  · obtain ⟨f',ht,he,hj⟩ := t.grow hn hy
      (fun k h e' => e ⟨k,h,e'.symm⟩)
    exact ⟨n,f',le_rfl,by simpa,he,hj⟩

theorem extend_ok {u : List ℕ} {y : V} {block : ℕ → Bool} {next : ℕ → ℕ → ℕ → Bool}
    (t : Draw F n g f) (he : R (f i) y)
    (hb : ∀ j, j < n → block j = true → y ≠ f j)
    (fresh : block n = false)
    (ok : extendTest d n g i u block next = true) :
    ∃ j f', j ≤ n ∧ Draw F (max n (j+1)) (insertArc g i j) f' ∧
      (∀ k, k < n → f' k = f k) ∧ f' j = y ∧
      next (max n (j+1)) (insertArc g i j) j = true := by
  unfold extendTest at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,len⟩,ht⟩,all⟩ := ok
  have hi := ((trailInfo ht).2.1 i (List.mem_cons_self ..)).1
  obtain ⟨hy,hprev,hterm⟩ := t.candidates ht len he
  obtain ⟨j,f',hj,t',hf,hj'⟩ := t.name hn hy
  have ii : i < max n (j+1) := by omega
  have jj : j < max n (j+1) := by omega
  have e : R (f' i) (f' j) := by rwa [hf i hi,hj']
  refine ⟨j,f',hj,t'.add ii jj e,hf,hj',?_⟩
  have eq := below_ok all (show j < n+1 by omega)
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
    Bool.and_eq_true,Bool.not_eq_true'] at eq
  rcases eq with (((((same | rev) | banned) | old) | full) | good)
  · subst j
    exact (F.bounds.asym e e).elim
  · exact (F.bounds.asym e (t'.edge ii rev)).elim
  · by_cases jl : j = n
    · simp [jl,fresh] at banned
    have hlt : j < n := by omega
    exact (hb _ hlt banned (hj'.symm.trans (hf _ hlt))).elim
  · have jl := ((trailInfo ht).2.1 j (List.mem_cons_of_mem _
      (List.mem_of_mem_drop old))).1
    exact (hprev (List.mem_map.mpr ⟨j,old,(hf j jl).symm.trans hj'⟩)).elim
  · obtain ⟨k,hk,ek⟩ := List.mem_map.mp (hterm full.1)
    have kl := ((trailInfo ht).2.1 k (List.mem_cons_of_mem _ hk)).1
    have jk : j = k := t'.inj _ _ jj (by omega)
      (hj'.trans (ek.symm.trans (hf k kl).symm))
    have mem : (u ++ [15]).contains j = true := List.contains_iff_mem.mpr (jk.symm ▸ hk)
    rw [full.2] at mem
    contradiction
  · exact good

/-- During an indegree check, a last exit from a chosen set of names
leaves a simple path back to the specified target. The initial vertex
of the remaining path is v. The last vertex must avoid the exceptions. -/
structure Thread where
  target : ℕ
  v : ℕ
  used : ℕ
  skip : List ℕ

def Thread.holds (a : Thread) (R : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  a.target < n ∧ a.v < n ∧ bit a.used a.target = true ∧
  (∀ i ∈ a.skip, i < n) ∧
  ∃ l : List V, (f a.v :: l).Nodup ∧
    ((f a.v :: l) ++ [f a.target]).IsChain R ∧
    (∀ y ∈ l, ∀ i, i < n → bit a.used i = true → y ≠ f i) ∧
    ∀ z t, f a.v :: l = t ++ [z] → z ∉ a.skip.map f

def Thread.move (a : Thread) (j : ℕ) : Thread :=
  ⟨a.target,j,a.used ||| flag j,a.skip⟩

def Claim (t : Option Thread) (R : V → V → Prop) (n : ℕ) (f : ℕ → V) : Prop :=
  match t with
  | none => True
  | some a => a.holds R n f

abbrev Check := ℕ → ℕ → Option Thread → Bool

def Valid (F : Frame R d) (go : Check) : Prop :=
  ∀ {n g t f}, Draw F n g f → Claim t R n f → go n g t = true → False

theorem thread_init {x B : ℕ} {omitList : List ℕ} (_t : Draw F n g f) (hx : x < n)
    (hB : bit B x = true) (he : ∀ i ∈ omitList, i < n)
    (hl : omitList.length < d) :
    ∃ i, i < n ∧ bit B i = true ∧ (Thread.mk x i B omitList).holds R n f := by
  obtain ⟨y,hy,notin,hr⟩ := F.bounds.inn (f x) (omitList.map f) (by simpa)
  have ne : f x ≠ y := by rintro rfl; exact F.bounds.asym hy hy
  obtain ⟨l,hp⟩ := simple hr ne
  let A := fun z => ∃ i, i < n ∧ bit B i = true ∧ f i = z
  have has : ∃ z ∈ (f x :: l) ++ [y], A z :=
    ⟨f x, by simp, x,hx,hB,rfl⟩
  obtain ⟨p,z,q,eq,⟨i,hi,hb,rfl⟩,hz⟩ := lastSplit A has
  have hc : (((f x :: l) ++ [y]) ++ [f x]).IsChain R := by
    rw [List.append_assoc]
    exact snoc.mpr ⟨hp.2,hy⟩
  rw [eq,List.append_assoc] at hc
  rw [eq] at hp
  refine ⟨i,hi,hb,hx,hi,hB,he,q,hp.right.1,(List.isChain_append.mp hc).2.1,?_,?_⟩
  · exact fun w hw k hk he e => hz w hw ⟨k,hk,he,e.symm⟩
  · intro w r e
    have e' : (f x :: l) ++ [y] = (p ++ r) ++ [w] := by
      rw [eq, List.append_assoc]
      exact congrArg (p ++ ·) e
    exact (List.append_singleton_inj.mp e').2 ▸ notin

theorem thread_move {a : Thread} {l : List V} {y : V} {f' : ℕ → V}
    (hx : a.target < n) (hb : bit a.used a.target = true)
    (hl : ∀ i ∈ a.skip, i < n) (hn : (f a.v :: y :: l).Nodup)
    (hc : ((f a.v :: y :: l) ++ [f a.target]).IsChain R)
    (ha : ∀ z ∈ y::l, ∀ k, k < n → bit a.used k = true → z ≠ f k)
    (hf : ∀ z p, f a.v :: y :: l = p ++ [z] → z ∉ a.skip.map f)
    (hj : j ≤ n) (eq : ∀ k, k < n → f' k = f k) (hj' : f' j = y) :
    (a.move j).holds R (max n (j+1)) f' := by
  unfold Thread.holds Thread.move
  dsimp only
  refine ⟨by omega,by omega,bit_add.mpr (Or.inl hb),
    fun k h => (hl k h).trans_le (le_max_left ..),l,?_⟩
  rw [hj',eq a.target hx]
  refine ⟨(List.nodup_cons.mp hn).2,hc.tail,?_,?_⟩
  · intro z hz k hk he
    by_cases e : k = j
    · subst k
      rw [hj']
      intro e'
      exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (e' ▸ hz)
    have hlt : k < n := by omega
    rw [eq k hlt]
    exact ha z (List.mem_cons_of_mem _ hz) k hlt ((bit_add.mp he).resolve_right e)
  · intro z p e hz
    apply hf z (f a.v :: p) (congrArg (f a.v :: ·) e)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨k,hk,(eq _ (hl _ hk)).symm⟩

def farTest (d n g : ℕ) (a : Thread) (u : List ℕ) : Bool :=
  decide (2*d ≤ u.length + 2) && u.all (bit a.used) &&
    trailOK n g 0 (a.v :: (u ++ [a.target]))

theorem far_ok {a : Thread} {u : List ℕ} {l : List V} {y : V}
    (t : Draw F n g f) (hx : a.target < n) (hb : bit a.used a.target = true)
    (hn : (f a.v :: y :: l).Nodup)
    (hc : ((f a.v :: y :: l) ++ [f a.target]).IsChain R)
    (ha : ∀ z ∈ y :: l, ∀ k, k < n → bit a.used k = true → z ≠ f k)
    (ok : farTest d n g a u = true) : False := by
  simp only [farTest,Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨le,hall⟩,tr⟩ := ok
  have hp : Path R ((f a.target :: (u.map f).reverse) ++ [f a.v]) := by
    simpa using t.path tr
  have distinct : f a.target ≠ f a.v := by
    have ne := (nd_join.mp hp.1).2.2 (f a.target) (by simp)
    simpa using ne
  have hq : Path R ((f a.v :: y :: l) ++ [f a.target]) := by
    refine ⟨nd_join.mpr ⟨hn,by simp,?_⟩,hc⟩
    intro z hz he
    have eq := List.mem_singleton.mp he
    rcases List.mem_cons.mp hz with rfl | hz
    · exact distinct eq.symm
    · exact ha z hz _ hx hb eq
  have le' := circuit_bound F.bounds hp hq (by
    intro z hz hzl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    have hh := (trailInfo tr).2.1 i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
    exact ha _ hzl i hh.1 (hall i hi) rfl)
  simp only [List.length_reverse,List.length_map,List.length_cons] at le'
  omega

/-- One step: either close immediately or follow the next edge.
The far case prunes every positive length at once. -/
def threadTest (d n g : ℕ) (a : Thread) (far : Bool) (u : List ℕ)
    (next : ℕ → Check) : Bool :=
  let x := a.target
  let i := a.v
  ((i == x) || arc g x i || a.skip.contains i ||
    next 32 n (insertArc g i x) none) &&
  (if far then farTest d n g a u else
    extendTest d n g i u (fun j => decide (j < n) && bit a.used j)
      (fun n' g' j => next j n' g' (some (a.move j))))

theorem thread_ok {a : Thread} {u : List ℕ} {far : Bool} {next : ℕ → Check}
    (vnext : ∀ j, Valid F (next j))
    (t : Draw F n g f) (w : a.holds R n f)
    (ok : threadTest d n g a far u next = true) : False := by
  obtain ⟨hx,hi,hb,hl,l,hn,hc,ha,hf⟩ := w
  unfold threadTest at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  cases l with
  | nil =>
    have e : R (f a.v) (f a.target) := hc.rel
    have h := ok.1
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    rcases h with (((same | rev) | sk) | done)
    · rw [same] at e
      exact F.bounds.asym e e
    · exact F.bounds.asym e (t.edge hi rev)
    · exact hf _ [] rfl (List.mem_map.mpr ⟨a.v,sk,rfl⟩)
    · exact vnext 32 (t.add hi hx e) (t := none) trivial done
  | cons y l =>
    have h := ok.2
    split at h
    · exact far_ok t hx hb hn hc ha h
    have bi : ∀ j, j < n → (decide (j < n) && bit a.used j) = true → y ≠ f j :=
      fun j hj he => ha y (by simp) j hj (Bool.and_eq_true_iff.mp he).2
    obtain ⟨j,f',hj,t',he,hf',done⟩ := extend_ok t hc.rel bi (by simp) h
    exact vnext j t' (t := some (a.move j)) (thread_move hx hb hl hn hc ha hf hj he hf') done

/-- Select one more out-neighbor beyond a prescribed list. This form also
allows a row of the graph to be proved contained in a given set. -/
def rowTest (d n g i : ℕ) (avoid u : List ℕ) (next : ℕ → Check) : Bool :=
  extendTest d n g i u (fun j => decide (j < n) && avoid.contains j)
    (fun n' g' j => next j n' g' none)

theorem row_ok {u avoid : List ℕ} {next : ℕ → Check}
    (vnext : ∀ j, Valid F (next j)) (t : Draw F n g f)
    (ok : rowTest d n g i avoid u next = true) :
    ∀ y, R (f i) y → y ∈ avoid.map f := by
  intro y he
  by_contra hy
  have h : ∀ j, j < n → (decide (j < n) && avoid.contains j) = true → y ≠ f j := by
    intro j _ eq hj
    have e := (Bool.and_eq_true_iff.mp eq).2
    exact hy (List.mem_map.mpr ⟨j,List.contains_iff_mem.mp e,hj.symm⟩)
  unfold rowTest at ok
  obtain ⟨j,_,_,ht,_,_,hc⟩ := extend_ok t he h (by simp) ok
  exact vnext j ht (t := none) trivial hc

def inTest (d n g x B : ℕ) (avoid : List ℕ) (next : ℕ → Check) : Bool :=
  decide (x < n) && bit B x && decide (avoid.length < d) &&
    avoid.all (fun i => decide (i < n)) &&
    allBelow (fun i => !bit B i || next i n g (some ⟨x,i,B,avoid⟩)) n

theorem in_ok {x B : ℕ} {avoid : List ℕ} {next : ℕ → Check}
    (vnext : ∀ j, Valid F (next j)) (t : Draw F n g f)
    (ok : inTest d n g x B avoid next = true) : False := by
  simp only [inTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hx,hb⟩,hl⟩,ha⟩,br⟩ := ok
  obtain ⟨i,hi,he,h⟩ := thread_init t hx hb ha hl
  have e := below_ok br hi
  simp only [he,Bool.not_true,Bool.false_or] at e
  exact vnext i t (t := some ⟨x,i,B,avoid⟩) h e

/-- Certificate words are read from the low bits. Vertex indices use
five bits. An index may select the same proof as another index.
Tables store offsets with an optional common subproof. No assumption on the encoder enters the soundness theorem. -/
def slice (w start len : ℕ) : ℕ := (w >>> start) &&& ((1 <<< len) - 1)
def byte5 (w start : ℕ) : ℕ := (w >>> start) &&& 31
def subproof (w i : ℕ) : ℕ :=
  if w &&& 1 == 0 then w >>> 1 else
    let j := i % slice w 1 6
    let k := byte5 w 7
    let a := slice w (12+k*j) k
    let b := slice w (12+k*(j+1)) k
    slice w a (b-a)

def readTrail : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, w => (w &&& 31) :: readTrail k (w >>> 5)

theorem read_length (k w : ℕ) : (readTrail k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [readTrail,ih]

def omitNames (d a b : ℕ) : List ℕ := if d == 2 then [a] else [a,b]

def replay (d : ℕ) (rs : List Pattern) : ℕ → ℕ → Check
  | 0, _, _, _, _ => false
  | depth+1, w, n, g, t =>
    let a := byte5 w 3
    let b := byte5 w 8
    let c := byte5 w 13
    let l := byte5 w 18
    let cb := fun w' i => replay d rs depth (subproof w' i)
    match w &&& 7 with
    | 0 =>
      decide (2*d < c+2) && arc g a b &&
      trailOK n g 0 (a :: (readTrail c (w >>> 18) ++ [b]))
    | 1 => trailOK n g 0 (readTrail 16 (w >>> 3) ++ [15])
    | 2 =>
      match rs[a]? with
      | none => false
      | some q => reuse n g (fun i => byte5 w (8+5*i)) q
    | 3 =>
      let omitList := omitNames d b c
      decide (omitList.length < d) &&
      rowTest d n g a omitList (readTrail l (w >>> 23)) (cb (w >>> (23+5*l)))
    | 4 => inTest d n g a (slice w 18 32) (omitNames d b c) (cb (w >>> 50))
    | 5 =>
      match t with
      | none => false
      | some z => threadTest d n g z false (readTrail a (w >>> 8)) (cb (w >>> (8+5*a)))
    | 6 =>
      match t with
      | none => false
      | some z => threadTest d n g z true (readTrail a (w >>> 8)) (cb (w >>> (8+5*a)))
    | _ => false

theorem replay_sound {rs : List Pattern} (hrs : Rules F rs) (depth w : ℕ) :
    Valid F (replay d rs depth w) := by
  induction depth generalizing w with
  | zero =>
    intro n g t f _ _ ok
    simp [replay] at ok
  | succ depth ih =>
    intro n g t f draw claim ok
    unfold replay at ok
    dsimp only at ok
    have vc : ∀ w', ∀ i, Valid F (replay d rs depth (subproof w' i)) :=
      fun _ _ => ih _
    split at ok
    · rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      have bound := draw.cycle ok.2 ok.1.2
      rw [read_length] at bound
      exact Nat.not_le.mpr ok.1.1 bound
    · have e := F.limit _ (draw.fromRoot ok)
      simp only [List.length_append,List.length_reverse,List.length_map,
        read_length,List.length_singleton] at e
      omega
    · split at ok
      · contradiction
      · rename_i q hm
        exact reuse_ok draw (hrs q (List.mem_of_getElem? hm)) ok
    · rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      have h := row_ok (vc _) draw ok.2
      obtain ⟨y,e,hn⟩ := F.bounds.out (f (byte5 w 3))
        ((omitNames d (byte5 w 8) (byte5 w 13)).map f) (by rw [List.length_map]; exact ok.1)
      exact hn (h y e)
    · exact in_ok (vc _) draw ok
    · cases t with
      | none => contradiction
      | some z => exact thread_ok (vc _) draw (a := z) claim ok
    · cases t with
      | none => contradiction
      | some z => exact thread_ok (vc _) draw (a := z) claim ok
    · contradiction

theorem certified {rs : List Pattern} {q : Pattern} {w : ℕ}
    (hrs : Rules F rs)
    (h : replay d rs 64 w q.count q.data none = true) : Blocked F q :=
  fun _ draw => replay_sound hrs 64 w draw (t := none) trivial h

/-! Applying the finite checks to an arbitrary maximum path. -/

def twoBack : Pattern := ⟨16,[(0,2)]⟩
def blank : Pattern := ⟨16,[]⟩

def checkRow (rs : List Pattern) (i next : ℕ) (u : List ℕ) (w : ℕ) : Bool :=
  rowTest 3 16 twoBack.data i [next,4,5] u
    (fun j => replay 3 rs 64 (subproof w j))

theorem force_row {F : Frame R 3} {rs : List Pattern} (hrs : Rules F rs)
    {i k w : ℕ} {u : List ℕ} (test : checkRow rs i k u w = true)
    (t : Draw F 16 twoBack.data f) :
    R (f i) (f k) ∧ R (f i) (f 4) ∧ R (f i) (f 5) ∧
    ∀ y, R (f i) y → y = f k ∨ y = f 4 ∨ y = f 5 := by
  have e : ∀ y, R (f i) y → y = f k ∨ y = f 4 ∨ y = f 5 := by
    have rr := row_ok (fun j => replay_sound hrs 64 (subproof w j)) t
      (show rowTest 3 16 twoBack.data i [k,4,5] u
        (fun j => replay 3 rs 64 (subproof w j)) = true from test)
    simpa using rr
  obtain ⟨a,ha,hna⟩ := F.bounds.out (f i) [f 4,f 5] (by simp)
  obtain ⟨b,hb,hnb⟩ := F.bounds.out (f i) [f k,f 5] (by simp)
  obtain ⟨c,hc,hnc⟩ := F.bounds.out (f i) [f k,f 4] (by simp)
  simp at hna hnb hnc
  have ea := e a ha
  have eb := e b hb
  have ec := e c hc
  refine ⟨?_,?_,?_,e⟩ <;> grind

theorem no_twoBack [Fintype V] {F : Frame R 3} {rs : List Pattern} (hrs : Rules F rs)
    {w0 w1 w2 : ℕ}
    (c0 : checkRow rs 0 2 [1,2,3,4,5,6,7,8,9,10,11,12,13,14] w0 = true)
    (c1 : checkRow rs 1 0 [2,3,4,5,6,7,8,9,10,11,12,13,14] w1 = true)
    (c2 : checkRow rs 2 1 [3,4,5,6,7,8,9,10,11,12,13,14] w2 = true) :
    Blocked F twoBack := by
  intro f t
  change Draw F 16 twoBack.data f at t
  obtain ⟨ac,ax,as',ha⟩ := force_row hrs c0 t
  obtain ⟨_,bx,bs,hb⟩ := force_row hrs c1 t
  obtain ⟨_,cx,cs,hc⟩ := force_row hrs c2 t
  let p := F.stem ++ [f 15,f 14,f 13,f 12,f 11,f 10,f 9,f 8,f 7,f 6]
  have hp : MaxPath R (p ++ [f 5,f 4,f 3,f 2,f 1,f 0]) := by
    unfold p
    rw [List.append_assoc]
    constructor
    · exact t.fromRoot (l := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]) (by decide +kernel)
    · intro q hq
      simpa using F.limit q hq
  apply triangle F.bounds hp ac ax as' bx bs cx cs
  intro y z hy e
  rcases hy with rfl | rfl | rfl
  · rcases ha z e with eq | eq | eq <;> simp [eq]
  · rcases hb z e with eq | eq | eq <;> simp [eq]
  · rcases hc z e with eq | eq | eq <;> simp [eq]

theorem Rules.expand {rs : List Pattern} {q : Pattern} (hrs : Rules F rs)
    (hq : Blocked F q) : Rules F (rs ++ [q]) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hrs _ h
  · rw [List.mem_singleton.mp h]
    exact hq

/-- Realise the empty pattern at the end of any sufficiently long
maximum path. Nothing in the stem needs a name in a certificate. -/
theorem realise (h : Bounds R d) (hp : MaxPath R p) (plen : 16 ≤ p.length) :
    ∃ (F : Frame R d) (f : ℕ → V), Draw F blank.count blank.data f := by
  let r := p.reverse
  have len : 16 ≤ r.length := by simpa [r]
  have nd : r.Nodup := List.nodup_reverse.mpr hp.1.1
  have hc : r.IsChain (fun x y => R y x) := List.isChain_reverse.mpr hp.1.2
  let f := fun i => r.getD i r[15]
  have fe : ∀ i, ∀ hi : i < r.length, f i = r[i] :=
    fun _ hi => List.getD_eq_getElem _ _ hi
  let stem := (r.drop 16).reverse
  have start : Path R (stem ++ [f 15]) := by
    have ht : Path R (r.drop 15).reverse := by
      refine ⟨List.nodup_reverse.mpr (List.Pairwise.sublist (List.drop_sublist _ _) nd),?_⟩
      exact List.isChain_reverse.mpr (hc.drop _)
    rw [List.drop_eq_getElem_cons (show 15 < r.length by omega),List.reverse_cons] at ht
    rw [fe _ (by omega)]
    exact ht
  have limit : ∀ q, Path R q → q.length ≤ stem.length + 16 := by
    intro q hq
    have le := hp.2 q hq
    simp only [stem,r,List.length_reverse,List.length_drop]
    omega
  let F : Frame R d := ⟨stem,f 15,h,start,limit⟩
  have hl : Layout F 16 f := by
    refine ⟨le_rfl,by decide,rfl,?_,?_⟩
    · intro i j hi hj eq
      rw [fe _ (by omega),fe _ (by omega)] at eq
      exact nd.getElem_inj_iff.mp eq
    · intro i hi
      have n : (r.take 16 ++ r.drop 16).Nodup := by simpa
      have hm : f i ∈ r.take 16 := by
        have m := List.getElem_mem (show i < (r.take 16).length by simp; omega)
        rw [List.getElem_take] at m
        rwa [fe _ (by omega)]
      intro h'
      exact (nd_join.mp n).2.2 _ hm (List.mem_reverse.mp h')
  refine ⟨F,f,?_⟩
  apply make_draw hl backbone
  intro e he
  have all : ∀ a ∈ backbone, a.1 = a.2 + 1 ∧ a.1 < 16 := by decide
  obtain ⟨eq,hi⟩ := all e he
  refine ⟨hi,by omega,?_⟩
  rw [fe _ (by omega),fe _ (by omega)]
  obtain ⟨k,j⟩ := e
  simp only at eq
  subst k
  exact hc.getElem j (by omega)

theorem no_rules (F : Frame R d) : Rules F [] := by
  intro r hr
  simp at hr


/-! Finite exclusions.

Each list below is a conjunction of additional arcs on the named path.
In particular, labels 16 and 17, when used, denote distinct vertices
outside the entire path. All integers below are proof data for replay.
-/

def proofData0 : ℕ := 0x310460200c411e8241ec4309400310f6229345210230008a426c5b9ac5a928398a01882ea7358b5250731403136c188a4d86aad060cfc3292d234000000fc020c0c42dcd62d4941cc520c507539ac5a928398a4189b79ac5a928398a4800620900620937358b52507314838004120082426c5b9ac5a928398a4188300100621ee6b16a4a0e6290620bad4d5341f07c1ed02629397a382898000800f805081885a71b1805ab0ae6b16a4a0e62906cb885b9ac5a928398a41882eb86ef2dd115426c272c58000000f80209045b10c24000c43d107b16e6b16a4a0e62900313ae220f73db53cea81e2058000000f804181885b9ac5a928398a418a0ebcd62d4941cc520c5008080310f7358b525073148100c50200c5026a0426c5b9ac5a928398a41882ea7358b5250731483136e280f42509350d43509ca4a8d908382898000800f804195dcdc15282b9ac5a928398a4189b79ac5a928398a41c0020900411ec5b9ac5a928398a4188300100621ee6b16a4a0e6290620bac889106108d11014c1656340004003c02840c42d88612800621e8a30900031149a2909b16e6b16a4a0e6280620ba9cd62d4941cc500c4db88a3d7ba545200f62f92d234000000fc020c0c42d01adc2dc2dc24280a8c16e6b16a4a0e62906cb885b9ac5a928398a41882eb2091ea14812a090c120000001e00827358b525073148310600218823d0603dcd62d4941cc52004180c86216e6b16a4a0e6290628840401887b9ac5a928398a41882ebcd62d4941cc520c20144a028809b16e6b16a4a0e6290628ba9cd62d4941cc520c4dbcd62d4941cc520c418448031049b9ac5a928398a4880418100620937358b52507314838804120082426c5b9ac5a928398a4188310100621ee6b16a4a0e6290620bae2b3f41f07c1ed02629397a382898001800f80519cd62d4941cc520c4175f23c8204345077358b5250731483136c0628935b6a993fe484860ea165634000c003c020c0c42dcd62d4941cc500c4175c4309400310f45184800188a4d148408c0022909b16e6b16a4a0e6280620ba9cd62d4941cc500c4db0188a4d0e438e7b9ecf2d096a46460e0a260002007e0106062169158b08b02b52b505460b7358b525073148365c42dcd62d4941cc520c4175a93a93a29a150bc0ad06060d0001000f00410e6b16a4a0e6290620b8638339ac5a928398a41882e10a0f6bd5115edaf6c0b405a68b7358b5250731483134000b39ac5a928398a41882e18c0ce6b16a4a0e6290620b84203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem two_done (F : Frame R 2) : Blocked F blank :=
  certified (w := proofData0) (q := blank) (no_rules F) (by decide +kernel)

def prior0 : List Pattern := []

/- First exclude two long backward jumps from the third-last vertex. -/
def local1 : Pattern := ⟨16,[(2,7)]⟩
def branch1v0 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(2,7)]⟩
def branch1v0Data : ℕ := 0x29062284e00290622e8311ca13000a4188e6d88e6284a0020c4731b62398a609000311cc5368068398a711041010c519440341cc6114759a84e15cd62d4940404188e671c85700d07314e220951604e90ae6b16a4a020188e62b8c323f46df6e304877358b5250100c47315c719180520c9a9062284e00290622e8311ca13000a4188e6d88e6284a0020c4731b62398a609000311cc5368068398a7110404398a3288068398c228e93509c2b9ac5a9280808311cce390ae01a0e629c441292c09d215cd62d494040311cc5718647e7db6d86090ee6b16a4a020188e62b8e32300a41937358b5250731483845d79ac5a928398a41c22ea7358b5250731483836f358b525073148384e323cd62d4941cc520e13a449cd62d4941cc520e13759acd66ae37190922dcd62d4941cc520e0da7358b525073148365e6b16a4a0f19402020c4528040520c48dcd62d4941cd194020188a50080a4188e9dcd62d4941cc58ca0100ca500808311cc9dcd62d4941cc524650080a5008062398a9dcd62d4941cc520e32804a50080a436e6b16a4a0e6290628ca0528040520cfb9ac5a928398a4186719139ac5a928398a41882ebcd62d4941cc520c31940c68f2274857358b5250731483136f358b52507314830823227358b5250731483105d62e61b1f5584984984984984984984984984963d41d1fcfdcdf8c006743f189c001c03fe308c39ac5a928398a41c22ea7358b52507314838369cd62d4941cc520d96020c4581c0202906236e6b16a4a0e68040520c4410148311cfb9ac5a928398b008083110404188e63ee6b16a4a0e62920100c44100c47314fa02909b9ac5a928398a418a0101040520cbb9ac5a928398a4188318139ac5a928398a41882ea7358b5250731483136f358b52507314831041027358b5250731483105d7a353113113113113113113113113111d8fe0de8bf0b909c061439188c000403fe038400a419345f5e38040020343b9ac5a928398a45da41937358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620bad1828353cf9c2ccd82f41650670205a44000003fc620ce6b16a4a0e6290708baf358b5250731483845d4e6b16a4a0e6290706de6b16a4a0e6290709c6479ac5a928398a41c2748939ac5a928398a41c26eb359acd5c6e321245b9ac5a928398a41c1b4e6b16a4a0e62906cbcd62d4941e3280404188a50080a41891b9ac5a92839a3280403114a010148311d3b9ac5a928398b194020194a01010623993b9ac5a928398a48ca01014a0100c473153b9ac5a928398a41c650094a0101486dcd62d4941cc520c51940a50080a419f7358b52507314831067127358b5250731483105d79ac5a928398a418831918d1e44e90ae6b16a4a0e6290626de6b16a4a0e62906208224e6b16a4a0e6290620bac5cc363eab093093093093093093093093092c7a83a3f9fb9bf1800ce87e3138003807fc61187358b5250731483845d4e6b16a4a0e6290706d39ac5a928398a41b2c04188b038040520c46dcd62d4941cd0080a41888202906239f7358b52507316010106220808311cc7dcd62d4941cc524020188820188e629f4052137358b5250731483140202080a41977358b52507314831063027358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e62906208204e6b16a4a0e6290620baf46a6226226226226226226226226223b1fc1bd17e1721380c28723118000807fc0708014832698c26308f38f3c018006070b7358b525073148bb48326e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c4175a4728d6a22e8419fc818305b80d70229c44000003fc220c

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch1v0Checked {F : Frame R 3} (h : Rules F prior0) : Blocked F branch1v0 :=
  certified (q := branch1v0) (w := branch1v0Data) h (by decide +kernel)

def branch1v0Rules : List Pattern := prior0 ++ [branch1v0]

def branch1v1Data : ℕ := 0xa4188a13800a4188ba90623982600148311cdb11cc509400311cc5d1cc5284800188e629b473148608c002398a436a41937358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620bada746c7afc35cafa94598cca22000001fe11067b9ac5a928398a41882002e408b0d0345077358b5250731483105c5181fb9ac5a928398a41882002a4188a13800a4188ba0c47284c002906239b4188e6304a0020c4731b47314a1200047314ba398a430460011cc521b520c9b9ac5a928398a41882ea7358b5250731483136f358b5250731483105d6d4a3a437cdae57d4a2cc66511000000ff0883387cc02a5057358b5250731483105c5201ffe8220b5615cd62d4941cc520c41708a0748311427001483117520c47304c002906239b62398a1280062398ba398a509000311cc5368e6290c118004731486d48326e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c4175b4e8d8f5f86b95f528b3199444000003fc220cf7358b5250731483104005c81161a068a0ee6b16a4a0e6290620b8a303f7358b5250731483104005062268311ca130008311cbb11cc5094004188e6368e629424000c47314da398a430460011cc521b7358b5250731483140202010622639ac5a928384041b2f358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620bae7993dc34bc9aff294598cca22000001fe71060041889a0c47284c0020c472ec4731425001062398da398a509000311cc5368e6290c118004731486dcd62d4941cc520c5008080418898e6b16a4a0e62906cbcd62d4941cc520c417539ac5a928398a4189b79ac5a928398a41882ebaed982ea540959039531781bd644000003fc220cee3c6816ac2b9ac5a928398a41882e20c0efadff80c1815cd62d4941cc520c417086074e36443220080d0ee6b16a4a0e6290620b88203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch1v1Checked {F : Frame R 3} (h : Rules F branch1v0Rules) : Blocked F local1 :=
  certified (q := local1) (w := branch1v1Data) h (by decide +kernel)

theorem step1 {F : Frame R 3} (r0 : Rules F prior0) : Blocked F local1 := by
  have r1 : Rules F branch1v0Rules := r0.expand (branch1v0Checked r0)
  exact branch1v1Checked r1

def prior1 : List Pattern := prior0 ++ [local1]

def local2 : Pattern := ⟨16,[(2,6)]⟩
def branch2v0 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(2,6)]⟩
def branch2v0Data : ℕ := 0x520c4509800520c45d0623142500106231762314a1200062314ba9062284c00290622e83118a1280083118bb118a5090003118a5d01483289001014832e8083414470080a41a0da02906839f40341cc611402020d0731f40341cc538880100d07314fa02909bdcd62d494040520c508811cd62d494040520c4da7358b525010148365c520d05d8a4184a20018a41a026da860f5cd251d3bae29be600e0a26000003fe218a00520c9bdcd62d4941c202906230100520c9b9ac5a928398a41c22ebcd62d4941cc520e117539ac5a928398a41c1b64520c9b9ac5a92839a3218405214a01014831237358b52507316321840429402020c4646e6b16a4a0e62923218405280403118a8dcd62d4941cc520e32804a50080a436e6b16a4a0e6290628ca0528040520cfb9ac5a928398a4186328148a4188bb9ac5a928398a4184119148a418826d556844718ab1562ac558ab1562ac558ab155e934f59894cea9611d0b4e000e00ff18467358b5250731483845d79ac5a928398a41c22ea7358b5250731483836c8a41937358b5250734644184052940202906246e6b16a4a0e62c64418405280404188c8dcd62d4941cc524650080a50080623151b9ac5a928398a41c650094a0101486dcd62d4941cc520c51940a50080a419f7358b52507314830c6502914831177358b525073148308232291483104daaad088e31562ac558ab1562ac558ab1562abd269eb31299d52c23a169c001c01fe308cb3e5b70306057358b5250731483845d02c9f358b5250731483845d79ac5a928398a41c22ea7358b5250731483836c8a41937358b5250734643080a42940202906246e6b16a4a0e62c64308085280404188c8dcd62d4941cc524643080a50080623151b9ac5a928398a41c650094a0101486dcd62d4941cc520c51940a50080a419f7358b52507314830c6502914831177358b525073148308232291483104daaad088e31562ac558ab1562ac558ab1562abd269eb31299d52c23a169c001c01fe308ce6b16a4a0e6290708baf358b5250731483845d4e6b16a4a0e6290706de6b16a4a0e6290709c645220e04dee6b16a4a0e6290700800a10994c908844248b7358b525073148365e6b16a4a0e68c8610148528040520c48dcd62d4941cc58c861010a50080831191b9ac5a928398a48c861014a0100c462a37358b52507314838ca01294020290db9ac5a928398a418a32814a01014833ee6b16a4a0e6290618ca05220c44dcd62d4941cc520c208c8a4418825d9ef1759789712e25c4b89712e25c4b89712de4345584924e595c1d0b4e000e00ff184663236e818302b9ac5a928398a41c22e80e4f138d016808101a1dcd62d4941cc520e117121267358b5250731483845d4e6b16a4a0e6290706df7358b5250731483804005a2904b8100080d0ee6b16a4a0e62906cbcd62d4941cd0080a41888202906236e6b16a4a0e62c02020c4410106231b7358b525073149008062208062314da02909b9ac5a928398a418a0101040520cbb9ac5a928398a4188318139ac5a928398a41882ea7358b5250731483136f358b52507314831041027358b5250731483105d7cfde7e2088e6063e2a6147086825e08e6930001007f80e10029064d1a04680fd0be5a03000c0e16e6b16a4a0e6291769064dcd62d4941cc520c417539ac5a928398a4189b79ac5a928398a41882eb2e2caff29cc9e80ba82c006480f8e1e000000fe31067358b5250731483845d79ac5a928398a41c22ea7358b5250731483836c8a41937358b5250734643104042940202906246e6b16a4a0e62c64310405280404188c8dcd62d4941cc524643104a50080623151b9ac5a928398a41c650094a0101486dcd62d4941cc520c51940a50080a419f7358b5250731483106322914831177358b525073148310411291483104daaad088e31562ac558ab1562ac558ab1562abd269eb31299d52c23a169c001c01fe308ce6b16a4a0e6290708baf358b5250731483845d4e6b16a4a0e6290706d9148326e6b16a4a0e68c8831040528040520c48dcd62d4941cc58c883104a50080831191b9ac5a928398a48ca01014a0100c462a37358b52507314838ca01294020290db9ac5a928398a418a32814a01014833ee6b16a4a0e6290620c6452290622ee6b16a4a0e6290620822522906209b555a111c62ac558ab1562ac558ab1562ac557a4d3d662533aa584742d38003803fc611967cb6e060c0ae6b16a4a0e6290708ba0593e6b16a4a0e6290708baf358b5250731483845d4e6b16a4a0e6290706d9148326e6b16a4a0e68c8620808528040520c48dcd62d4941cc58c862080a50080831191b9ac5a928398a48c862094a0100c462a37358b52507314838ca01294020290db9ac5a928398a418a32814a01014833ee6b16a4a0e6290620c6452290622ee6b16a4a0e6290620822522906209b555a111c62ac558ab1562ac558ab1562ac557a4d3d662533aa584742d38003803fc6119cd62d4941cc520e1175e6b16a4a0e6290708ba9cd62d4941cc520e0dbcd62d4941cc520e138c8a441c09bdcd62d4941cc520e0100142132992110884916e6b16a4a0e62906cbcd62d4941cd190c41010a50080a41891b9ac5a928398b190c41014a01010623237358b525073149190c41294020188c546e6b16a4a0e6290719402528040521b7358b52507314831465029402029067dcd62d4941cc520c418c8a441889b9ac5a928398a418820894883104bb3de2eb2f12e25c4b89712e25c4b89712e25bc868ab09249cb2b83a169c001c01fe308cc646dd0306057358b5250731483845d01c9e271a02d01020343b9ac5a928398a41c22e2424ce6b16a4a0e6290708ba9cd62d4941cc520e0dbee6b16a4a0e6290700800b4520970200101a1dcd62d4941cc520d979ac5a92839a010148311040520c46dcd62d4941cc58040418882020c4636e6b16a4a0e62920100c44100c4629b4052137358b5250731483140202080a41977358b52507314831063027358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e62906208204e6b16a4a0e6290620baf9fbcfc4111cc0c7c54c28e10d04bc11cd26000200ff01c200520c9a02906512002029065d01068288e010148341b40520d073e8068398c22804041a0e63e8068398a71100201a0e629f4052137b9ac5a928080a418a110239ac5a928080a4189b4e6b16a4a0202906cb8a41a0bb1483404c20018a41a026daae195f52f1fbc4e51c8628e0a26000003fe218a00520c9bdcd62d4941c202906230100520c9a4b0496092c08da51b4849c01f00211e3dcd62d4941cc522ed20c9b9ac5a928398a41882ea7358b5250731483136f358b5250731483105d65f6cba796c32c700be816801a20211e3c000001fc220c

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch2v0Checked {F : Frame R 3} (h : Rules F prior1) : Blocked F branch2v0 :=
  certified (q := branch2v0) (w := branch2v0Data) h (by decide +kernel)

def branch2v0Rules : List Pattern := prior1 ++ [branch2v0]

def branch2v1Data : ℕ := 0x148311426001483117520c4509800520c45d88c4d88c5284800188c52e8c5214230008c5217520c9b9ac5a928398a41882ea7358b5250731483136f358b5250731483105d6397cddf66955500a917143c000001fca20c006231362314a1200062314ba3148508c00231485d48326e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c417596b1bcf39a22ba5205886458f0000007f08833dcd62d4941cc520c4100557611e0e01c2c3b9ac5a928398a41882e28c0fdcd62d4941cc520c41005520c4509800520c45d06231425001062317520c4509800520c45d062314250010623174629346290a1180046290ba9064dcd62d4941cc520c417539ac5a928398a4189b79ac5a928398a41882eb1d3e8d7334aaa80548b8a1e000000fe41060023149a3148508c00231485d48326e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c417596f1c6159a22ba5205886458f0000007f08832b6d1605ab0ae6b16a4a0e6290620b8a403bcd5fa0306057358b5250731483105c2281d20c4509800520c45d483114260014831176231362314a1200062314ba3148508c00231485d48326e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c41758e5f377d9a555402a45c50f0000007f288300188c4d88c5284800188c52e8c5214230008c5217520c9b9ac5a928398a41882ea7358b5250731483136f358b5250731483105d65ac6f3ce688ae94816219163c000001fc220cf7358b52507314831040155d847838070b0ee6b16a4a0e6290620b8a303f7358b52507314831040150622683118a1280083118bb118a5090003118a5d18a4284600118a42ee6b16a4a0e62906280404020c44c7358b52507304041b6f358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620badbd64d071f3f2a01522e2878000003f98418010622683118a1280083118bb118a5090003118a5d18a4284600118a42ef7358b5250731483104005cd62d4941cc520c500808041889baa4c91015cd62d4941cc520d979ac5a928398a41882ea7358b5250731483136f358b5250731483105d739b46600aed3b14816219163c000001fc220ce53b4816ac2b9ac5a928398a41882e20c0f625ed80c1815cd62d4941cc520c41708607a507133898080d0ee6b16a4a0e6290620b88203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch2v1Checked {F : Frame R 3} (h : Rules F branch2v0Rules) : Blocked F local2 :=
  certified (q := local2) (w := branch2v1Data) h (by decide +kernel)

theorem step2 {F : Frame R 3} (r0 : Rules F prior1) : Blocked F local2 := by
  have r1 : Rules F branch2v0Rules := r0.expand (branch2v0Checked r0)
  exact branch2v1Checked r1

def prior2 : List Pattern := prior1 ++ [local2]

/- If the terminal vertex points two steps back, first rule out a second terminal. -/
def local3 : Pattern := ⟨17,[(0,2),(1,16)]⟩
def branch3v0 : Pattern := ⟨19,[(0,2),(0,3),(0,4),(1,16),(1,18),(2,17),(16,2),(16,3),(16,4),(17,0),(18,5)]⟩
def branch3v0Data : ℕ := 0x7358b525073148310650220c4126e6b16a4a0e6290620ca24020c412ee6b16a4a0e6290628baf358b5250731483105d79ac5a928398a418a210148a4188ba4520c5136f7358b52507304028c061491483144db9ac5a928398a100a30190083144c6dcd62d4941cc5204028c0803144c536e6b16a4a0e62906100a240144c521b48a41937358b5250731483105d4e6b16a4a0e6290626d91483144da48c447a0ea9d53aa754ea9d53aa754ea9d532c5668e8e09a521c3a169c001c01fc220ca7b3c016ac2b9ac5a928398a4189b60c412ee6b16a4a0e62c4020c064020c4191b7358b525073149100830200c41914db9ac5a928398a41c40209004191486dcd62d4941cc520c538808041889bdcd62d4941cc520c410017b9ac5a928398a4188200aafbc1e0992110922dcd62d4941cc520d979ac5a928398a4188310100831134083104ba90a90a7391210b8ed4cf0b0c4802c4241854001c00fe228ce6b16a4a0e6290628ce04418a24dcd62d4941cd01064520c8831449ae384682ac0f181dcd62d4941cc520c4dbcd62d4941cc520c4175e6b16a4a0e62c041010644188322ec41914ba0c8a42ee6b16a4a0e6290629c404020c44dcd62d4941cc520c4194480418825dcd62d4941cc520c5175e6b16a4a0e629062984052290622ee6b16a4a0e6290620baf358b52507314831442029148311748a418a66dcd62d4941cc100a7020ca4520c5136e6b16a4a0e6284029c064020c5131b7358b525073148100a70200c51314db9ac5a928398a41840289005131486d229064dcd62d4941cc520c417539ac5a928398a4189b64520c5136a1725e253d6760ec1d83b0760ec1d83b0760ec19babe48a730d81191e6b52001e00fe11065c2aeb5d41c2c3b9ac5a928398a4189b79ac5a928398a418830890083104bb9ac5a928398b10083019008310646dcd62d4941cc5244020c08031064536e6b16a4a0e6290710082401064521b7358b52507314831522020106226f7358b5250731483104005ee6b16a4a0e6290620802a9ade438c121dcd62d4941cc520d979ac5a928398a4188310100831137358b5250731483105d6eaaceeb1d2f1120f3cd58b74530374241854003c00fe228ce6b16a4a0e68083229064418a64dcd62d4941cc520c53a4088314c9b43b43b4384c830c15182dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c4100572c88108105582a02a305b9ac5a928398a41b2f358b525073148310670220c4126e6b16a4a0e68083229064418824d054b09d215cd62d4941cc520c4dbcd62d4941cc520c410408831049bc71e38ee4c7ca34b131889c3d44b010a04db4a8003801fc03087358b5250731483105c51c9f358b525073148310650220c4126e6b16a4a0e6290620ca24020c412ee6b16a4a0e6290628baf358b5250731483105d79ac5a928398a418a210148a4188ba4520c5136f7358b52507304028c061491483144db9ac5a928398a100a30190083144c6dcd62d4941cc5204028c0803144c536e6b16a4a0e62906100a240144c521b48a41937358b5250731483105d4e6b16a4a0e6290626d91483144da48c447a0ea9d53aa754ea9d53aa754ea9d532c5668e8e09a521c3a169c001c01fc220ca7b3c016ac2b9ac5a928398a4189b60c412ee6b16a4a0e62c4020c064020c4191b7358b525073149100830200c41914db9ac5a928398a41c40209004191486dcd62d4941cc520c538808041889bdcd62d4941cc520c410017b9ac5a928398a4188200aafbc1e0992110922dcd62d4941cc520d979ac5a928398a4188310100831134083104ba90a90a7391210b8ed4cf0b0c4802c4241854001c00fe228ce6b16a4a0e6290628ce04418a24dcd62d4941cd01064520c8831449ae384682ac0f181dcd62d4941cc520c4dbcd62d4941cc520c4175e6b16a4a0e62c041010644188322ec41914ba0c8a42ee6b16a4a0e6290629c404020c44dcd62d4941cc520c4194480418825dcd62d4941cc520c5175e6b16a4a0e629062984052290622ee6b16a4a0e6290620baf358b52507314831442029148311748a418a66dcd62d4941cc100a7020ca4520c5136e6b16a4a0e6284029c064020c5131b7358b525073148100a70200c51314db9ac5a928398a41840289005131486d229064dcd62d4941cc520c417539ac5a928398a4189b64520c5136a1725e253d6760ec1d83b0760ec1d83b0760ec19babe48a730d81191e6b52001e00fe11065c2aeb5d41c2c3b9ac5a928398a4189b79ac5a928398a418830890083104bb9ac5a928398b10083019008310646dcd62d4941cc5244020c08031064536e6b16a4a0e6290710082401064521b7358b52507314831522020106226f7358b5250731483104005ee6b16a4a0e6290620802a9ade438c121dcd62d4941cc520d979ac5a928398a4188310100831137358b5250731483105d6eaaceeb1d2f1120f3cd58b74530374241854003c00fe228ce6b16a4a0e68083229064418a64dcd62d4941cc520c53a4088314c9b43b43b4384c830c15182dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c4100572c88108105582a02a305b9ac5a928398a41b2f358b525073148310670220c4126e6b16a4a0e68083229064418824d054b09d215cd62d4941cc520c4dbcd62d4941cc520c410408831049bc71e38ee4c7ca34b131889c3d44b010a04db4a8003801fc03087358b5250731483105c5249fb8cf7f006ce0ae6b16a4a0e6290620b84593

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch3v0Checked {F : Frame R 3} (h : Rules F prior2) : Blocked F branch3v0 :=
  certified (q := branch3v0) (w := branch3v0Data) h (by decide +kernel)

def branch3v0Rules : List Pattern := prior2 ++ [branch3v0]

def branch3v1 : Pattern := ⟨17,[(0,2),(0,3),(0,4),(1,16),(16,2),(16,3),(16,4)]⟩
def branch3v1Data : ℕ := 0x7358b525073148310600220c4126c41813418109bdcd62d4941cc520c410057b9ac5a928398a41882002f7358b5250731483104015cd62d4941cc520c510808041889b9ac5a928398a41882ebcd62d4941cc5080831448041889b9ac5a928398a4080628900622937358b5250731483080512008a426e6b16a4a0e62906290404020c44dee6b16a4a0e6290620800bdcd62d4941cc520c4100557ebef04c90884916e6b16a4a0e62906cbcd62d4941cc520c4175e6b16a4a0e6290628ba9cd62d4941cc520c4dbcd62d4941cc520c4184480418825dee6b16a4a0e68804180c28020c412ee6b16a4a0e62c4020c064020c4131b7358b525073149100830200c41314db9ac5a928398a41c40209004131486dee6b16a4a0e6290620800b9ac5a928398a418a51010083113754992202b9ac5a928398a41b2f358b52507314831062020106226e6b16a4a0e6290620bad53979121e7b565ba9909b0c70f4b26000600ff11467358b525073148314640220c5126c5829c538385877358b5250731483136f358b525073148310600220c4126f7358b52507300620c081420c4126f7358b52507314020c061420c4131762098a5d04c52177b9ac5a928398a41882002e6b16a4a0e62906294c04418a44dcd62d4941cc520c527539ac5a928398a4189b79ac5a928398a418a320100831137358b5250731483106122010620977b9ac5a92839a40106030a0083104bb9ac5a928398b200830190083104c6dcd62d4941cc5248020c0803104c536e6b16a4a0e629072008240104c521b7358b525073148314e4020106226f7358b5250731483104005084ca64844221245b9ac5a928398a41b2f358b52507314831064020106226e6b16a4a0e6290620bae4eb6f5226a4d49a93526a4d49a93526a4d48b6f89b4af03484d4742d38003803fc8529c735682d5857358b5250731483136fe9f240b5615cd62d4941cc520d979ac5a928398a4188320110620931cd62d4941cc520c4dbcd62d4941cc520c41758e72d655d4a764fea77d38219406d8239a4c000c01fc0104953ca9e4b525a02d0169a2dcd62d4941cc520c4dbcd62d4941cc520c4175bbbdc22d776bbb265776add3cb06d8239a4c000c00fc220ce6b16a4a0e6290620baf358b5250731420189c11918041889b9ac5a928398a40c003110c45204bb9ac5a928398a010604191030188bb10604d148181740c064d88a426e6b16a4a0e6290620bac1f07b36cda4e871e06b17a382898000801f8020800c4526e6b16a4a0e629061800442290612ee6b16a4a0e628041810644186022ec30114ba0c084d0618134520c9b9ac5a928398a41882eb07c1ecdb3693a12781ac5e8e0a260002007e00820022909b9ac5a928398a418a210100831137b9ac5a928398a41882002f7358b52507314831040154d6f21c6090ee6b16a4a0e62906cbcd62d4941cc520c4175e6b16a4a0e6290620c004418824dee6b16a4a0e600c4181028418824dee6b16a4a0e62804180c284188262ec41314ba098a42ee6b16a4a0e6290628ba9cd62d4941cc520c4dbcd62d4941cc520c4184480418825dee6b16a4a0e68804180c28020c412ee6b16a4a0e62c4020c064020c4131b7358b525073149100830200c41314db9ac5a928398a41c40209004131486dee6b16a4a0e6290620800b9ac5a928398a418a51010083113754992202b9ac5a928398a41b2f358b52507314831062020106226e6b16a4a0e6290620bad53979121e7b565ba9909b0c70f4b26000600ff11467358b525073148314640220c5126c5829c538385877358b5250731483136fb9ac5a928398a41882002e0823c1c0385877358b525073148365e6b16a4a0e6290620c404418824c7358b5250731483136f358b5250731483105d69aa9aa7ee61e43a3c234862834421184c000401fc0104b19acc0306057358b5250731483136f358b5250731483105d66a1350981cc0e51502c6e730f41b608e6930001003f08832c2baf52b7d4f500527097358b5250731483614227cd62d4941cc520c519008831449b9ac5a928398a418a210100831137358b5250731483145d79ac5a928398a418a210140a4188bb9ac5a928398a41882ebee6b16a4a0e60c05100c2902906289b7358b525073142020c51201062898db9ac5a928398a408062890062898a6dcd62d4941cc520c20144802898a4368148326e6b16a4a0e6290620ba9cd62d4941cc520c4db02906289b7e7bfe655a476e12929692c382898001803f84419302604738e6138272c5b9ac5a928398a4189b79ac5a928398a418830890083104bb9ac5a928398b10083019008310606dcd62d4941cc5244020c08031060536e6b16a4a0e6290710082401060521b7358b525073148314a2020106226f7358b5250731483104005ee6b16a4a0e6290620802abf5f78264844248b7358b525073148365e6b16a4a0e6290620c404020c44dcd62d4941cc520c41759cb4c244e44e3d535c2e31400d10846130003003f88a30e6b16a4a0e6290620baf358b525073148100c51280c510177358b525073148308051280a202177358b52507314831482020106226f7358b5250731483104005ee6b16a4a0e6290620802b9ac5a928398a10106289008311373b9d5f842c484916e6b16a4a0e62906cb28c1ee6b16a4a0e62906208048e6b16a4a0e6290620baf358b5250731483145d4e6b16a4a0e6290626de6b16a4a0e6290620c224020c412ef7358b52507344020c0614010620977358b525073162010603201062098db9ac5a928398a488041810062098a6dcd62d4941cc520e20104802098a436f7358b5250731483104005cd62d4941cc520c528808041889baa4c91015cd62d4941cc520d979ac5a928398a4188310100831137358b5250731483105d6a9cbc890f3dab2dd4c84d86387a5930003007f88a339ac5a928398a418a2ebcd62d4941cc520c510808041889b9ac5a928398a41882ebcd62d4941cc12906288080418a25d062898db9ac5a928398a408062890062898a6dcd62d4941cc520c20144802898a436f7358b5250731483104005cd62d4941cc520c520808041889baa4c91015cd62d4941cc520d979ac5a928398a41882ea7358b5250731483136d20c512e93f0c1f1b6f6a0b5d2f1301321e964c000c01fc220cad95b28fd1f09c13962dcd62d4941cc520c4dbcd62d4941cc520c4184480418825dcd62d4941cc58804180c80418825dcd62d4941cc5244020c0803104a5dcd62d4941cc520e2010480209485dcd62d4941cc520c528808041889bdcd62d4941cc520c410017b9ac5a928398a4188200aafd7de0992110922dcd62d4941cc520d979ac5a928398a4188310100831137358b5250731483105d69a12cd0fd0fcf2cd5cb8c50034421184c000c00fe228c897c4be0f307957a0169a2dcd62d4941cc520c4db020c512efee7db6a43521a90d2b68732270578239a4c000c007c220ce6b16a4a0e600a2181064020c44dcd62d4941cc020c417583144a1300083144bb9ac5a928398a101062890083144c6dcd62d4941cc020603144803144c536e6b16a4a0e60106180a240144c521b7b9ac5a928398041883002e6b16a4a0e600a4181064020c44dd5264880ae6b16a4a0e60106cbcd62d4941cc020c417539ac5a92839804189b60418a26369a518e0b3d06aeb79329371401e964c000c01fc220c10628937358b52507314020c083220c512699b666d97f85f0033c06070b7358b5250731483136fb9ac5a928398a41882002a8cd503d3c8a79101b6036c06d808478f7358b525073148365e6b16a4a0e6290620c404418824dee6b16a4a0e600c4181028418824dcd62d4941cc50083020c8831049b2994ca495624248b7358b5250731483136f358b5250731483105d79ac5a928398b010404191062080bb104052e820290bb9ac5a928398a418a328110628937358b5250731483145d79ac5a928398a418a210100a4188ba906289b7b9ac5a92839820146030a00a418a26dcd62d4941cc50805180c80418a2636e6b16a4a0e62902014604018a2629b7358b525073148308051200a26290da9064dcd62d4941cc520c417539ac5a928398a4189b79ac5a928398a41882ebf2ee3a95a92dbc4b4aa85e8e0a26000600fe11064b29651963284e09cb16e6b16a4a0e6290626de6b16a4a0e6290620baf358b525073163010403281062080db9ac5a928398a48c041014062080a6dcd62d4941cc520e30104a02080a436e6b16a4a0e62906294605020c44dee6b16a4a0e6290620800bdcd62d4941cc520c4100557ebef04c90884916e6b16a4a0e62906cbcd62d4941cc520c418c0a041889b9ac5a928398a418820894083104ba6f53091d51d4ff0e0cc2859c3e021184c000c00fe228ce6b16a4a0e68082029064418a24d6436435641860a80a8c16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802b1503a824c0f181dcd62d4941cc520d979ac5a928398a4188318110620937358b525073404101483220c412682a584e90ae6b16a4a0e6290626de6b16a4a0e62906208204418824dfadfadf13f13e2bdefdb24821e6108c260002007f00c21cd62d4941cc520c4175d043a0873d967b2cf659e673c012d621f20289e4c0004007c0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch3v1Checked {F : Frame R 3} (h : Rules F branch3v0Rules) : Blocked F branch3v1 :=
  certified (q := branch3v1) (w := branch3v1Data) h (by decide +kernel)

def branch3v1Rules : List Pattern := branch3v0Rules ++ [branch3v1]

def branch3v2 : Pattern := ⟨17,[(0,2),(0,3),(0,4),(1,16)]⟩
def branch3v2Data : ℕ := 0x1cd62d4941cc520c418008831049b9ac5a928398a020c418110620c0bb106052e830290bb9ac5a928398a418a320110628937358b5250731483145d79ac5a928398a418a210140a4188bb9ac5a928398a41882ebee6b16a4a0e60c05100c2902906289b7358b525073142020c51201062898db9ac5a928398a408062890062898a6dcd62d4941cc520c20144802898a4368148326e6b16a4a0e6290620ba9cd62d4941cc520c4db02906289b7e7bfe655a476e12929692c382898001803f84419302604738e6138272c5b9ac5a928398a4189b79ac5a928398a418830890083104bb9ac5a928398b10083019008310606dcd62d4941cc5244020c08031060536e6b16a4a0e6290710082401060521b7358b525073148314a2020106226f7358b5250731483104005ee6b16a4a0e6290620802abf5f78264844248b7358b525073148365e6b16a4a0e6290620c404020c44dcd62d4941cc520c41759cb4c244e44e3d535c2e31400d10846130003003f88a339ac5a928398020c0a4191062893597d97d6006182a02a305b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200ac620ea09303c6077358b525073148365e6b16a4a0e6290620c404418824dcd62d4941cc01060520c8831049a0a9613a42b9ac5a928398a4189b79ac5a928398a41882ebfc9fc9eebeebe03dc7d8a43e1a2108c260002007e008241ee6b16a4a0e6290620806a14c090019b42b9ac5a928398a41882e18a0f9ac5a928398a4188300110620937358b52507314020c083220c41817620c0a5d06052177358b525073148314640220c5126e6b16a4a0e6290628baf358b5250731483144202814831177358b5250731483105d79ac5a9283983018a202140a418a26dcd62d4941cc50808314480418a2636e6b16a4a0e62902018a24018a2629b7358b525073148308051200a26290da0520c9b9ac5a928398a41882ea7358b5250731483136c0a418a26df76f596d691db84a4a5a4b0e0a26000600fe11064bb9771ba3704e09cb16e6b16a4a0e6290626de6b16a4a0e6290620c224020c412ee6b16a4a0e62c4020c064020c4181b7358b525073149100830200c41814db9ac5a928398a41c40209004181486dcd62d4941cc520c528808041889bdcd62d4941cc520c410017b9ac5a928398a4188200aafd7de0992110922dcd62d4941cc520d979ac5a928398a4188310100831137358b5250731483105d6719309139138f54d70b8c50034421184c000c00fe228ce6b16a4a0e60083029064418a24d6556555761860a80a8c16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802b1743a824c0f181dcd62d4941cc520d979ac5a928398a4188310110620937358b525073004181483220c412682a584e90ae6b16a4a0e6290626de6b16a4a0e6290620bafeffeffb87b877e76f76010f8688423098000801f8020907b9ac5a928398a4188201a8508240066d0ae6b16a4a0e6290620b88383891514201100447077358b5250731483105c51c1f358b525073148310600220c4126e6b16a4a0e628041810644188302ec41814ba0c0a42ee6b16a4a0e6290628c804418a24dcd62d4941cc520c5175e6b16a4a0e629062884050290622ee6b16a4a0e6290620baf358b525073060314404281483144db9ac5a928398a101062890083144c6dcd62d4941cc520403144803144c536e6b16a4a0e62906100a240144c521b40a41937358b5250731483105d4e6b16a4a0e6290626d81483144dbeedeb2dad23b709494b4961c144c000c01fc220c9772ee3746e09c13962dcd62d4941cc520c4dbcd62d4941cc520c4184480418825dcd62d4941cc58804180c8041883036e6b16a4a0e6292201060401883029b7358b525073148388041200830290db9ac5a928398a418a510100831137b9ac5a928398a41882002f7358b52507314831040155fafbc1324221245b9ac5a928398a41b2f358b52507314831062020106226e6b16a4a0e6290620bace32612272271ea9ae1718a00688423098001801fc4519cd62d4941cc01060520c8831449acaacaaaec30c15015182dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c4100562e87504981e303b9ac5a928398a41b2f358b525073148310620220c4126e6b16a4a0e60083029064418824d054b09d215cd62d4941cc520c4dbcd62d4941cc520c4175fdffdff70f70efcedeec021f0d10846130001003f004120f7358b52507314831040350a104800cda15cd62d4941cc520c41710707cd62d4941cc520c418008831049b9ac5a928398a0106041910620c0bb106052e830290bb9ac5a928398a418a320110628937358b5250731483145d79ac5a928398a418a210140a4188bb9ac5a928398a41882ebee6b16a4a0e60c05100c2902906289b7358b525073142020c51201062898db9ac5a928398a408062890062898a6dcd62d4941cc520c20144802898a4368148326e6b16a4a0e6290620ba9cd62d4941cc520c4db02906289b7e7bfe655a476e12929692c382898001803f84419302604738e6138272c5b9ac5a928398a4189b79ac5a928398a418830890083104bb9ac5a928398b10083021008310606dcd62d4941cc5244020c08031060536e6b16a4a0e6290710082401060521b7358b525073148314a2020106226f7358b5250731483104005ee6b16a4a0e6290620802abf5f78264844248b7358b525073148365e6b16a4a0e6290620c404020c44dcd62d4941cc520c41759cb4c244e44e3d535c2e31400d10846130003003f88a339ac5a928398020c0a4191062893597d97d6006182a02a305b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200ac620ea09303c6077358b525073148365e6b16a4a0e6290620c404418824dcd62d4941cc01060520c8831049a0a9613a42b9ac5a928398a4189b79ac5a928398a41882ebfc9fc9eebeebe03dc7d8a43e1a2108c260002007e008241ee6b16a4a0e6290620806a16609d04e8101a1dcd62d4941cc520c41710507122228c01b382b9ac5a928398a41882e2920e2be22da0072f0ae6b16a4a0e6290620b84583

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch3v2Checked {F : Frame R 3} (h : Rules F branch3v1Rules) : Blocked F branch3v2 :=
  certified (q := branch3v2) (w := branch3v2Data) h (by decide +kernel)

def branch3v2Rules : List Pattern := branch3v1Rules ++ [branch3v2]

def branch3v3 : Pattern := ⟨17,[(0,2),(0,3),(0,5),(1,16)]⟩
def branch3v3Data : ℕ := 0x39ac5a928398a418830011483104bb10604dcd62d4941cc52004180c8620c0a5d06052177358b5250731483144202014831177358b5250731483105d79ac5a928398a180a20194062880bb9ac5a928398a408062894062880a6dcd62d4941cc520c20144a02880a436a41937358b5250731483105d79ac5a928398a418a2ea7358b5250731483136f358b525073148310611201483104dbdcd62d4941cd10083018500520c4136e6b16a4a0e62c4020c0640188262ee6b16a4a0e6292201060401882629b7358b525073148388041200826290da9064dcd62d4941cc520c4188080520c45dcd62d4941cc520c4175888eb59a2b6484724a813b18e1e964c000c01fe228ca23446624c409c13962dcd62d4941cc520c4db02906289b4203e63bfbbfb85b4930cb020550423098001801f844182906226f7358b5250731483104005ee6b16a4a0e6290620802a5e43a824c0f181dcd62d4941cc520d96906226e6b16a4a0e6290620bade3de3da9da9d9d5635540758688423098000801f80209cd62d4941cc520c418008a418825d883026e6b16a4a0e629003106043106052e830290bb9ac5a928398a418a210100a4188bb9ac5a928398a41882ebcd62d4941cc50c05100ca0418a2036e6b16a4a0e62902018a250144052ee6b16a4a0e62906100a2501440521b520c9b9ac5a928398a41882ebcd62d4941cc520c517539ac5a928398a4189b79ac5a928398a4188308900a418826dee6b16a4a0e6880418102802906209b7358b525073162010604200c413177358b525073149100830200c41314db9ac5a928398a41c40209004131486d48326e6b16a4a0e6290620c4040290622ee6b16a4a0e6290620bac4475acd15b2423925409d8c70f4b26000600ff1146511a233126204e09cb16e6b16a4a0e6290626d81483144da101f31dfddfdc19a498658102a821184c000c00fc220c14831137b9ac5a928398a41882002f7358b52507314831040152f21d4126078c0ee6b16a4a0e62906cb4831137358b5250731483105d6f1ef1ed4ed4eceab1aaa03ac34421184c000400fc0104c12b0b0066d0ae6b16a4a0e6290620b8a283e6b16a4a0e6290620c004520c412ec418137358b5250731480106032188302974181485dcd62d4941cc520c5108080520c45dcd62d4941cc520c4175e6b16a4a0e62860314405020c5101b7358b525073148100c51280c51014dbdcd62d494060520c5100100520c9bdcd62d4941c202906288100520c9b9ac5a92839820290628900a41937358b5250731483080513cd62d4941cc520e4100880520c9a88851a04c4df37cdf37cdf1c144dcd62d4941cc522ed20c9b9ac5a928398a41882ebcd62d4941cc520c517539ac5a928398a4189b79ac5a928398a4188308900a418826dee6b16a4a0e68804180c2802906209b7358b525073162010603200c413177358b525073149100830200c41314db9ac5a928398a41c40209004131486d48326e6b16a4a0e6290620c4040290622ee6b16a4a0e6290620bac4475acd15b2423925409d8c70f4b26000600ff1146511a233126204e09cb16e6b16a4a0e6290626d81483144daa4e87e74a74a5663818658102a821184c000c00fc220c14831137b9ac5a928398a41882002f7358b52507314831040157981d4126078c0ee6b16a4a0e62906cb4831137358b5250731483105d786b86b69b69b6374673ec3ac34421184c000400fc0104e6b16a4a0e6290620c004520c412ec418137358b5250731480188302188302974181485dcd62d4941cc520c5108080520c45dcd62d4941cc520c4175e6b16a4a0e62860288065020c5101b7358b525073148100c51280a202977358b525073148308051280a20290da9064dcd62d4941cc520c4175e6b16a4a0e6290628ba9cd62d4941cc520c4dbcd62d4941cc520c4184480520c4136f7358b52507344020c081401483104db9ac5a928398b100830210062098bb9ac5a928398a488041810062098a6dcd62d4941cc520e20104802098a436a41937358b5250731483106202014831177358b5250731483105d6223ad668ad9211c92a04ec6387a5930003007f88a3288d119893102704e58b7358b5250731483136c0a418a26d080f98efeefee0cd24c32c08154108c260006007e11060a41889bdcd62d4941cc520c410017b9ac5a928398a4188200a9790ea09303c6077358b525073148365a41889b9ac5a928398a41882eb78f78f6a76a767558d5501d61a2108c260002007e008269e18580336857358b5250731483105c5241e736d8c8088022383b9ac5a928398a41882e1960f9ac5a928398a418830011483104bb10604dcd62d4941cc52004180c8620c0a5d06052177358b5250731483144202014831177358b5250731483105d79ac5a928398a180a20194062880bb9ac5a928398a408062894062880a6dcd62d4941cc520c20144a02880a436a41937358b5250731483105d79ac5a928398a418a2ea7358b5250731483136f358b525073148310611201483104dbdcd62d4941cd10083018500520c4136e6b16a4a0e62c4020c0640188262ee6b16a4a0e6292201060401882629b7358b525073148388041200826290da9064dcd62d4941cc520c4188080520c45dcd62d4941cc520c4175888eb59a2b6484724a813b18e1e964c000c01fe228ca23446624c409c13962dcd62d4941cc520c4db02906289b4203e63bfbbfb85b4930cb020550423098001801f844182906226f7358b5250731483104005ee6b16a4a0e6290620802a5e43a824c0f181dcd62d4941cc520d96906226e6b16a4a0e6290620bade3de3da9da9d9d5635540758688423098000801f80209cd62d4941cc520c418008a418825d883026e6b16a4a0e629003106043106052e830290bb9ac5a928398a418a210100a4188bb9ac5a928398a41882ebcd62d4941cc50c05100ca0418a2036e6b16a4a0e62902018a250144052ee6b16a4a0e62906100a2501440521b520c9b9ac5a928398a41882ebcd62d4941cc520c517539ac5a928398a4189b79ac5a928398a4188308900a418826dee6b16a4a0e6880418102802906209b7358b525073162010604200c413177358b525073149100830200c41314db9ac5a928398a41c40209004131486d48326e6b16a4a0e6290620c4040290622ee6b16a4a0e6290620bac4475acd15b2423925409d8c70f4b26000600ff1146511a233126204e09cb16e6b16a4a0e6290626d81483144da101f31dfddfdc19a498658102a821184c000c00fc220c14831137b9ac5a928398a41882002f7358b52507314831040152f21d4126078c0ee6b16a4a0e62906cb4831137358b5250731483105d6f1ef1ed4ed4eceab1aaa03ac34421184c000400fc0104c12b0b0066d0ae6b16a4a0e6290620b8a283e6b16a4a0e6290620c004520c412ec418137358b5250731480106032188302974181485dcd62d4941cc520c5108080520c45dcd62d4941cc520c4175e6b16a4a0e62860288065018a202ee6b16a4a0e62902018a25018a2029b7358b525073148308051280a20290da9064dcd62d4941cc520c4175e6b16a4a0e6290628ba9cd62d4941cc520c4dbcd62d4941cc520c4184480520c4136f7358b52507344020c061401483104db9ac5a928398b100830190062098bb9ac5a928398a488041810062098a6dcd62d4941cc520e20104802098a436a41937358b5250731483106202014831177358b5250731483105d6223ad668ad9211c92a04ec6387a5930003007f88a3288d119893102704e58b7358b5250731483136c0a418a26d080f98efeefee16d24c32c08154108c260006007e11060a41889bdcd62d4941cc520c410017b9ac5a928398a4188200a9790ea09303c6077358b525073148365a41889b9ac5a928398a41882eb78f78f6a76a767558d5501d61a2108c260002007e00827358b5250731483105d79ac5a928398b020c41011062080bb104052e820290bb9ac5a928398a418a328110628937358b5250731483145d79ac5a928398a418a210100a4188ba906289b7b9ac5a92839820146030a00a418a26dcd62d4941cc50805180ca0418a2636e6b16a4a0e62902014604018a2629b7358b525073148308051200a26290da9064dcd62d4941cc520c417539ac5a928398a4189b79ac5a928398a41882ebf2ee3a95a92dbc4b4aa85e8e0a26000600fe11064b29651963284e09cb16e6b16a4a0e6290626de6b16a4a0e6290620baf358b525073163010403281062080db9ac5a928398a48c041014062080a6dcd62d4941cc520e30104a02080a436e6b16a4a0e62906294605020c44dee6b16a4a0e6290620800bdcd62d4941cc520c4100557ebef04c90884916e6b16a4a0e62906cbcd62d4941cc520c418c0a041889b9ac5a928398a418820894083104ba6f53091d51d4ff0e0cc2859c3e021184c000c00fe228ce6b16a4a0e68082029064418a24d6436435641860a80a8c16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802b1503a824c0f181dcd62d4941cc520d979ac5a928398a4188318110620937358b525073404101483220c412682a584e90ae6b16a4a0e6290626de6b16a4a0e62906208204418824dfadfadf13f13e2bdefdb24821e6108c260002007f00c270d20760336857358b5250731483105c3141eaaee6ab9aa022383b9ac5a928398a41882e20a0f4f2b5ed0072f0ae6b16a4a0e6290620b88383

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch3v3Checked {F : Frame R 3} (h : Rules F branch3v2Rules) : Blocked F branch3v3 :=
  certified (q := branch3v3) (w := branch3v3Data) h (by decide +kernel)

def branch3v3Rules : List Pattern := branch3v2Rules ++ [branch3v3]

def branch3v4 : Pattern := ⟨17,[(0,2),(0,4),(0,5),(1,16)]⟩
def branch3v4Data : ℕ := 0x39ac5a928398a418830011483104ba0c41817418149b9ac5a928398a418041810830290bb9ac5a928398a418a210100a4188bb9ac5a928398a41882ebcd62d4941cc508083144a0314405dcd62d4941cc520602880a031440536e6b16a4a0e62906100a2501440521b520c9b9ac5a928398a41882ebcd62d4941cc520c517539ac5a928398a4189b79ac5a928398a4188308900a418826dee6b16a4a0e68804180c2802906209b7358b525073162010603201062098db9ac5a928398a488041810041314bb9ac5a928398a41c40209004131486d48326e6b16a4a0e6290620c4040290622ee6b16a4a0e6290620bac4475acd15b23d3925409d8c70f4b26000600ff1146511a233126204e09cb16e6b16a4a0e6290626d81483144da101f31dfddfdc2da498658102a821184c000c00fc220c14831137b9ac5a928398a41882002f7358b52507314831040152f21d4126078c0ee6b16a4a0e62906cb4831137358b5250731483105d6f22f22d52d52cd6c72aa03ac34421184c000400fc0104e6b16a4a0e6290620c004520c412e8310605d060526e6b16a4a0e6290601060420c0a42ee6b16a4a0e629062884040290622ee6b16a4a0e6290620baf358b525073142020c51281062880db9ac5a928398a40c051014051014bb9ac5a928398a41840289405101486d48326e6b16a4a0e6290620baf358b5250731483145d4e6b16a4a0e6290626de6b16a4a0e6290620c22402906209b7b9ac5a92839a20106040a00a418826dcd62d4941cc5880418108041882636e6b16a4a0e629220106040104c52ee6b16a4a0e629071008240104c521b520c9b9ac5a928398a4188310100a4188bb9ac5a928398a41882eb111d6b3456c8f4e495027631c3d2c98001803fc451944688cc4988138272c5b9ac5a928398a4189b60520c51368407cc77f77f7066926196040aa0846130003003f08830520c44dee6b16a4a0e6290620800bdcd62d4941cc520c410054bc87504981e303b9ac5a928398a41b2d20c44dcd62d4941cc520c4175bc8bc8b54b54b35b1caa80eb0d10846130001003f0041304ec2d019b42b9ac5a928398a41882e28a0f9ac5a928398a418830011483104ba0c41817418149b9ac5a928398a418041810830290bb9ac5a928398a418a210100a4188bb9ac5a928398a41882ebcd62d4941cc508083144a0418a2036e6b16a4a0e62903018a25018a2029b7b9ac5a9280c0a418a200200a41937b9ac5a9283840520c510200a41937b9ac5a9283982020c510a00a41937358b5250731483080513cd62d4941cc520e4100880520c9a8d865a54c4df37cdf37cdf1c144dcd62d4941cc522ed20c9b9ac5a928398a41882ebcd62d4941cc520c517539ac5a928398a4189b79ac5a928398a4188308900a418826dee6b16a4a0e68804180c2802906209b7358b525073162010603201062098db9ac5a928398a488041810041314bb9ac5a928398a41c40209004131486d48326e6b16a4a0e6290620c4040290622ee6b16a4a0e6290620bac4475acd15b23d3925409d8c70f4b26000600ff1146511a233126204e09cb16e6b16a4a0e6290626d81483144daa6289275e75e57a3958658102a821184c000c00fc220c14831137b9ac5a928398a41882002f7358b52507314831040157a21d4126078c0ee6b16a4a0e62906cb4831137358b5250731483105d78838836b36b36375d34003ac34421184c000400fc0104e6b16a4a0e6290620c004520c412e8310605d060526e6b16a4a0e6290601060420c0a42ee6b16a4a0e629062884040290622ee6b16a4a0e6290620baf358b525073142020c51281062880db9ac5a928398a40c051014051014bb9ac5a928398a41840289405101486d48326e6b16a4a0e6290620baf358b5250731483145d4e6b16a4a0e6290626de6b16a4a0e6290620c22402906209b7b9ac5a92839a20106040a00a418826dcd62d4941cc5880418108041882636e6b16a4a0e629220106040104c52ee6b16a4a0e629071008240104c521b520c9b9ac5a928398a4188310100a4188bb9ac5a928398a41882eb111d6b3456c8f4e495027631c3d2c98001803fc451944688cc4988138272c5b9ac5a928398a4189b60520c51368407cc77f77f7066926196040aa0846130003003f08830520c44dee6b16a4a0e6290620800bdcd62d4941cc520c410054bc87504981e303b9ac5a928398a41b2d20c44dcd62d4941cc520c4175bc8bc8b54b54b35b1caa80eb0d10846130001003f004134fec2d019b42b9ac5a928398a41882e2920f3a46c800440111c1dcd62d4941cc520c4170cb07cd62d4941cc520c418008a418825d0620c0ba0c0a4dcd62d4941cc520c020c084181485dcd62d4941cc520c5108080520c45dcd62d4941cc520c4175e6b16a4a0e62840418a25018a202ee6b16a4a0e62903014405018a2029b7358b525073148308051280a20290da9064dcd62d4941cc520c4175e6b16a4a0e6290628ba9cd62d4941cc520c4dbcd62d4941cc520c4184480520c4136f7358b52507344020c061401483104db9ac5a928398b100830190083104c6dcd62d4941cc5244020c0802098a5dcd62d4941cc520e20104802098a436a41937358b5250731483106202014831177358b5250731483105d6223ad668ad91e9c92a04ec6387a5930003007f88a3288d119893102704e58b7358b5250731483136c0a418a26d080f98efeefee16d24c32c08154108c260006007e11060a41889bdcd62d4941cc520c410017b9ac5a928398a4188200a9790ea09303c6077358b525073148365a41889b9ac5a928398a41882eb7917916a96a966b6395501d61a2108c260002007e00827358b5250731483106002290620974188302e8302937358b5250731483008302106052177358b5250731483144202014831177358b5250731483105d79ac5a928398a10106289408314406dcd62d4941cc520602880a02880a5dcd62d4941cc520c20144a02880a436a41937358b5250731483105d79ac5a928398a418a2ea7358b5250731483136f358b525073148310611201483104dbdcd62d4941cd10083020500520c4136e6b16a4a0e62c4020c084020c4131b7358b5250731491008302008262977358b525073148388041200826290da9064dcd62d4941cc520c4188080520c45dcd62d4941cc520c4175888eb59a2b647a724a813b18e1e964c000c01fe228ca23446624c409c13962dcd62d4941cc520c4db02906289b4203e63bfbbfb8334930cb020550423098001801f844182906226f7358b5250731483104005ee6b16a4a0e6290620802a5e43a824c0f181dcd62d4941cc520d96906226e6b16a4a0e6290620bade45e45aa5aa59ad8e5540758688423098000801f8020982761680cda15cd62d4941cc520c41714507cd62d4941cc520c418008a418825d0620c0ba0c0a4dcd62d4941cc520c020c084181485dcd62d4941cc520c5108080520c45dcd62d4941cc520c4175e6b16a4a0e62840418a25018a202ee6b16a4a0e62903014405018a2029b7358b525073148308051280a20290da9064dcd62d4941cc520c4175e6b16a4a0e6290628ba9cd62d4941cc520c4dbcd62d4941cc520c4184480520c4136f7358b52507344020c061401483104db9ac5a928398b100830190083104c6dcd62d4941cc5244020c0802098a5dcd62d4941cc520e20104802098a436a41937358b5250731483106202014831177358b5250731483105d6223ad668ad91e9c92a04ec6387a5930003007f88a3288d119893102704e58b7358b5250731483136c0a418a26d080f98efeefee16d24c32c08154108c260006007e11060a41889bdcd62d4941cc520c410017b9ac5a928398a4188200a9790ea09303c6077358b525073148365a41889b9ac5a928398a41882eb7917916a96a966b6395501d61a2108c260002007e00827358b5250731483105d79ac5a928398b010404191062080bb104052e820290bb9ac5a928398a418a328110628937358b5250731483145d79ac5a928398a418a210100a4188ba906289b7b9ac5a92839820146030a00a418a26dcd62d4941cc50805180c80418a2636e6b16a4a0e62902014605018a2629b7358b525073148308051200a26290da9064dcd62d4941cc520c417539ac5a928398a4189b79ac5a928398a41882ebf2ee3a95a92dbc4b4aa85e8e0a26000600fe11064b29651963284e09cb16e6b16a4a0e6290626de6b16a4a0e6290620baf358b525073163010404281062080db9ac5a928398a48c041014062080a6dcd62d4941cc520e30104a02080a436e6b16a4a0e62906294605020c44dee6b16a4a0e6290620800bdcd62d4941cc520c4100557ebef04c90884916e6b16a4a0e62906cbcd62d4941cc520c418c0a041889b9ac5a928398a418820894083104ba6f53091d51d4ff0e0cc2859c3e021184c000c00fe228ce6b16a4a0e68082029064418a24d6436435641860a80a8c16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802b1503a824c0f181dcd62d4941cc520d979ac5a928398a4188318110620937358b525073404101483220c412682a584e90ae6b16a4a0e6290626de6b16a4a0e62906208204418824dfadfadf13f13e2bdefdb24821e6108c260002007f00c270d60760336857358b5250731483105c3141eab4e6b39ac022383b9ac5a928398a41882e20a0f4f8b5f00072f0ae6b16a4a0e6290620b88383

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch3v4Checked {F : Frame R 3} (h : Rules F branch3v3Rules) : Blocked F branch3v4 :=
  certified (q := branch3v4) (w := branch3v4Data) h (by decide +kernel)

def branch3v4Rules : List Pattern := branch3v3Rules ++ [branch3v4]

def branch3v5Data : ℕ := 0x41ee6b16a4a0e629062080aa0f7358b5250731483104065bd024880ae6b16a4a0e6290620b8a20383dcd62d4941cc520c4101541ee6b16a4a0e6290620808b7a0491015cd62d4941cc520c4170c407552deb7868a0ee6b16a4a0e6290620b88203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch3v5Checked {F : Frame R 3} (h : Rules F branch3v4Rules) : Blocked F local3 :=
  certified (q := local3) (w := branch3v5Data) h (by decide +kernel)

theorem step3 {F : Frame R 3} (r0 : Rules F prior2) : Blocked F local3 := by
  have r1 : Rules F branch3v0Rules := r0.expand (branch3v0Checked r0)
  have r2 : Rules F branch3v1Rules := r1.expand (branch3v1Checked r1)
  have r3 : Rules F branch3v2Rules := r2.expand (branch3v2Checked r2)
  have r4 : Rules F branch3v3Rules := r3.expand (branch3v3Checked r3)
  have r5 : Rules F branch3v4Rules := r4.expand (branch3v4Checked r4)
  exact branch3v5Checked r5

def prior3 : List Pattern := prior2 ++ [local3]

def local4 : Pattern := ⟨16,[(0,2),(1,6)]⟩
def branch4v0Data : ℕ := 0xa4188250180a418825d882626c41314a0200c41314ba098a42ef7358b525073148310400517b9ac5a928398a418a001239ac5a928398a4189b79ac5a92839a00290620900a418826d88262c0a00188262ee6b16a4a0e6292001882401882629b7358b525073148380041200826290da9064d07b9ac5a928398a4188201200a4188bb9ac5a928398a41882ebd475180d1121b94a8a785e8e0a26000200ff01420a41889a3dc2405ab0ae6b16a4a0e62906cb4831137358b5250731483105d72b60bbe56a2c50cb16219163c000001fc0104a4188250180a418825d062098ba098a4d04c5214030104c52177b9ac5a928398a418820028bdcd62d4941cc520c500091cd62d4941cc520c4dbcd62d4941cd00148310480520c4136e6b16a4a0e62c00418824020c4131b41314b0200041314bb9ac5a928398a41c00209004131486d4832683dcd62d4941cc520c4100900520c45dcd62d4941cc520c4175ea3a8c068883dca5453c2f4705130001007f80a10520c44d1ee1202d5857358b525073148365a41889b9ac5a928398a41882eb95f065edba9628658b10c8b1e000000fe00826a0b5c818302b9ac5a928398a41882e2880e906209406029062097620989b104c5280803104c52e826290bbdcd62d4941cc520c4100145ee6b16a4a0e62906280048e6b16a4a0e6290626de6b16a4a0e6800a41882402906209b62098b0280062098bb9ac5a928398a480062090062098a6dcd62d4941cc520e00104802098a436a419341ee6b16a4a0e629062080480290622ee6b16a4a0e6290620baf51d460344486e52a29e17a382898000803fc050829062268f709016ac2b9ac5a928398a41b2d20c44dcd62d4941cc520c4175cad82ef95a8b1432c5886458f0000007f004120c412683104c5014083104c5d88262974131485dee6b16a4a0e6290620800b9ac5a928398a418a1101106281345ee6b16a4a0e62906280048e6b16a4a0e6010626d83104b0300083104bb9ac5a928398b001062090083104c6dcd62d4941cc524003104803104c536e6b16a4a0e629070008240104c521b7358b52507314831460020106226f7358b5250731483104005e506585880ee6b16a4a0e60106cb07b9ac5a928398a4188201200831137358b5250731483105d667ccf850f89b4af04ee5046387a5930001007f80a12ced2e05ab0ae6b16a4a0e6010626dcd584c16ac2b9ac5a928398041b2c1ee6b16a4a0e62906208048e6b16a4a0e6010626de6b16a4a0e6290620bac57c4ac254164070b005c8363078000003f9820820c412683104c5014083104c5d88262974131485dee6b16a4a0e6290620800b9ac5a928398a418a1101106281345ee6b16a4a0e62906280048e6b16a4a0e6290626d83104b0300083104bb9ac5a928398b001062090083104c6dcd62d4941cc524003104803104c536e6b16a4a0e629070008240104c521b7358b52507314831460020106226f7358b5250731483104005e506585880ee6b16a4a0e62906cb07b9ac5a928398a4188201200831137358b5250731483105d667ccf850f89b4af04ee5046387a5930001007f80a12ced2e05ab0ae6b16a4a0e6290626dcd584c16ac2b9ac5a928398a41b2c1ee6b16a4a0e62906208048e6b16a4a0e6290626de6b16a4a0e6290620bac66d13a85241a20582d00c103a3478000003f8020988890000cda15cd62d4941cc520c4170c407363b252c948088e0ee6b16a4a0e6290620b88203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch4v0Checked {F : Frame R 3} (h : Rules F prior3) : Blocked F local4 :=
  certified (q := local4) (w := branch4v0Data) h (by decide +kernel)

theorem step4 {F : Frame R 3} (r0 : Rules F prior3) : Blocked F local4 := by
  exact branch4v0Checked r0

def prior4 : List Pattern := prior3 ++ [local4]

/- Compare paths sharing all but the last two steps. -/
def local5 : Pattern := ⟨17,[(0,2),(2,16),(16,0)]⟩
def branch5v0 : Pattern := ⟨17,[(0,2),(0,3),(0,4),(2,16),(16,0)]⟩
def branch5v0Data : ℕ := 0x7b9ac5a928398a4188201af7358b525073148310403517b9ac5a928398a418a0012f7358b5250731483140035b0f64880ae6b16a4a0e6290626de6b16a4a0e62c00209064020c412ee6b16a4a0e629200188240188252ee6b16a4a0e629070008240104a42ee6b16a4a0e6290628c004020c44dee6b16a4a0e6290620800bdcd62d4941cc520c41005535bc8718243b9ac5a928398a41b2c1ee6b16a4a0e62906208048020c44dcd62d4941cc520c4175a9f53e1742e774d196914118e1e964c000400fe02848bdcd62d4941cc520c500097b9ac5a928398a418a001ad87b244057358b5250731483136f358b525073160020c412010620977358b525073149000823200c412977358b5250731483800412008252177358b52507314831460020106226f7358b5250731483104005ee6b16a4a0e6290620802a9ade438c121dcd62d4941cc520d960f7358b52507314831040240106226e6b16a4a0e6290620bad4fa9f0ba173ba68cb48a08c70f4b260002007f014245ee6b16a4a0e6290620804a0f7358b5250731483104025917917869868d662642641aa0f0c22e6b16a4a0e629062694017ee6b16a4a0e6290620806a2f7358b5250731483140025ee6b16a4a0e6290628006b61ec91015cd62d4941cc520c4dbcd62d4941cc58008310480418825dcd62d4941cc52400208c803104a5dcd62d4941cc520e0010480209485dcd62d4941cc520c518008041889bdcd62d4941cc520c410017b9ac5a928398a4188200aa6b790e304877358b52507314836583dcd62d4941cc520c410090041889b9ac5a928398a41882eb53ea7c2e85cee9a32d228231c3d2c98000801fc050917b9ac5a928398a418a0012f7358b52507314831400357b9ac5a928398a418a001200831137358b525073142020c5020106281762814ba81485dcd62d4941cc520c510808041889bdcd62d4941cc520c410017b9ac5a928398a4188200aa6b790e304877358b5250731483658bdcd62d4941cc520c410097b9ac5a928398a4188201ad87b244057358b5250731483136c18a04d18a313ec7d8de1afb4636a2503d2c98000801f8441965acb596a73388272c5b9ac5a928398a4189b79ac5a928398a4800411900620937358b52507314838004120082426f7358b52507314831040151ee6b16a4a0e62c00208c48020c44dcd62d4941cc520c518008041889bdcd62d4941cc520c410017a7251a8d2ad56ab2a247b9ac5a928398a41b2c1ee6b16a4a0e62906208048020c44d7b9ac5a928398a418a001200a4188bb9ac5a928398a101062811062800bb140052ef7358b52507080a418a0040148326f7358b525073040418a0140148326e6b16a4a0e62907108044029064d7b9ac5a928398a418a001200a4188ba9064d483414270014834177358b525073040520c5020148341cdb9ac5a928398a10106281008341cc6da0e629b7358b5250731483884022014832639ac5a928080a45da419345ee6b16a4a0e62906208048e6b16a4a0e6290626d831409a1ebc2784f09e13c2784f09e13ad6cebb93aa5735064c760d25a3000101ff40830029064d89ad953e99e10d625cd62d4941cc522ed20c9a2f7358b5250731483104025ee6b16a4a0e6290620806b61ec91015cd62d4941cc520c4db0628134a34a3465c65c2bc1c8ea0df84f0423098000801f844187358b5250731483105d67733b96ed3769bb4d6b67e2b3d4aa08e6930001001f80a122f7358b525073148310402507b9ac5a928398a41882012d78ea6aa3212e06881d00e807468f7358b5250731483134600b8bdcd62d4941cc520c4100941ee6b16a4a0e6290620804a9c7a71e9707235c8d0510144039c08a7117358b5250731483134800b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch5v0Checked {F : Frame R 3} (h : Rules F prior4) : Blocked F branch5v0 :=
  certified (q := branch5v0) (w := branch5v0Data) h (by decide +kernel)

def branch5v0Rules : List Pattern := prior4 ++ [branch5v0]

def branch5v1Data : ℕ := 0x1ee6b16a4a0e6290620806bdcd62d4941cc520c4100d45ee6b16a4a0e6290628004bdcd62d4941cc520c5000d6c3d92202b9ac5a928398a4189b79ac5a928398b0008241900620937358b525073149000c41200c412977358b525073148380041200825217520c9a0f7358b5250731483104024014831177358b5250731483105d7c9f26a8aa239715514f0bd1c144c000400fe0284bdcd62d4941cc520c5000900520c45d8a0026e6b16a4a0e62902018a043140052ef7358b52507080a418a0040148326e6b16a4a0e6080a418a04029064dcd62d4941cc520e2100880520c9af7358b525073148314002401483117520c9bdcd62d4941c2520c5000500520d05dcd62d4941cc10148314080520d0736d073177358b525073148100c50200d07314db9ac5a928398a41c4201100a41931cd62d494040522ed20c9a2f7358b52507314831040247358b5250731483136d20c502e8e0fd5fabf57eafd5fabf57eaf81b3aee5aa970d69981e234968c000407fd020c00a4193654bc15c6810435897358b525073148bb483268bdcd62d4941cc520c410097b9ac5a928398a4188201ad87b244057358b5250731483136d20c502e9749748f98f98e086c1d91c40a30846130001003f088322f7358b525073148310402507b9ac5a928398a41882012f2af2aed3ed3ad81321320d50786117358b5250731483134a00bf7358b525073148310403517b9ac5a928398a418a0012f7358b5250731483140035b0f64880ae6b16a4a0e6290626de6b16a4a0e62c00209064018824dcd62d4941cc524003104803104a5dcd62d4941cc520e0010480209485d4832683dcd62d4941cc520c4100900520c45dcd62d4941cc520c4175f27c9aa2a88e5c55453c2f4705130001003f80a12f7358b5250731483140024014831177358b525073142418a00220c5001762800a5dee6b16a4a0e10148314008029064dcd62d4941cc10148314080520c9b9ac5a928398a41c4201100a41935ee6b16a4a0e629062800480290622ea4193520d0509c00520d05dcd62d4941cc10148314080520d0736e6b16a4a0e6284831400401a0e62ed07314db9ac5a928398a41c4201100a41931cd62d494040522ed20c9a2f7358b52507314831040247358b5250731483136c18a04d0e1debbd77aef5debbd77aef5d43625d29d52b9a83263b0692d1800080ffa04180148326c396a29ccca086b12e6b16a4a0e6291769064d17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626d831409a4f24f23063061360bc7506fc27821184c000400fc220c8bdcd62d4941cc520c4100941ee6b16a4a0e6290620804bbcbbcba6ea82a804c84c83541e1845cd62d4941cc520c4d2002e2f7358b525073148310402507b9ac5a928398a4188201281660024200136036407c01f007c70f7358b5250731483134600b83dcd62d4941cc520c410114288049806ce0ae6b16a4a0e6290620b86203f7358b5250731483104035ee6b16a4a0e6290620806a2f7358b5250731483140025ee6b16a4a0e6290628006b61ec91015cd62d4941cc520c4dbcd62d4941cc58004120c80418825d17b9ac5a928398a418a0012e6b16a4a0e62920310406f7358b5250731483140025ee6b16a4a0e6290628006b554da6bedf6a225a46b9ac5a928398a4189a50418020949b9ac5a928398a41c002090041290ba9064d07b9ac5a928398a4188201200a4188bb9ac5a928398a41882eb60ec1c628c4fb8e795b28c31c3d2c98000801fc050917b9ac5a928398a418a0012f7358b5250731483140035b0f64880ae6b16a4a0e6290626de6b16a4a0e62c00418824020c412ee6b16a4a0e629200104640104a4dcd62d4941cc520e0010480209485d4832683dcd62d4941cc520c4100900520c45dcd62d4941cc520c4175f27c9aa2a88d1c55453c2f4705130001003f80a122f7358b525073148310402507b9ac5a928398a41882012b39b39ae2ae252d1321320d50786117358b5250731483134a00bf7358b525073148310403517b9ac5a928398a418a0012f7358b5250731483140035b0f64880ae6b16a4a0e6290626de6b16a4a0e62c00418824020c412ee6b16a4a0e629200104640104a4dcd62d4941cc520e0010480209485d4832683dcd62d4941cc520c4100900520c45dcd62d4941cc520c4175f27c9aa2a88d1c55453c2f4705130001003f80a12f7358b5250731483140024014831177358b525073142020c50220c5001762800a5dee6b16a4a0e10148314008029064dee6b16a4a0e60808314028029064dcd62d4941cc520e2100880520c9af7358b525073148314002401483117520c9a9068284e00290682ee6b16a4a0e6080a418a0402906839b7358b525073142020c50201068398db140052ee6b16a4a0e62907108044029064c7358b525010148bb483268bdcd62d4941cc520c410091cd62d4941cc520c4db06281343d784f09e13c2784f09e13c275ad9d772754ae6a0c98ec1a4b46000203fe810600520c9b135b2a7d33c21ac4b9ac5a928398a45da419345ee6b16a4a0e6290620804bdcd62d4941cc520c4100d6c3d92202b9ac5a928398a4189b60c50269469468cb8cb8578391d41bf09e0846130001003f088322f7358b525073148310402507b9ac5a928398a41882012ef0e99a9e1260c906c06c06c60f7358b5250731483134600b8bdcd62d4941cc520c4100941ee6b16a4a0e6290620804b8d7c6be0a420e10613b09d8378102d22e6b16a4a0e62906269001707b9ac5a928398a41882022eb0027413a0406877358b5250731483105c4101ff28ef9806ce0ae6b16a4a0e6290620b8a203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch5v1Checked {F : Frame R 3} (h : Rules F branch5v0Rules) : Blocked F local5 :=
  certified (q := local5) (w := branch5v1Data) h (by decide +kernel)

theorem step5 {F : Frame R 3} (r0 : Rules F prior4) : Blocked F local5 := by
  have r1 : Rules F branch5v0Rules := r0.expand (branch5v0Checked r0)
  exact branch5v1Checked r1

def prior5 : List Pattern := prior4 ++ [local5]

def local6 : Pattern := ⟨18,[(0,2),(2,16),(16,17)]⟩
def branch6v0 : Pattern := ⟨18,[(0,2),(0,3),(0,4),(2,16),(16,17),(17,2),(17,3),(17,4)]⟩
def branch6v0Data : ℕ := 0x39ac5a928398a418a1101106281349ee6b16a4a0e6290628444a0f7358b5250731483104045ee6b16a4a0e6290628446b9ac5a928398a01422419106281370b8565842c484916e6b16a4a0e6290626dc50893508909b9ac5a928398a418a530110629137358b525073148314a60220c522693dcd62d4941cc520c41011784092202b9ac5a92839804189b79ac5a928398a418a110110628134dee6b16a4a0e6010628444a0f7358b5250731483104045bd024880ae6b16a4a0e6010626d831489b9ac5a928398a014224191062918bb148c52ea46290ba6f7358b5250731483104045cd62d4941cc520c53a0088314c9a1d0e872c5624248b7358b5250730083136fb9ac5a9283980418a1102f826532422110922dcd62d4941cc020d966f7358b52507314831040247358b5250730083136f358b5250731483105d7d4e70c0336a6d4da9b536a6d4da9b536a6d4c08990ba081dc26a3a169c001c01fcc10410629137358b525073140284483220c522693dcd62d4941cc520c410114bdc8608a052824304b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200ae6b16a4a0e62906284424020c502ee6b16a4a0e62906280404020c44dcd62d4941cc50805088c8041889b9ac5a928398a408050890062844bb9ac5a928398a418402810050890bb9ac5a928398a418a410100831137b9ac5a928398a41882002f7358b52507314831040155fafbc1324221245b9ac5a928398a41b2c9ee6b16a4a0e6290620804bdcd62d4941cc520c4100d787849c99e1e205b9ac5a928398a4189b79ac5a928398a41882eb776b4cfa9f522e0bba340031c3d2c98001801f844190db86d9c5cd8066902d345b9ac5a928398a41b2c9ee6b16a4a0e6290620804bdcd62d4941cc520c4100d7358b525073140284483220c4126b2d9611085890922dcd62d4941cc520c4dbcd62d4941cc520c507593dcd62d4941cc520c508897b9ac5a928398a418a111af0f093933c3c40b7358b5250731483136f358b525073161110403289062080db9ac5a928398a484441014462080a6dcd62d4941cc520e11104a22080a436e6b16a4a0e62906294225120c44dee6b16a4a0e6290620800bdcd62d4941cc520c4100557ebef04c90884916e6b16a4a0e62906cb07b9ac5a928398a4188201244831137358b5250731483104102890620975fcb5f1da3b3fd708c2cb40ee0f4b260006007f01421cd62d4941cc520c4175e427057415a0ad0567c73b08b93858239a4c000c007c0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch6v0Checked {F : Frame R 3} (h : Rules F prior5) : Blocked F branch6v0 :=
  certified (q := branch6v0) (w := branch6v0Data) h (by decide +kernel)

def branch6v0Rules : List Pattern := prior5 ++ [branch6v0]

def branch6v1 : Pattern := ⟨18,[(0,2),(0,3),(0,4),(2,16),(16,17)]⟩
def branch6v1Data : ℕ := 0x7358b525073148314220220c502693dcd62d4941cc520c5088941ee6b16a4a0e6290620808bdcd62d4941cc520c5088d54ea6f64c90884916e6b16a4a0e6290626de6b16a4a0e62808314224418a112ec50894ba844a42e93dcd62d4941cc520c410117358b525073148314a60220c5226e6b16a4a0e600a1129064418a44d6b8727c6090ee6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802aaaaa8f627c4812142dcd62d4941cc520d964f7358b5250731483104025ee6b16a4a0e6290620806bc3c24e4cf0f102dcd62d4941cc520c4dbcd62d4941cc520c4175f53ceacf59ea554327720018e1e964c000c00fc01048c1ee6b16a4a0e629062080aa1b42480c1815cd62d4941cc520c5070c517cd62d4941cc520c508808831409a4f7358b525073148314222507b9ac5a928398a41882022f7358b525073148314223553a9bd9324221245b9ac5a928398a4189b79ac5a928398a014224191062844bb142252ea11290ba4f7358b5250731483104045cd62d4941cc520c529808831489b9ac5a92839802844a41910629135ae1c9f18243b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200aaaaaa3d89f1204850b7358b52507314836593dcd62d4941cc520c410097b9ac5a928398a4188201af0f093933c3c40b7358b5250731483136f358b5250731483105d7d4f3ab3d67a9550c9dc8006387a5930003003f00412307b9ac5a928398a4188202a87909e09e03c6077358b5250731483141c4145c74d2120336857358b5250731483141c5145f358b525073148314220220c5026e6b16a4a0e62906284804418a04d07b9ac5a928398a41882022e6b16a4a0e600a1129064418a04d7dbec39624221245b9ac5a928398a4189b79ac5a928398a014224191062844bb142252ea11290ba4f7358b5250731483104045cd62d4941cc520c529808831489b9ac5a92839802844a41910629135ae1c9f18243b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200aaaaaa3d89f1204850b7358b52507314836593dcd62d4941cc520c410097b9ac5a928398a4188201af0f093933c3c40b7358b5250731483136f358b5250731483105d7e9f64b3d67a9550c9dc8006387a5930003003f00412307b9ac5a928398a4188202a8970920306057358b5250731483141c41c5f358b525073148314220220c502693dcd62d4941cc520c5088941ee6b16a4a0e6290620808bdcd62d4941cc520c5088d54ea6f64c90884916e6b16a4a0e6290626de6b16a4a0e62805089064418a112ec50894ba844a42e93dcd62d4941cc520c410117358b525073148314a60220c5226e6b16a4a0e600a1129064418a44d6b8727c6090ee6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802aaaaa8f627c4812142dcd62d4941cc520d964f7358b5250731483104025ee6b16a4a0e6290620806bc3c24e4cf0f102dcd62d4941cc520c4dbcd62d4941cc520c4175f53ceacf59ea554327720018e1e964c000c00fc01048c1ee6b16a4a0e629062080aa1e42782780f181dcd62d4941cc520c507105171fd48480cda15cd62d4941cc520c50714917267253c0220088e0ee6b16a4a0e629062838658b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch6v1Checked {F : Frame R 3} (h : Rules F branch6v0Rules) : Blocked F branch6v1 :=
  certified (q := branch6v1) (w := branch6v1Data) h (by decide +kernel)

def branch6v1Rules : List Pattern := branch6v0Rules ++ [branch6v1]

def branch6v2 : Pattern := ⟨18,[(0,2),(0,3),(0,5),(2,16),(16,17)]⟩
def branch6v2Data : ℕ := 0x1cd62d4941cc520c508808a418a05d07b9ac5a928398a418820221483113628449b9ac5a928398a400a11190c50894ba844a42e93dcd62d4941cc520c410110a41889bdcd62d4941cc520c410017b9ac5a928398a4188200ab55a9e0992110922dcd62d4941cc520d96906226e6b16a4a0e6290620bac28768ce99d32155aa3c708c70f4b260006007e00821cd62d4941cc520c50714717cd62d4941cc520c508808a418a05d07b9ac5a928398a418820221483113628449b9ac5a928398a400a11190c50894ba844a42e93dcd62d4941cc520c410110a41889bdcd62d4941cc520c410017b9ac5a928398a4188200ab55a9e0992110922dcd62d4941cc520d96906226e6b16a4a0e6290620bac28768ce99d32155aa3c708c70f4b260006007e00827358b52507314831422022906281741ee6b16a4a0e62906208088520c44d8a1126e6b16a4a0e629003142243142252ea11290ba4f7358b52507314831040442906226f7358b5250731483104005ee6b16a4a0e6290620802ad56a78264844248b7358b525073148365a41889b9ac5a928398a41882eb0a1da33a674c8556a8f1c231c3d2c98001801f802091c8914060c0ae6b16a4a0e629062838a48be299710306057358b5250731483141c22c5f358b52507314831422022906281741ee6b16a4a0e62906208088520c44d8a1126e6b16a4a0e629002844643142252ea11290ba4f7358b52507314831040442906226f7358b5250731483104005ee6b16a4a0e6290620802ad56a78264844248b7358b525073148365a41889b9ac5a928398a41882eb0a1da33a674c8556a8f1c231c3d2c98001801f802087358b5250731483141c51c5f358b52507314831422022906281741ee6b16a4a0e62906208088520c44d8a1126e6b16a4a0e629002844643142252ea11290ba4f7358b52507314831040442906226f7358b5250731483104005ee6b16a4a0e6290620802ad56a78264844248b7358b525073148365a41889b9ac5a928398a41882eb0a1da33a674c8556a8f1c231c3d2c98001801f80209cd62d4941cc520c507593dcd62d4941cc520c508897b9ac5a928398a418a111af0f093933c3c40b7358b5250731483136f358b525073161110403289062080db9ac5a928398a484441014462080a6dcd62d4941cc520e11104a22080a436e6b16a4a0e62906294225120c44dee6b16a4a0e6290620800bdcd62d4941cc520c4100557ebef04c90884916e6b16a4a0e62906cb07b9ac5a928398a4188201244831137358b5250731483104102890620975fcb5f1da3b3fd708c2cb40ee0f4b260006007f014255c32f018302b9ac5a928398a418a0e20e2fff6d140c1815cd62d4941cc520c50708717f2084d4268080d0ee6b16a4a0e629062838828b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch6v2Checked {F : Frame R 3} (h : Rules F branch6v1Rules) : Blocked F branch6v2 :=
  certified (q := branch6v2) (w := branch6v2Data) h (by decide +kernel)

def branch6v2Rules : List Pattern := branch6v1Rules ++ [branch6v2]

def branch6v3Data : ℕ := 0x460f7358b5250731483104075cd62d4941cc520c508808a418a05d07b9ac5a928398a418820221483113418a112ea1129341ee6b16a4a0e629060104482844a42e93dcd62d4941cc520c410110a41889bdcd62d4941cc520c410017b9ac5a928398a4188200ab55a9e0992110922dcd62d4941cc520d96906226e6b16a4a0e6290620bac34780d19a332761ca3c708c70f4b260006007e00821cd62d4941cc520c50714717cd62d4941cc520c508808a418a05d07b9ac5a928398a418820221483113418a112ea1129341ee6b16a4a0e629060104482844a42e93dcd62d4941cc520c410110a41889bdcd62d4941cc520c410017b9ac5a928398a4188200ab55a9e0992110922dcd62d4941cc520d96906226e6b16a4a0e6290620bac34780d19a332761ca3c708c70f4b260006007e00821cd62d4941cc520c507149173709e8060c0ae6b16a4a0e629062838458be6b16a4a0e62906284404520c502e83dcd62d4941cc520c410110a41889a0c50897508949a0f7358b52507314830082241422521749ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bdcd62d4941cc520c410055aad4f04c90884916e6b16a4a0e62906cb4831137358b5250731483105d61a3c068cd1993b0e51e3846387a5930003003f00410e6b16a4a0e629062838a38be6b16a4a0e62906284404520c502e83dcd62d4941cc520c410110a41889a0c50897508949a0f7358b52507314830082241422521749ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bdcd62d4941cc520c410055aad4f04c90884916e6b16a4a0e62906cb4831137358b5250731483105d61a3c068cd1993b0e51e3846387a5930003003f004139ac5a928398a418a0eb27b9ac5a928398a418a1112f7358b5250731483142235e1e127267878816e6b16a4a0e6290626de6b16a4a0e62c22208085120c4101b7358b525073149088820288c41014db9ac5a928398a41c22209444101486dcd62d4941cc520c52844a241889bdcd62d4941cc520c410017b9ac5a928398a4188200aafd7de0992110922dcd62d4941cc520d960f7358b52507314831040248906226e6b16a4a0e62906208205120c412ebf96be3b4767fae11859681dc1e964c000c00fe0284ac465e0306057358b5250731483141c41c5c0616a80336857358b5250731483141c21c5eb2a16b0b5020343b9ac5a928398a418a0e20a2f779b5a019b42b9ac5a928398a41882e2880e307b9ac5a928398a4188203a8c1ee6b16a4a0e629062080cba21891015cd62d4941cc520c4170c407d9e0c28614080d0ee6b16a4a0e6290620b88203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch6v3Checked {F : Frame R 3} (h : Rules F branch6v2Rules) : Blocked F local6 :=
  certified (q := local6) (w := branch6v3Data) h (by decide +kernel)

theorem step6 {F : Frame R 3} (r0 : Rules F prior5) : Blocked F local6 := by
  have r1 : Rules F branch6v0Rules := r0.expand (branch6v0Checked r0)
  have r2 : Rules F branch6v1Rules := r1.expand (branch6v1Checked r1)
  have r3 : Rules F branch6v2Rules := r2.expand (branch6v2Checked r2)
  exact branch6v3Checked r3

def prior6 : List Pattern := prior5 ++ [local6]

/- No extra successor can leave the third-last vertex for the unused part of the graph. -/
def local7 : Pattern := ⟨17,[(0,2),(2,16)]⟩
def branch7v0 : Pattern := ⟨17,[(0,2),(0,3),(0,4),(1,3),(1,4),(2,16)]⟩
def branch7v0Data : ℕ := 0x1183dcd62d4941cc520c410157358b5250731483140202010622683140a1300083140bb9ac5a928398a101062810083140c6d8a0629b5031486dcd62d4941cc520c510808041889bdcd62d4941cc520c4100179419616203b9ac5a928398a41b2c5ee6b16a4a0e62906208048e6b16a4a0e6290626de6b16a4a0e6290620bac0e81ce7dacae0584a90b70c70f4b26000200fe11067358b52507314831402020106226e6b16a4a0e62840418a04020c502ec5029750290bb9ac5a928398a418a210100831137b9ac5a928398a41882002f7358b52507314831040154d6f21c6090ee6b16a4a0e62906cb17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bac8e91d07e0fbab724de4f40c70f4b260002007e11067358b52507314831402020106226c5026a0426f7358b5250731483104015cd62d4941cc50805020c8041889b9ac5a928398a418a210100831137b9ac5a928398a41882002f0626351a55aad565448f7358b5250731483658bdcd62d4941cc520c410097b9ac5a928398a4188201a8c1ee6b16a4a0e629062080aa0f7358b5250731483104045c7024880ae6b16a4a0e6010626d831409bdcd62d4941cc500a04185083140c5d8a062975031485d17b9ac5a928398a41882022945ee6b16a4a0e629062080abae3a38b101dcd62d4941cc020c4dbee6b16a4a0e6010620940b7687180c121dcd62d4941cc020d962f7358b52507314831040247358b5250730083136f358b5250731483105d6b4568879089d4b8b6da5b86387a5930001007f30410418a04d183dcd62d4941cc520c4101541ee6b16a4a0e6290620808b5ceb920428021ac4b9ac5a928398a4189b60f7358b525073140418822420c4126c41293412909a517b9ac5a928398a4188202a8bdcd62d4941cc520c4101145ee6b16a4a0e6290620808a517b9ac5a928398a4188202aeb8e8e2c4077358b5250730083136c1ee6b16a4a0e6290620808a507b9ac5a928398a4188202aeb8e8e2c4077358b5250730083136c18a24d07b9ac5a928398a020c41121062898bb144c52ea26290bbdcd62d4941cc020c412814e4f7358b525073148310405527b9ac5a928398a41882022e381244057358b5250730083136eaaa6274857358b52507300836593dcd62d4941cc520c410091cd62d4941cc020c4dbcd62d4941cc520c4175d3359618c17730de9ae16e18e1e964c000c01fcc10410628937f5febe4f9b04e09cb16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802a4a03a824c0f181dcd62d4941cc520d962f7358b5250731483104025ee6b16a4a0e6290620806b61ec91015cd62d4941cc520c4dbcd62d4941cc520c417598b4c59828c145cd2e056d01fc06d8239a4c000400fc0104a2b515a8ad3f99d10169a2dcd62d4941cc520c4db183dcd62d4941cc520c41015460f7358b525073148310405507b9ac5a928398a4188202214831137b9ac5a92839803140a40a1483140ba0c5031762818a5d40c521745ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bf60cb0b101dcd62d4941cc520d96906226e6b16a4a0e6290620baecdb35d939ca91b4306b97a382898000803f8020907b9ac5a928398a418820221483113418a04d8a0526a0521345ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bdcd62d4941cc520c41005561bc8718243b9ac5a928398a41b2d20c44dcd62d4941cc520c4175ce739afebfa968c9ccd72f4705130001003f004139ac5a928398a418a010183dcd62d4941cc520c4101144c41b41b24f24f24f099899870842309b9ac5a928398a4189a5241c1ee6b16a4a0e62906208088520c44d07b9ac5a9283980520c41121483140ba0c5031762818a5d40c521745ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bf60cb0b101dcd62d4941cc520d96906226e6b16a4a0e6290620baed9b65e539ca91b4306b97a382898000803f8020907b9ac5a928398a418820221483113418a04d8a0526a0521345ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bdcd62d4941cc520c41005561bc8718243b9ac5a928398a41b2d20c44dcd62d4941cc520c4175ce739afebfa968c9ccd72f4705130001003f00412307b9ac5a928398a4188202ae6b16a4a0e629062804060f7358b525073148310404510c9d02fa2fa2362361920d8c1ee6b16a4a0e629062690707cd62d4941cc520c50080c1ee6b16a4a0e6290620808a6db30b985cc2d436a1b09e84f41d608e6937358b5250731483134c48339ac5a928398a41882eb603580d5cbd72f5cbd7075b7d296a560130e260002003e1106460f7358b525073148310405507b9ac5a928398a41882022e381244057358b5250731483136fb9ac5a92839803140a40a106281341ee6b16a4a0e62808310448418a062ec50314ba818a42e8bdcd62d4941cc520c410114a2f7358b5250731483104055d71d1c5880ee6b16a4a0e6290626df7358b5250731483104005bb438c06090ee6b16a4a0e62906cb17b9ac5a928398a4188201239ac5a928398a4189b79ac5a928398a41882eb722e449c850ea5c5b6d2dc31c3d2c98000803f80209cd62d4941cc520c500808041889bdcd62d4941cc100a0418500418a05d1ee6b16a4a0e62840280c48020c5031b62818a6d40c521b7358b52507314831442020106226f7358b5250731483104005e506585880ee6b16a4a0e62906cb17b9ac5a928398a4188201239ac5a928398a4189b79ac5a928398a41882eb12a253db6c4b81612a42dc31c3d2c98000803f84419183dcd62d4941cc520c410157358b525073148314020307b9ac5a928398a41882022bf3bf35f917d11b11b0c906c60f7358b5250731483134c383e6b16a4a0e62906280404020c44dee6b16a4a0e60805020c28020c502e8f7358b525073142014062401062818db140c536a06290db9ac5a928398a418a210100831137b9ac5a928398a41882002f2832c2c4077358b5250731483658bdcd62d4941cc520c410091cd62d4941cc520c4dbcd62d4941cc520c4175895129edb625c0b095216e18e1e964c000401fc220ce6b16a4a0e62906280404020c44d1ee6b16a4a0e62840280c48020c502ec5029750290bb9ac5a928398a418a210100831137b9ac5a928398a41882002f7358b52507314831040154d6f21c6090ee6b16a4a0e62906cb17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bac9792f0a2143ab724de4f40c70f4b260002007e1106460f7358b5250731483104055cd62d4941cc520c50080c1ee6b16a4a0e6290620808ab099185f45f446c46c3241b183dcd62d4941cc520c4d20e0e307b9ac5a928398a4188202ae6b16a4a0e629062804060f7358b52507314831040458ea64fb27c30a12309183440e8d1ee6b16a4a0e629062694707cd62d4941cc520c50080c1ee6b16a4a0e6290620808a816cfcb9f972e2e3659a9302a2054407f80a27937358b52507314831368000400020284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch7v0Checked {F : Frame R 3} (h : Rules F prior6) : Blocked F branch7v0 :=
  certified (q := branch7v0) (w := branch7v0Data) h (by decide +kernel)

def branch7v0Rules : List Pattern := prior6 ++ [branch7v0]

def branch7v1 : Pattern := ⟨17,[(0,2),(0,3),(0,4),(2,16)]⟩
def branch7v1Data : ℕ := 0x3dcd62d4941cc520c4100d7b9ac5a928398a4188201a8c1ee6b16a4a0e629062080aa0f7358b5250731483104045c7024880ae6b16a4a0e6010626d831409a0c5031405020c5031762818a5d40c521745ee6b16a4a0e6290620808a517b9ac5a928398a4188202aeb8e8e2c4077358b5250730083136fb9ac5a928398041882502dda1c60304877358b5250730083658bdcd62d4941cc520c410091cd62d4941cc020c4dbcd62d4941cc520c4175a754ea073f4752e2db696e18e1e964c000401fcc1041062813460f7358b525073148310405507b9ac5a928398a41882022d17a2c810a0086b12e6b16a4a0e6290626d83dcd62d4941cc520c410111cd62d4941cc50106275831049b104a4d04a4268bdcd62d4941cc520c410111cd62d4941cc50106275f7358b52507314031048152a3f09d215cd62d4941cc50106dbcd62d4941cc50106275e6b16a4a0e6290620baeebbad9364d5f4b4fa8517a382898000801f9420820c4126c41293412909a517b9ac5a928398a4188202a8bdcd62d4941cc520c4101145ee6b16a4a0e6290620808a517b9ac5a928398a4188202aeb8e8e2c4077358b5250730083136c1ee6b16a4a0e6290620808a507b9ac5a928398a4188202aeb8e8e2c4077358b5250730083136c18a24d062898a0281062898bb144c52ea26290bbdcd62d4941cc020c412814e4f7358b525073148310405527b9ac5a928398a41882022e381244057358b5250730083136eaaa6274857358b52507300836593dcd62d4941cc520c410091cd62d4941cc020c4dbcd62d4941cc520c4175ccb4c5febe3730de9ae16e18e1e964c000c01fcc10410628937c1f83d7f8104e09cb16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802a3d03a824c0f181dcd62d4941cc520d962f7358b5250731483104025ee6b16a4a0e6290620806b61ec91015cd62d4941cc520c4dbcd62d4941cc520c4175aff57f9e54f2a5b32d356681fc06d8239a4c000400fc010483dcd62d4941cc520c4101945ee6b16a4a0e6290620804a0f7358b525073148310402581fc0fdf2033019809d84ec1bc0816917358b5250731483134800bf7358b5250731483104035183dcd62d4941cc520c4101541ee6b16a4a0e6290620808b8e0491015cd62d4941cc020c4db06281341ee6b16a4a0e62808310448418a062ec50314ba818a42e8bdcd62d4941cc520c410114a2f7358b5250731483104055d71d1c5880ee6b16a4a0e6010626df7358b5250730083104a05bb438c06090ee6b16a4a0e60106cb17b9ac5a928398a4188201239ac5a92839804189b79ac5a928398a41882eb5bab7442850ea5c5b6d2dc31c3d2c98000803f9820820c50268c1ee6b16a4a0e629062080aa0f7358b5250731483104045aff5f90214010d625cd62d4941cc520c4db07b9ac5a928398a020c41121062093620949a09484d28bdcd62d4941cc520c4101545ee6b16a4a0e6290620808a2f7358b525073148310404528bdcd62d4941cc520c4101575c74716203b9ac5a92839804189b60f7358b5250731483104045283dcd62d4941cc520c4101575c74716203b9ac5a92839804189b60c512683dcd62d4941cc501062089083144c5d8a262975131485dee6b16a4a0e6010620940a727b9ac5a928398a4188202a93dcd62d4941cc520c4101171c092202b9ac5a92839804189b7555313a42b9ac5a928398041b2c9ee6b16a4a0e62906208048e6b16a4a0e6010626de6b16a4a0e6290620bae99acb0c60bb986f4d70b70c70f4b26000600fe60820831449bfaff5f27cd82704e58b7358b5250731483136fb9ac5a928398a41882002f7358b52507314831040152501d4126078c0ee6b16a4a0e62906cb17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bacc72638c1460a2e69702b680fe036c11cd260002007e008241ee6b16a4a0e629062080ca2f7358b525073148310402507b9ac5a928398a41882012a98536431612e06881d00e807468f7358b5250731483134600b8bdcd62d4941cc520c4100941ee6b16a4a0e6290620804af9abe6af43bd0d6cc0510144039c08a7117358b5250731483134a00b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch7v1Checked {F : Frame R 3} (h : Rules F branch7v0Rules) : Blocked F branch7v1 :=
  certified (q := branch7v1) (w := branch7v1Data) h (by decide +kernel)

def branch7v1Rules : List Pattern := branch7v0Rules ++ [branch7v1]

def branch7v2 : Pattern := ⟨17,[(0,2),(0,3),(0,5),(1,3),(1,4),(2,16)]⟩
def branch7v2Data : ℕ := 0x460f7358b525073148310405507b9ac5a928398a41882022148311341ee6b16a4a0e60148310448520c502ec5031341ee6b16a4a0e629003104483140c52ea06290ba2f7358b52507314831040442906226f7358b5250731483104005fb06585880ee6b16a4a0e62906cb4831137358b5250731483105d7c7f1f4db3ab58da1835cbd1c144c000401fc0104e6b16a4a0e629062804040290622ee6b16a4a0e629062804040290622ec5026c5029750290ba9064d17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bad5b56c731cc4b063e6ef17a382898000801f9441800c5026c5029750290ba9064d17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bad9fb3f4ae95a2f42c7f4f40c70f4b260002007e1106460f7358b5250731483104055183dcd62d4941cc520c4101541ee6b16a4a0e62906208088520c44dee6b16a4a0e600c5029028520c502ec5031341ee6b16a4a0e629003104483140c52ea06290ba2f7358b52507314831040442906226f7358b5250731483104005fb06585880ee6b16a4a0e62906cb4831137358b5250731483105d7c1f0747b3ab58da1835cbd1c144c000401fc0104e6b16a4a0e629062804040290622e8f7358b525073142014062400c5026c5029750290ba9064d17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bae2388d3b4ec4b063e6ef17a382898000801f84419cd62d4941cc520c50080c1ee6b16a4a0e6290620808a32e1a61a51d91d91d84cc4cc38421184dcd62d4941cc520c4d2920e0f7358b5250731483104044290622683dcd62d4941cc0290620890a418a05d8a062683dcd62d4941cc520041191062818a5d40c521745ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bf60cb0b101dcd62d4941cc520d96906226e6b16a4a0e6290620baf8fe3e9b6756b1b4306b97a382898000803f80209cd62d4941cc520c5008080520c45d1ee6b16a4a0e62840280c48018a04d8a052ea05217520c9a2f7358b5250731483104025ee6b16a4a0e6290620806b61ec91015cd62d4941cc520c4dbcd62d4941cc520c4175c4711a769d8960c7cdde2f4705130001003f08832307b9ac5a928398a4188202ae6b16a4a0e629062804060f7358b52507314831040451729802fa2fa2362361920d8c1ee6b16a4a0e629062690707cd62d4941cc520c50080c1ee6b16a4a0e6290620808a7a73719b8cdc549ca4e09e84f41d608e6937358b5250731483134c48383dcd62d4941cc520c410110a41889bdcd62d4941cc018a052050a418a05d8a062683dcd62d4941cc520041191062818a5d40c521745ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bf60cb0b101dcd62d4941cc520d96906226e6b16a4a0e6290620baf83e0e8f6756b1b4306b97a382898000803f80209cd62d4941cc520c5008080520c45d1ee6b16a4a0e62840280c48018a04d8a052ea05217520c9a2f7358b5250731483104025ee6b16a4a0e6290620806b61ec91015cd62d4941cc520c4dbcd62d4941cc520c4175c4711a769d8960c7cdde2f4705130001003f08832307b9ac5a928398a4188202ae6b16a4a0e629062804060f7358b52507314831040451669809802fa2362361920d8c1ee6b16a4a0e62906269470707b9ac5a928398a41882022148311341ee6b16a4a0e60148310448520c502ec5031341ee6b16a4a0e62900208c883140c52ea06290ba2f7358b52507314831040442906226f7358b5250731483104005fb06585880ee6b16a4a0e62906cb4831137358b5250731483105d7c7f1f4db3ab58da1835cbd1c144c000401fc0104e6b16a4a0e629062804040290622e8f7358b525073142014062400c5026c5029750290ba9064d17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bae2388d3b4ec4b063e6ef17a382898000801f84419183dcd62d4941cc520c410157358b525073148314020307b9ac5a928398a418820228b94c017d17d11b11b0c906c60f7358b525073148313483838c1ee6b16a4a0e629062080ab9ac5a928398a418a010183dcd62d4941cc520c410114e86742a960c2848c2460d103a347b9ac5a928398a4189a61c1f358b525073148314020307b9ac5a928398a41882022ce5f335ccd6f3ca5ad540051c14703d40987137358b52507314831368000400020284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch7v2Checked {F : Frame R 3} (h : Rules F branch7v1Rules) : Blocked F branch7v2 :=
  certified (q := branch7v2) (w := branch7v2Data) h (by decide +kernel)

def branch7v2Rules : List Pattern := branch7v1Rules ++ [branch7v2]

def branch7v3 : Pattern := ⟨17,[(0,2),(0,3),(0,5),(2,16)]⟩
def branch7v3Data : ℕ := 0x7b9ac5a928398a4188201af7358b525073148310403507b9ac5a928398a4188202214831137358b5250731620104832188252683dcd62d4941cc520c410110a41889b104a4d882551409018825517412a92502006209549368255250601c0620954941f412a92839c060188255250746e6b16a4a0e62c402090643104a4c7358b500620a6dee6b16a4a0e6290031404a0f7358b5250731483104045b5024880ae6b16a4a0e629003138a4830c41293412909a2f7358b5250731483104044290622639ac5a928398a41b2d20c44dcd62d4941cc520c4175be55e2bc578af15e2bc55fa2b31a36c0a6ca844fc13923e34968c00041ffd41040c4129341ee6b16a4a0e62906208088520c44d882526c412a4a0400c412a4ba09528280e03104a941b412a507300c03104a941cfb9ac5a928398b100824190c412931cd62d4900c4155bdcd62d4941cc52006280941ee6b16a4a0e6290620808b6a0491015cd62d4941cc520062714906188252682521345ee6b16a4a0e62906208088520c44c7358b525073148365a41889b9ac5a928398a41882eb6528d51aa3546a8d51aa354065bc6881ed95089f827247c692d1800081ffa4208188252683dcd62d4941cc520c410110a41889b104a4d882541407018825417412a0e50180620950736e6b16a4a0e62c402090643104a4c7358b525001882bb7b9ac5a928398a400c501283dcd62d4941cc520c410116d4092202b9ac5a928398a400c4e2920c3104a4d04a4268bdcd62d4941cc520c410110a418898e6b16a4a0e62906cb4831137358b5250731483105d6a04c698d31a634c698d31a634ad8c7051b2a113f04e48f8d25a3000101ff404103104a4d07b9ac5a928398a418820221483113620949bdcd62d4941cc0104a4181062094e5dcd62d4941cc58804120c86209498e6b16a4a0e01882cbc02090a518f7358b525070082520e215ee6b16a4a0e0104a41c02b9ac5a928398a41840281bedf6a9547ea98a85448f7358b5250700825234c21b0c41293412909a2f7358b5250731483104044290622639ac5a928380a41b2d20c44dcd62d4941cc520c4175b87526a4d49a93526a4d49a93526984b7806844fc13923e34968c000403fce1040c41293626f0591eb60419e40ce06768d7358b52507326dee6b16a4a0e6290031404a0f7358b5250731483104045b5024880ae6b16a4a0e629003138a4830c41293412909a2f7358b52507314831040442906226f7358b5250731483104005ee6b16a4a0e6290620802ab0de438c121dcd62d4941cc520d96906226e6b16a4a0e6290620baf523a91ccee670ff855429107a836c11cd260002007e008241ee6b16a4a0e6290620810a2f7358b525073148310402507b9ac5a928398a41882012fb4fda7e241980cc04ec2760de040b48b9ac5a928398a4189a4005fb9ac5a928398a4188201a83dcd62d4941cc520c410110a41889a0f7358b5250731620188224188252683dcd62d4941cc520c410110a41889b104a4d882551409018825517412a92502006209549368255250601c0620954941f41ee6b16a4a0e601483104483104aa4a0e8d07b9ac5a928398b100c41120c412931cd62d4018829b07b9ac5a928398a400c41120c41293412909a2f7358b5250731483104044290622639ac5a928398a41b2d20c44dcd62d4941cc520c4175a9d3526a4d49a93526a4bb8e3089e4b3b516844fc13923e34968c00041ffd41040c4129341ee6b16a4a0e62906208088520c44d882526c412a4a0400c412a4ba09528280e03104a941b41ee6b16a4a0e601483104483104a941cfa0f7358b5250731620188224188252639ac5a9201882ab07b9ac5a928398a400c41120c41293412909a2f7358b5250731483104044290622639ac5a928398a41b2d20c44dcd62d4941cc520c41759eb1ee3dc7b8f71ee3dc7b8c5061e4b40516844fc13923e34968c00040ffd21040c4129341ee6b16a4a0e62906208088520c44d882526c412a0a0380c412a0ba0f7358b52507300a41882241882541cda0f7358b5250731620188224188252639ac5a92800c415d83dcd62d4941cc5200620890620949a09484d17b9ac5a928398a4188202214831131cd62d4941cc520d96906226e6b16a4a0e6290620baca68590b21642c8590b21642c826f25a2a8b4227e09c91f1a4b46000203fe80820620949a0f7358b52507314831040442906226c412937b9ac5a9283980209483020c4129cba0f7358b5250731620188224188252639ac5a928380620b2c1ee6b16a4a0e629003104483104a4d04a4268bdcd62d4941cc520c410110a418898e6b16a4a0e02906cb4831137358b5250731483105d62b3dc7b8f71ee3dc7b8f71ee3dc786d2945a113f04e48f8d25a3000100ff384103104a4d55ca713d1540250c033819da35cd62d4941cc9b07b9ac5a928398a400c41120c41293412909a2f7358b52507314831040442906226f7358b5250731483104005ee6b16a4a0e6290620802ab0de438c121dcd62d4941cc520d96906226e6b16a4a0e6290620bae4bf25f8b5c5a8c9055429107a836c11cd260002007e008241ee6b16a4a0e6290620810a2f7358b525073148310402507b9ac5a928398a41882012da1ebb031612e06881d00e807468f7358b5250731483134600b8bdcd62d4941cc520c4100941ee6b16a4a0e6290620804bcf7f3dfca0f281cdf0510144039c08a7117358b5250731483134a00b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch7v3Checked {F : Frame R 3} (h : Rules F branch7v2Rules) : Blocked F branch7v3 :=
  certified (q := branch7v3) (w := branch7v3Data) h (by decide +kernel)

def branch7v3Rules : List Pattern := branch7v2Rules ++ [branch7v3]

def branch7v4 : Pattern := ⟨17,[(0,2),(0,4),(0,5),(1,3),(1,4),(2,16)]⟩
def branch7v4Data : ℕ := 0x1183dcd62d4941cc520c4101541ee6b16a4a0e62906208088520c44d07b9ac5a9283980520c41121483140ba0c50317503149a0f7358b5250731483008224140c521745ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bf60cb0b101dcd62d4941cc520d96906226e6b16a4a0e6290620baf91e469d67d614bc306b97a382898000803f80209cd62d4941cc520c5008080520c45dcd62d4941cc50808314080418a05d40a4d40a42ea419345ee6b16a4a0e6290620804bdcd62d4941cc520c4100d6c3d92202b9ac5a928398a4189b79ac5a928398a41882eb846114a52910418f9bbc5e8e0a260002007e1106460f7358b5250731483104055183dcd62d4941cc520c4101541ee6b16a4a0e62906208088520c44d07b9ac5a9283980520c41121483140ba0c50317503149a0f7358b5250731483008224140c521745ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bf60cb0b101dcd62d4941cc520d96906226e6b16a4a0e6290620baf91e469d67d614bc306b97a382898000803f80209cd62d4941cc520c5008080520c45d1ee6b16a4a0e62840280c48020c502ea0526a05217520c9a2f7358b5250731483104025ee6b16a4a0e6290620806b61ec91015cd62d4941cc520c4dbcd62d4941cc520c4175c4711a769d8820c7cdde2f4705130001003f088339ac5a928398a418a010183dcd62d4941cc520c4101146943843823b23b23b099899870842309b9ac5a928398a4189a5241c1ee6b16a4a0e62906208088520c44d07b9ac5a9283980520c41121483140ba0c50317503149a0f7358b5250731483008224140c521745ee6b16a4a0e62906208088520c44dee6b16a4a0e6290620800bf60cb0b101dcd62d4941cc520d96906226e6b16a4a0e6290620baf91e469d67d614bc306b97a382898000803f80209cd62d4941cc520c5008080520c45d1ee6b16a4a0e62840280c48020c502ea0526a05217520c9a2f7358b5250731483104025ee6b16a4a0e6290620806b61ec91015cd62d4941cc520c4dbcd62d4941cc520c4175c4711a769d8820c7cdde2f4705130001003f08832307b9ac5a928398a4188202ae6b16a4a0e629062804060f7358b52507314831040451749802fa2fa2362361920d8c1ee6b16a4a0e629062690707cd62d4941cc520c50080c1ee6b16a4a0e6290620808a7b73799bccde549ea4f09e84f41d608e6937358b5250731483134c48383dcd62d4941cc520c410110a41889a0f7358b52507300a418822429062817418a062ea0629341ee6b16a4a0e629060104482818a42e8bdcd62d4941cc520c410110a41889bdcd62d4941cc520c410017ec19616203b9ac5a928398a41b2d20c44dcd62d4941cc520c4175f23c8d3acfac297860d72f4705130001007f004139ac5a928398a418a010100a4188ba3dcd62d4941cc50805018900418a05d40a4d40a42ea419345ee6b16a4a0e6290620804bdcd62d4941cc520c4100d6c3d92202b9ac5a928398a4189b79ac5a928398a41882eb88e234ed3b10418f9bbc5e8e0a260002007e1106460f7358b5250731483104055cd62d4941cc520c50080c1ee6b16a4a0e6290620808a2e93013005f446c46c3241b183dcd62d4941cc520c4d28e0e0f7358b5250731483104044290622683dcd62d4941cc0290620890a418a05d062818ba818a4d07b9ac5a928398a418041120a06290ba2f7358b52507314831040442906226f7358b5250731483104005fb06585880ee6b16a4a0e62906cb4831137358b5250731483105d7c8f234eb3eb0a5e1835cbd1c144c000401fc0104e6b16a4a0e629062804040290622e8f7358b5250731420140624010628175029350290ba9064d17b9ac5a928398a41882012f7358b5250731483104035b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bae2388d3b4ec41063e6ef17a382898000801f84419183dcd62d4941cc520c410157358b525073148314020307b9ac5a928398a418820228ba4c017d17d11b11b0c906c60f7358b525073148313483838c1ee6b16a4a0e629062080ab9ac5a928398a418a010183dcd62d4941cc520c410114ea6752a970c2848c2460d103a347b9ac5a928398a4189a61c1f358b525073148314020307b9ac5a928398a41882022c4470afc2becb5a5ed548051c14703d40987137358b52507314831368000400020284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch7v4Checked {F : Frame R 3} (h : Rules F branch7v3Rules) : Blocked F branch7v4 :=
  certified (q := branch7v4) (w := branch7v4Data) h (by decide +kernel)

def branch7v4Rules : List Pattern := branch7v3Rules ++ [branch7v4]

def branch7v5 : Pattern := ⟨17,[(0,2),(0,4),(0,5),(2,16)]⟩
def branch7v5Data : ℕ := 0x7b9ac5a928398a4188201af7358b525073148310403507b9ac5a928398a418820221483113418824d07b9ac5a928398a48804112082521341ee6b16a4a0e62906208088520c44d04a426825224a0400825224ba09128280e020948941b4122507300c020948941cfa09128398fa0f7358b5250731491008224104a42639ac5a920104aab07b9ac5a928398a41804112082521345ee6b16a4a0e62906208088520c44c7358b525073148365a41889b9ac5a928398a41882eb3522d45a8b516a2d45a8b5105fbba869ec9d391f827247c692d1800081ffa4208104a42683dcd62d4941cc520c410110a41889a09484d04a4414070104a441741220e5018041291073682441cc6d07b9ac5a928398a4880411208252131cd62d49400412aec1ee6b16a4a0e62906010448209484d17b9ac5a928398a4188202214831131cd62d4941cc520d96906226e6b16a4a0e6290620bac7b80300600c0180300600c017d0e79a7b2c4e47e09c91f1a4b46000203fe80820412909a0f7358b5250731483104044290622682521341290e5018041290e5d048731741ee6b16a4a0e62922010448209484c7358b52507008256583dcd62d4941cc520c020890412909a2f7358b5250731483104044290622639ac5a928380a41b2d20c44dcd62d4941cc520c4175858ec9d93b2764ec9d93b2764ec9ccb4f6629c8fc13923e34968c000403fce104082521341ee6b16a4a0e62906208088520c44d04a42682431341ee6b16a4a0e62922010448209484c7358b52507300412b6c1ee6b16a4a0e62906010448209484d17b9ac5a928398a4188202214831131cd62d4941cc02906db4831137358b5250731483105d785e170bbcad98559b35cbd1c144c000401fcc10408252134c765472a36c022d887606768d7358b52507315560f7358b5250731483008224104a4268bdcd62d4941cc520c410110a41889bdcd62d4941cc520c410017b9ac5a928398a4188200aac3790e304877358b525073148365a41889b9ac5a928398a41882eb6f6b7b59f2cf96621858a441ea0db0473498000801f8020907b9ac5a928398a418820528bdcd62d4941cc520c4100941ee6b16a4a0e6290620804b22f917c60066033013b09d8378102d22e6b16a4a0e629062690017ee6b16a4a0e6290620806a0f7358b52507314831040442906226831049a0f7358b5250731491008224104a42683dcd62d4941cc520c410110a41889a09484d04a4494080104a44974129128300e020948941b41ee6b16a4a0e6014831044820948941cfa250731741ee6b16a4a0e62922010448209484c7358b52402095560f7358b5250731483008224104a4268bdcd62d4941cc520c410110a418898e6b16a4a0e62906cb4831137358b5250731483105d68048690d21a4348690d21a36c2379ed1993a723f04e48f8d25a3000103ff48410209484d07b9ac5a928398a418820221483113412909a09488280e02094882e83dcd62d4941cc0290620890412910736831049a0f7358b5250731491008224104a42639ac5a928008255d83dcd62d4941cc520c020890412909a2f7358b5250731483104044290622639ac5a928398a41b2d20c44dcd62d4941cc520c417594f0b616c2d85b0b616c2d85b051e53466589c8fc13923e34968c000407fd0104082521341ee6b16a4a0e62906208088520c44d04a42683dcd62d4941cc029062089041290e5d06209341ee6b16a4a0e62922010448209484c7358b52507008256583dcd62d4941cc520c020890412909a2f7358b5250731483104044290622639ac5a928380a41b2d20c44dcd62d4941cc520c41758baf8df1be37c6f8df1be37c6f8de534b6629c8fc13923e34968c000403fce104082521341ee6b16a4a0e60148310448209484d04c7e93f4950658d070819da35cd62d4941cc55583dcd62d4941cc520c020890412909a2f7358b52507314831040442906226f7358b5250731483104005ee6b16a4a0e6290620802ab0de438c121dcd62d4941cc520d96906226e6b16a4a0e6290620bad09684b3ab9d5ce4461629107a836c11cd260002007e008241ee6b16a4a0e6290620814a2f7358b525073148310402507b9ac5a928398a41882012b1cd78831612e06881d00e807468f7358b5250731483134600b8bdcd62d4941cc520c4100941ee6b16a4a0e6290620804b19bc66f144c5117d50510144039c08a7117358b5250731483134a00b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch7v5Checked {F : Frame R 3} (h : Rules F branch7v4Rules) : Blocked F branch7v5 :=
  certified (q := branch7v5) (w := branch7v5Data) h (by decide +kernel)

def branch7v5Rules : List Pattern := branch7v4Rules ++ [branch7v5]

def branch7v6Data : ℕ := 0x41ee6b16a4a0e6290620812a0f7358b52507314831040b5bd024880ae6b16a4a0e6290620b8a20383dcd62d4941cc520c4102541ee6b16a4a0e629062080eb7a0491015cd62d4941cc520c4170c407552deb7868a0ee6b16a4a0e6290620b88203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch7v6Checked {F : Frame R 3} (h : Rules F branch7v5Rules) : Blocked F local7 :=
  certified (q := local7) (w := branch7v6Data) h (by decide +kernel)

theorem step7 {F : Frame R 3} (r0 : Rules F prior6) : Blocked F local7 := by
  have r1 : Rules F branch7v0Rules := r0.expand (branch7v0Checked r0)
  have r2 : Rules F branch7v1Rules := r1.expand (branch7v1Checked r1)
  have r3 : Rules F branch7v2Rules := r2.expand (branch7v2Checked r2)
  have r4 : Rules F branch7v3Rules := r3.expand (branch7v3Checked r3)
  have r5 : Rules F branch7v4Rules := r4.expand (branch7v4Checked r4)
  have r6 : Rules F branch7v5Rules := r5.expand (branch7v5Checked r5)
  exact branch7v6Checked r6

def prior7 : List Pattern := prior6 ++ [local7]

/- Eliminate the remaining two chords using the preceding exclusions. -/
def local8 : Pattern := ⟨16,[(0,2),(0,3)]⟩
def branch8v0 : Pattern := ⟨16,[(0,2),(0,3),(0,5),(1,4),(1,5),(2,4),(2,5)]⟩
def branch8v0Data : ℕ := 0x620949b104a9281003104a92e8254a0a0380c412a506d04a941cc0300c412a5073ee6b16a4a0e62c002090643104a4c7358b524031055711521280803115212e8a9090baa424197622a49b9ac5a928398a41882eb8e6075ccd508ace8e9fe7018e3d28a800001ffa420800c4526c4549428000c45497454a0a13800622a506d152839826000c454a0e7dcd62d4941cc58040220c80311498e6b16a480620aad480622ea90088508c0a900885d4832683dcd62d4941cc520c410091cd62d4941cc520c4db0622a4bb61357624b213a1ca356580a58a410ab2a000007fe11060620949b104a4d882541407018825417412a0e50180620950736e6b16a4a0e62c002090643104a4c7358b525001882bb88a8094040188a80974540485d50120cbb11504dcd62d4941cc520c4175afaa596e0c575133d4d62f470513000001ff404100188a4d88a8284e00188a82e8a839426000c4541cdb9ac5a928398b0080441900622931cd62d49400620aed400622ea80088508c0a800885d4832683dcd62d4941cc520c410091cd62d4941cc520c4db0622a0bb052fd5709b8df9a02aa5004c87a593000001ff088303104a4dee6b16a4a0e0188252400bdcd62d4941c03104a43016d6d4196203b9ac5a92838062095a01918620949b9ac5a928398b000824190c41293620949b104aa281203104aa2e825524a0400c412a926d04aa4a0c0380c412a9283e82552507380c03104aa4a0e8dcd62d4941cc58004120c86209498e6b16a00c414dc45504a0200c45504ba2a8242eaa09065d88aa26e6b16a4a0e6290620baf09b5e43694f30b2e293a12751a24228b800003ffa820800c4526c4551429000c4551745524a14000622a926d154941827000c4552507d154941ce13000622a9283a37358b525073160100883200c452639ac5a80310536a803117550044284605500442ea419341ee6b16a4a0e62906208048e6b16a4a0e6290626d8311545de39ddb76658b613d1d536c5acab0af120b2e00000ffe11060620949aebf04e4faa29906e05a68b7358b52507326c00c44d88a4d106126c41293412909b9ac5a928398a41840eb148326e6b16a4a0e6290620bad2661177f2c5304b48d0000003f20410011484d48326e6b16a4a0e62900313af358b5250731483105d6c7ab699404ec27c5250d0000003f088303104a4d04a426f7358b5250731483104005ee6b16a4a0e6290620802a0f7358b52507314831040654476a592c394897358b525073148365a41889b9ac5a928398a41882ebd192c289bc4ac0ce05a019da34000000fc0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch8v0Checked {F : Frame R 3} (h : Rules F prior7) : Blocked F branch8v0 :=
  certified (q := branch8v0) (w := branch8v0Data) h (by decide +kernel)

def branch8v0Rules : List Pattern := prior7 ++ [branch8v0]

def branch8v1 : Pattern := ⟨16,[(0,2),(0,3),(0,5),(2,4),(2,5)]⟩
def branch8v1Data : ℕ := 0x3dcd62d4941cc520c4100d7b9ac5a928398a4188201af7358b5250731483104075882526c412a4a0400c412a4ba09528280e03104a941b412a507300c03104a941cfa3dcd62d4941cc58004119106209498e6b16a480620aad48462280805484622e825213548464d88a926e6b16a4a0e6290620bae3981d7335422af2267d1c0638f4a2a000007fe90820031149b115250a000311525d1528284e00188a941b454a0e60980031152839f7358b525073160100883200c452639ac5a9201882ab520188a1201520188baa402217520c9a0f7358b52507314831040247358b5250731483136e22a49b5e351618b09371c42f2568a289e10ab2a000007fe11060620949b104a4d882541407018825417412a0e501806209507368f7358b5250731600104644188252639ac5a92800c415da808c450100a808c45d04a426a808c9b11504dcd62d4941cc520c4175afaa596e0c551093c0d62f470513000001ff404100188a4d88a8284e00188a82e8a839426000c4541cdb9ac5a928398b0080441900622931cd62d49400620aed40062284805400622ea800885d4832683dcd62d4941cc520c410091cd62d4941cc520c4db88a826c08bdd592683725b8a793a1261e964c000007fc220c0c412937b9ac5a928380620948602a700c450907b9ac5a9283806209490028844172901ca44b9ac5a92838062095a01918620949a3dcd62d4941cc5800411910620949b104a4d882551409018825517412a92502006209549368255250601c0620954941f412a92839c0601882552507468f7358b5250731600104644188252639ac5a80310536a8231140402a823117412909aa82326c455137358b5250731483105d784daf21b4a7985968475043a8d121145c00001ffd41040062293622a8a14800622a8ba2a9250a000311549368aa4a0c13800622a9283e8aa4a0e70980031154941d1b9ac5a928398b0080441900622931cd62d4018829b540188a1201540188baa802217520c9a0f7358b52507314831040247358b5250731483136e22a89bc43b56e0c996927439e610b295015224165c00001ffc220c0c412935e32102a2e454a0c40b4d16e6b16a4a0e64de6b16a4a0e6290020b8a21b0c41293412909bdcd62d4941cc520c410017b9ac5a928398a4188200a83dcd62d4941cc520c41019511da964b0e5225cd62d4941cc520d96906226e6b16a4a0e6290620baeaa45d026f12b033816806768d0000003f004120f7358b5250731483104025c5ae01f00f7580d103a01d00e8d1ee6b16a4a0e62906269401788a4d88a9285000188a92e8a941427000c454a0da2a507304c00188a941cfb9ac5a928398a10088e2886f9ac5a928398b0080441900622937bcd9616203b9ac5a92100c4ab88a4d1484d4832683dcd62d4941cc520c410091cd62d4941cc520c4dbcd62d4941cc520c4175f4fbfdeb30b71ab65d835b8c71e945400000ffd220c006229362293622a0a13800622a0ba2a0e50980031150736e6b16a4a0e628402238a21be6b16a4a0e62c020110640188a4def36585880ee6b16a4a020189771149a2909a9064d07b9ac5a928398a4188201239ac5a928398a4189b79ac5a928398a41882ebbd6cd90daed0b1abcac85e8e0a26000003fe81060031149bdcd62d4941c20188a48016229c2501055d5aa16203b9ac5a92838403115a61918031149b9ac5a928398b0080441900622937358b5250731420111c510de2293622a8a14800622a8ba2a9250a000311549368aa4a0c13800622a9283e8aa4a0e70980031154941d1b9ac5a928398a10088e2886f9ac5a928398b0080441900622937bcd9616203b9ac5a820189371149a2909a9064d07b9ac5a928398a4188201239ac5a928398a4189b79ac5a928398a41882eb10a173e973ed2d769c135a664c20dd120b2e00000ffea1060031149bbdeb55c317b15f55f55f55f5485484241855cd62d4941cc9b88a4d1484d4832683dcd62d4941cc520c410097b9ac5a928398a4188201ae0e0832c4077358b5250731483136f358b5250731483105d628c21a10307c83ba0b4033b468000001f84419ee6b16a4a0e6290620806bdcd62d4941cc520c4101d41ee6b16a4a0e6290620804a5a015808082a809ad12e6b16a4a0e62906269001707b9ac5a928398a41882012c42b0b350040d9036407c01f007c70f7358b5250731483134600b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch8v1Checked {F : Frame R 3} (h : Rules F branch8v0Rules) : Blocked F branch8v1 :=
  certified (q := branch8v1) (w := branch8v1Data) h (by decide +kernel)

def branch8v1Rules : List Pattern := branch8v0Rules ++ [branch8v1]

def branch8v2Data : ℕ := 0x3dcd62d4941cc520c410057b9ac5a928398a41882002f7358b5250731483104015ee6b16a4a0e6290620810a0f7358b52507314831040659ba23b52c394897358b525073148361022707b9ac5a928398a41882032f7358b5250731483104005aadfd7f22088166598b8a1ee6b16a4a0e62906c2844fdcd62d4941cc520c410057b9ac5a928398a41882002f7358b5250731483104015cd62d4941cc50806270464601062268311362293452137358b525073148100dd60f7358b5250731483104025ee6b16a4a0e6290620806b83820cb101dcd62d4941cc520c4dbcd62d4941cc520c417594a3d8a6157209f149434000000fc820c83dcd62d4941cc520c410097b9ac5a928398a4188201adb0e822c345077358b5250731483134600bf7358b525073148310403507b9ac5a928398a418820129763dc500a0086b12e6b16a4a0e62906269401600c4526f7358b525073148308041506226c45268a426e6b16a4a0e62906103ac1ee6b16a4a0e629061008cbdcd62d4941cc520c2010570704196203b9ac5a928398a4189b79ac5a928398a41882eb2947b14c2ae413e292868000001f8c41907b9ac5a928398a41840232f7358b5250731483080415b61d045868a0ee6b16a4a0e62906269001707b9ac5a928398a418402329b9216428c11821903206458f7358b5250731483134a00b00452137b9ac5a928398a41882002f7358b525073148310401507b9ac5a928398a41882032a23b52c961ca44b9ac5a928398a41b2c1ee6b16a4a0e6290620804bdcd62d4941cc520c4100d70704196203b9ac5a928398a4189b79ac5a928398a41882ebcb1bbf15e6bc3ac15a0c0c1a0000007e110641ee6b16a4a0e629062080cbf77e1bcbc294121825cd62d4941cc520d84089c1ee6b16a4a0e629062080cbdcd62d4941cc520c4100146be2b115809404a01960cb03a347b9ac5a928398a41b0a113aeec8d4066d0ae6b16a4a0e6290620b86203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch8v2Checked {F : Frame R 3} (h : Rules F branch8v1Rules) : Blocked F local8 :=
  certified (q := local8) (w := branch8v2Data) h (by decide +kernel)

theorem step8 {F : Frame R 3} (r0 : Rules F prior7) : Blocked F local8 := by
  have r1 : Rules F branch8v0Rules := r0.expand (branch8v0Checked r0)
  have r2 : Rules F branch8v1Rules := r1.expand (branch8v1Checked r1)
  exact branch8v2Checked r2

def prior8 : List Pattern := prior7 ++ [local8]

def local9 : Pattern := ⟨16,[(0,2),(1,3)]⟩
def branch9v0Data : ℕ := 0x1ee6b16a4a0e629062080ebdcd62d4941cc520c4100d7b9ac5a928398a4188200af7358b5250731483104005ee6b16a4a0e6290620802a0c4126e6b16a4a0e62920010464209484d04a426825224a0400825224ba09489418070104a44a0da0948941ce0300825225073e88941cc6dcd62d4941cc52400208c84129098e6b16a480412aafb9ac5a928398a4180413a082521341ee6b16a4a0e629062080c8e6b16a4a0e62906cb4831137358b5250731483105d7d9f0376c8ac4a85f760ce131c7a515000003ff48410209484d040521468010405217410110519c0410148836820220e61980410148839f410110731c6501040441cc7d040526f7358b52500104a41c22147358b52500104a41b69cd62d4940041291960f7358b52507314831040647358b52507314836583dcd62d4941cc520c410091cd62d4941cc520c4dbee6b16a4a0e629062080e82094882e917105f9399676c891e19a1e61e964c000007fc811c082521343804129463dcd62d4941c02094838017b9ac5a92838041290660283b790e304877358b5250700825234021b08252137b9ac5a92839820290620a00452136221805dee6b16a4a0e6008a408c2bdcd62d4941cc0114900850022909bde80b0b101dcd62d4941cc0104adb1484d48326e6b16a4a0e60148313ae2290c5d6149d181e06e18e3d0b8a1e000000fe11060412909b97b97b7be71d3b4dc4181835cd62d4941cc555f7358b5250731483008274104a426f7358b5250731483104005ee6b16a4a0e6290620802a0f7358b52507314831040654476a592c394897358b525073148365a41889b9ac5a928398a41882eb17c8b10b284ac0ce05a019da34000000fc010483dcd62d4941cc520c410194c1a55f2580550135a25cd62d4941cc520d84089c1ee6b16a4a0e629062080cbdcd62d4941cc520c41001536290348109404a01960cb03a347b9ac5a928398a41b0a113f7358b5250731483104015ee6b16a4a0e6290620800bdcd62d4941cc520c4100541889a0f7358b5250731420110625ee6b16a4a0e62840220c6b83820cb101dcd62d4941cc50804db1484d4832683dcd62d4941cc520c410097b9ac5a928398a4188201ae0e0832c4077358b5250731483136f358b5250731483105d72fc69f1775c827c5250d0000003f28830020c44dbdcd62d4941cc5240201110022909a2909a291250a000229125d1128284e001148941b7b9ac5a92839820290623a0045225073e88941cc70940022250731f6f7358b5250731490080444008a42639ac5a921008aab1484d4832683dcd62d4941cc520c410091cd62d4941cc520c4dbcd62d4941cc520c4175f23b4dbf25a8a4965d835b8c71e945400000ffd220c00452134521345220a1380045220bbdcd62d4941cc10148311d0022910736888398c128004441cc6dbdcd62d4941cc52402011100229098e6b16a4a020115762909a9064d07b9ac5a928398a4188201239ac5a928398a4189b79ac5a928398a41882ebb56ad88d272231abcac85e8e0a26000003fe81060022909a2909bdcd62d4941cc101483101002290e5dee6b16a4a0e628404188080110e62edee6b16a4a0e62920100888011484c7358b5250708045658a426a419341ee6b16a4a0e62906208048e6b16a4a0e6290626de6b16a4a0e6290620bae8b98d711fb06b7ab4598cca22000001fe71060022909bdcd62d4941cc1014831050022909b2bf2bf0e20851a0350181835cd62d4941cc5558a426a419341ee6b16a4a0e6290620804bdcd62d4941cc520c4100d70704196203b9ac5a928398a4189b79ac5a928398a41882eb26d77788183e41dd05a019da34000000fc220c83dcd62d4941cc520c410194fde7413490550135a25cd62d4941cc520d84089c1ee6b16a4a0e629062080cbdcd62d4941cc520c410015726ae557209404a01960cb03a347b9ac5a928398a41b0a11383dcd62d4941cc520c4100958ef6102dea06c81b203e00f803e387b9ac5a928398a4189a3005dab9682806ce0ae6b16a4a0e6290620b8a203f7358b525073148310407572a013604d8088e0ee6b16a4a0e6290620b88203

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch9v0Checked {F : Frame R 3} (h : Rules F prior8) : Blocked F local9 :=
  certified (q := local9) (w := branch9v0Data) h (by decide +kernel)

theorem step9 {F : Frame R 3} (r0 : Rules F prior8) : Blocked F local9 := by
  exact branch9v0Checked r0

def prior9 : List Pattern := prior8 ++ [local9]


/- These restrictions force the three rows of the terminal triangle. -/
def rowData0 : ℕ := 0xf7358b5250731483104074
def rowData1 : ℕ := 0xf7358b5250731483104085ee6b16a4a0e6290620806a0f7358b52507314831040254476a592c39489
def rowData2 : ℕ := 0xf7358b5250731483104005ee6b16a4a0e6290620802a0f7358b52507314831040654476a592c39489

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem stepTriangle [Fintype V] {F : Frame R 3} (hrs : Rules F prior9) :
    Blocked F twoBack := by
  exact no_twoBack (w0 := rowData0) (w1 := rowData1) (w2 := rowData2) hrs
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def prior10 : List Pattern := prior9 ++ [twoBack]

/- There is now no arc two steps back at any terminal. Compare alternative suffixes again. -/
def local10 : Pattern := ⟨18,[(2,16),(16,17)]⟩
def branch10v0 : Pattern := ⟨19,[(0,3),(0,4),(0,5),(2,16),(2,18),(3,1),(16,17),(17,3),(17,4),(17,5),(18,6)]⟩
def branch10v0Data : ℕ := 0x1cd62d4941cc520c52844a2520c45dcd62d4941cc520c5075e6b16a4a0e62906283a9cd62d4941cc520c4dbcd62d4941cd088c20290a2520c5236909ee6b16a4a0e62c223080a9120c4101b7358b525073149088c20288c41014dbdcd62d4941cc520e70881460f7358b52507314839d2a547358b52507314839d1d4e6b16a4a0e6290736dbcc884e90ae6b16a4a0e62906cbcd62d4941cc520c529c0a112906236e6b16a4a0e62906284664e6b16a4a0e62906283af358b52507314831429327358b5250731483141d4e6b16a4a0e6290626d909ee6b16a4a0e69c223080a9089483148fb9ac5a928398b384461014224188203ee6b16a4a0e62927088c25088c41014fa112909b9ac5a928398a418a7089422520cbb9ac5a928398a41867089422520c46dcd62d4941cc520c209c0a112906209f7c6c1364277c048090120240480901202404808dd97c27a4bc7a8b88f35a9000f007f98e71129064dcd62d4941cc520c5208080520c45dcd62d4941cc520c5088480520c5036e6b16a4a0e629062804040290622ee6b16a4a0e6080628448402906291b7358b525073142018a11201062844db9ac5a928398a408062810062844a6dee6b16a4a0e6290730800af7358b52507314839d2a547358b52507314839d1d4e6b16a4a0e6290736db84644e90ae6b16a4a0e62906cbcd62d4941cc520c529848202906236e6b16a4a0e62906284664101483140fb9ac5a928398a418a1309040520c46dcd62d4941cd3080628448202906291f7358b525073166100c5020808314227dee6b16a4a0e62926100ce8100c50894fa02909b9ac5a928398a418a6101040520cbbdcd62d4941cc520c349991cd62d4941cc520c417539ac5a928398a4189b7dcd62d4941cc520c209a11cd62d4941cc520c4175f71812c5d0d9292524a4949292524a4949292520b39862abf5449991e6b52001e00ff31ce00520c9bdcd62d494040520c5088100520c9b9ac5a92838403142252100a419349f09b86182a02a02a305b9ac5a928398a45da41937358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620baf1f6e56a8e6ee6ee6ee6ee6ee6ee6ee6ee6ee6ee325f5db90fa8f00a487e3138003803f8c419ee6b16a4a2112906208009129064dcd62d4941e1118820290a2520c9afb97dc7e3855c2ae15707181d1a3dcd62d4941cc522ec4a41937358b5250731483106112894831177358b525073148308211289483104dba0fc93e236ebf75fbafdd7eebf75fbafdd7eebf75fb36d56e8d04321fd0c48441a9c001c01fe0284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch10v0Checked {F : Frame R 3} (h : Rules F prior10) : Blocked F branch10v0 :=
  certified (q := branch10v0) (w := branch10v0Data) h (by decide +kernel)

def branch10v0Rules : List Pattern := prior10 ++ [branch10v0]

def branch10v1 : Pattern := ⟨18,[(0,3),(0,4),(0,5),(2,16),(16,17),(17,3),(17,4),(17,5)]⟩
def branch10v1Data : ℕ := 0x1cd62d4941cc520c5088480520c5036e6b16a4a0e629062804040290622ee6b16a4a0e62840314224020c5089b7358b525073148100c50200c50894dbdcd62d494040520c5088100520c9b9ac5a92838403142252100a41937358b52507304031422420148326bdcd62d4941cc520c508951cd62d4941cc520c50758bdcd62d4941cc520c509091cd62d4941cc520c5075e6b16a4a0e6290628442402906281b7358b5250731483140202014831177358b525073040314224201483140db9ac5a928398a100c50890083140c6dcd62d4941cc520403140803140c536f7358b5250101483140c040148326e6b16a4a0e100c5031484029064d7b9ac5a928398a41ca742a39ac5a928398a41ca6ea7358b5250731483936fb9ac5a928398a41c82002c5a6532422110922dcd62d4941cc520d979ac5a928398a418a1191040520c503ee6b16a4a0e6290628482410148311b7358b525073482018a112080a418a07dcd62d4941cc59040314082020c5031f7b9ac5a928398a4904033a0403140c53e80a426e6b16a4a0e629062904041014832ef7358b52507314830ce4647358b5250731483105d4e6b16a4a0e6290626df7358b52507314830824847358b5250731483105d7a7d80a0522644c8991322644c8991322644c0b71ac297927e31c3a169c001c01fe439400a419345ec24bed01e303b9ac5a928398a45da41937358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620bae68e2c5f25b5d7953c8be8b40688423098001803f8c419c07c07aafaae0a80a8c16e6b16a4a0e6290626de6b16a4a0e628a111840508906101b7b9ac5a928398a4104033a4223080a6d01484d7b9ac5a928398a418a532a39ac5a928398a418a4eb28c1ee6b16a4a0e6290620814a6c8e13a42b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200a9d6753d89f1204850b7358b525073148365844a41977b9ac5a928398a41840242422520c26d3e99a093d49ea47c1ff0f9825a10c0473498001801f88629cd62d4941cc520e4208082029065d7b9ac5a928398a418a112a39ac5a928398a418a0eb17b9ac5a928398a418a131239ac5a928398a418a0eb7b9ac5a928398a41ca742a39ac5a928398a41ca6ea7358b5250731483936fb9ac5a928398a41c82002c5a6532422110922dcd62d4941cc520d979ac5a928398a418a1191040520c503ee6b16a4a0e6290628482410148311b7358b525073482018a112080a418a07dcd62d4941cc59040314082020c5031f7358b525073149208062208062818a7d01484dcd62d4941cc520c5208082029065dcd62d4941cc520c419c89cd62d4941cc520c417539ac5a928398a4189b79ac5a928398a4188209139ac5a928398a41882ebd02b8cf38f51ea3d47a8f51ea3d47a8f51e9fe37e600ba13a1891d0b4e000e00ff21ca4273d1018302b9ac5a928398a4189b79ac5a928398a2080839142241c8203ee6b16a4a0e62904100e45088e41014fa02909af7358b525073148314e8547358b525073148314dd79ac5a928398a418a7209040520c46dee6b16a4a0e6290720800af7358b5250731483952a547358b5250731483951d4e6b16a4a0e6290726db84644e90ae6b16a4a0e62906cbcd62d4941cc520c508c88202906281f7358b5250731483142412080a4188db9ac5a92839a4100c5089040520c533ee6b16a4a0e62c82018a04101062844fb9ac5a928398a490403110403142253e80a426e6b16a4a0e629062904041014832ee6b16a4a0e6290620d244e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c410489cd62d4941cc520c4175f53cc2be4fe90b21642c8590b21642c8590b21603b89616bcd3f9941e6b52001e00ff21ca45fc0bc0b81e303b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200aa0a1021020ab05405460b7358b525073148365844a41c8da307b9ac5a928398a4188202a422520e413eb325992be1548658b0cd76ab9d0a784a4136d2a000e007e218a00520c9acb8b112bd5ad9974b5d2d74b5d2d74b0261c4dcd62d4941cc522ed20c9b9ac5a928398a41882ebcd62d4941cc520c5075e6b16a4a0e62906283a9cd62d4941cc520c4dbcd62d4941cd088c41010a2520c4136e6b16a4a0e62c22310405120c4101b7358b525073149088c41288c41014dbdcd62d494422520c4100122520c9b9ac5a9283c223104052144a41937358b5250731483141d79ac5a928398a418a0ea7358b5250731483136f358b525073422310404289483104db9ac5a928398b088c4101448310406dcd62d4941cc524223104a231040536f7358b52510894831040048948326e6b16a4a0f088c4101485129064d183dcd62d4941cc520e53a151cd62d4941cc520e537539ac5a928398a41c9b7dcd62d4941cc520e5088165132992110884916e6b16a4a0e62906cbcd62d4941cc520c508c89cd62d4941cc520c5075e6b16a4a0e62906284e44e6b16a4a0e62906283a9cd62d4941cc520c4dbcd62d4941cd284462080a112906209f7358b525073165088c4128448310407dee6b16a4a0e62925088ce9088c41014fa112909b9ac5a928398a418a5089422520cbb9ac5a928398a41883281422520c46dcd62d4941cc520c41048a112906209f752af5365f73ee7dcfb9f73ee7dcfb9f73ee6e0bc937a533be598742d38003803fc872889483268c084c7dd03c6077358b525073148bb129064dcd62d4941cc520c41844a2520c45dcd62d4941cc520c41040a2520c4136cdbc8ebf7b7eb05a8c18d1710fd0846130003007f18a12307b9ac5a928398a41ca742a39ac5a928398a41ca6ea7358b5250731483936fb9ac5a928398a41ca1102ca26532422110922dcd62d4941cc520d979ac5a928398a418a119139ac5a928398a418a0ebcd62d4941cc520c509c89cd62d4941cc520c507539ac5a928398a4189b79ac5a92839a5088c4101422520c413ee6b16a4a0e62ca1118825089062080fb9ac5a928398a494223114223104053e844a426e6b16a4a0e629062942250894832ee6b16a4a0e6290620ca0508948311b7358b5250731483104122844a418827dd36bacd47d2fa5f4be97d2fa5f4be97d2fa5b5aed4de94cef9661d0b4e000e00ff21ca22520c9ac355a6a9bd4dd05482a41520a905408e6937358b525073148bb129064dcd62d4941cc520c41844a2520c45dcd62d4941cc520c41040a2520c4136d1fe7cb2b78e2c34dfc032e17b0838239a4c000c01fe0284d8c6c63597acb02d0169a2dcd62d4941cc520c4dbcd62d4941cc520c417596772b0a5274a4e93ab2570e329c5001de0289e4c000c00fc220c

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch10v1Checked {F : Frame R 3} (h : Rules F branch10v0Rules) : Blocked F branch10v1 :=
  certified (q := branch10v1) (w := branch10v1Data) h (by decide +kernel)

def branch10v1Rules : List Pattern := branch10v0Rules ++ [branch10v1]

def branch10v2Data : ℕ := 0x460f7358b52507314831040557b9ac5a928398a418a112a8c1ee6b16a4a0e6290620816af7358b5250731483142255befa4880ae6b16a4a0e629062838a48bbdcd62d4941cc520c508956f100274857358b5250731483141c3245d4d268681a283b9ac5a928398a418a0e28e2e307b9ac5a928398a4188202ae3c8c0a9415cd62d4941cc520c41714807183dcd62d4941cc520c4101547b11e0b5615cd62d4941cc520c4170c8075ca88038070b0ee6b16a4a0e6290620b8a303

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch10v2Checked {F : Frame R 3} (h : Rules F branch10v1Rules) : Blocked F local10 :=
  certified (q := local10) (w := branch10v2Data) h (by decide +kernel)

theorem step10 {F : Frame R 3} (r0 : Rules F prior10) : Blocked F local10 := by
  have r1 : Rules F branch10v0Rules := r0.expand (branch10v0Checked r0)
  have r2 : Rules F branch10v1Rules := r1.expand (branch10v1Checked r1)
  exact branch10v2Checked r2

def prior11 : List Pattern := prior10 ++ [local10]

/- There is only one choice of terminal for each penultimate prefix. -/
def local11 : Pattern := ⟨17,[(1,16)]⟩
def branch11v0 : Pattern := ⟨18,[(0,3),(0,4),(0,5),(1,16),(3,17),(16,3),(16,4),(16,5),(17,0)]⟩
def branch11v0Data : ℕ := 0x7358b5250731483888202080a41977b9ac5a928398a4188301239ac5a928398a41882eb1ee6b16a4a0e6288201c4c818107101b7358b52507314820807120c071014da02909a727b9ac5a928398a41882052e6b16a4a0e629062904040290622e8c9ee6b16a4a0e6290620814810148311b526f7358b52507314838840a47358b52507314838b6fb9ac5a928398a41c42002a2a6532422110922dcd62d4941cc520d979ac5a928398a4188308900a418826dcd62d4941cd100c418108202906291f7358b525073162018830208083148c7dcd62d4941cc52440310482018a4629f40521345ee6b16a4a0e6290620c1481014832ea4188bb9ac5a928398a41882eb7aeb13d96c0d81b03606c0d81b03606c0d81712643cc738a79351d0b4e000e00ff11c600520c9b9ac5a928398a41882ebcd62d4941cc10148314880520c5236e6b16a4a0e62840418a44020c5231b7358b525073148100c52200c52314dbdcd62d4941cc520e61001568f7358b52507314839840a47358b52507314839b6ca9a6274857358b5250731483659c9ee6b16a4a0e6290620814810148311b7358b52507314838cc202080a41977358b52507314831061327358b5250731483105d79ac5a92839a610106291040520c523ee6b16a4a0e62cc2018a44101062918fb9ac5a928398a498403110403148c53e80a426e6b16a4a0e629062984041014832ee6b16a4a0e6290620d264e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c4104c8302907136ed37eeb94fe8bb1762ec5d8bb1762ec5d8bb175efb615c6b2d2b96c1e6b52001e00ff31ce00520c9a327b9ac5a928398a4188205200a4188bbdcd62d4941cc520e33a191cd62d4941cc520e337539ac5a928398a41c5b6727b9ac5a928398a4188205239ac5a928398a4189b7dcd62d4941cc520e2208102029065dee6b16a4a0e629061808c923148309b7b9ac5a928388301c40402040520e26dcd62d4941cc2080a41c48202907139f47b9ac5a928398a2080713204041c4e63e83dcd62d4941cc5208201910201c4e629f405213526f7358b52507314831040a47358b52507314831369cd62d4941cc520d964629065d07b9ac5a928398a41840232060520e26d916ccd2094528a514a294528a514a2945091d331f52c9f8c696c1d0b4e000e01fe218a7b5d8bb142704e09cb16e6b16a4a0e62906cbcd62d4941cc520c3088080520c4136e6b16a4a0e6880618148402906291b484f7358b5250731620186054010620c0da7b9ac5a928398a4880611200620c0a6dee6b16a4a0e6290738800ab47b9ac5a928398a41ce205239ac5a928398a41cdb654d313a42b9ac5a928398a41b2ce4f7358b52507314831040a4880a4188dbdcd62d4941cc520e349991cd62d4941cc520e717539ac5a928398a41cdb79ac5a928398a41861389440520c413e909ee6b16a4a0e69c4030c0a9101483148fa7b9ac5a928398b388061124404188303ef7358b5250731493880674880620c0a7d101484d19bdcd62d4941cc520c4102922029065dcd62d4941cc520c33880a202906236e6b16a4a0e62906104e24e6b16a4a0e6290620bafa9c776ca614448891122244488911222444888ed9982ad522834ca0f35a9000f007f98e70029064dee6b16a4a22020c4181428029064dcd62d4941e201883029080520c9a4bc4dc30c15015015182dcd62d4941cc522ec5ee6b16a4a0e6290620c148029064dcd62d4941cc520c4188080520c45dcd62d4941cc520c4175b1956b9b6ad3c69e34f1a78d3c69e34f1a78d3c69e330d874bb912587442ba1106a70007007f88e33dcd62d494040520c5230100520c9b9ac5a92838403148c52100a41937dcfee77bb0ab855c2ae0e303a347b9ac5a928398a45da41937358b5250731483105d4e6b16a4a0e6290626d8148389754134cac6b7187461d187461d187461d187461d187461d14ac4390d183e20ee028a0923938003803f84419569d4e201b382b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200ab0aac2a04380b7018006070b7358b525073148365f7358b52507314831064247358b5250731483105d7dcd62d4941cc520e2208102029065dee6b16a4a0e6290620c048e6b16a4a0e6290620baf358b52507104c520e202080a41c4db9ac5a928398410148389040520e273e8f7358b525073144100e2640808389cc7dee6b16a4a0e62904100c28100e27314fa02909a727b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cbee6b16a4a0e6290620c848e6b16a4a0e6290620ba9cd62d4941cc520c4db07b9ac5a928398a4188201204c520e26d9eb00d5bab756eadd5bab756eadd5b9c5191eeb5a684944b08dd5a5000300ff10c53dcd62d4941cc520e329991cd62d4941cc520e327539ac5a928398a41c5b7e491d05ab0ae6b16a4a0e62906cbcd62d4941cc520c4184480520c4136e6b16a4a0e6880620c08402906209b7358b525073162018830201062098db9ac5a928398a488062090062098a6dee6b16a4a22020c4131428029064d20f7358b5250788062098aa40148326a4dee6b16a4a0e62907288148e6b16a4a0e6290726df7358b5250731483944005454ca64844221245b9ac5a928398a41b2fb9ac5a928398a41c6723239ac5a928398a41ca2ea7358b5250731483936f358b5250731483106122880a418827dcd62d4941cd2880620c0a202906209f7358b525073165100c41288083104c7dee6b16a4a0e62925100ce9100c41314fa202909a327b9ac5a928398a41882052440520cbb9ac5a928398a41883289440520c46dcd62d4941cc520c410489cd62d4941cc520c4175e3163e4fc2184308610c2184308610c21842e8d92aa250c808c48e85a70007007f90e50029064d129040f46078c0ee6b16a4a0e6291762f7358b52507314831060a40148326e6b16a4a0e6290620c4040290622ee6b16a4a0e6290620bad235900c075c72c555381c90a7836c11cd26000600ff11c656feb7f519a8c81680b4d16e6b16a4a0e6290626d83dcd62d4941cc520c4100903029071368b931556257c4af885b0ed21ce172e024c0289e4c000c00fc4314

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch11v0Checked {F : Frame R 3} (h : Rules F prior11) : Blocked F branch11v0 :=
  certified (q := branch11v0) (w := branch11v0Data) h (by decide +kernel)

def branch11v0Rules : List Pattern := prior11 ++ [branch11v0]

def branch11v1 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,6),(1,16),(2,0),(16,3),(16,4),(16,5)]⟩
def branch11v1Data : ℕ := 0x7358b5250731483105d7dcd62d4941cd0188202050a418825d062080bb104052ef7358b52507314831060247358b5250731483105d602906511c02029065d483394460080a419cda0ce6288a010106731b7b9ac5a928398a4104030a0403398a6d01484d28bdcd62d4941cc520c410291cd62d4941cc520c4da7358b525073148365f7358b52507314831062247358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620bad1b8eb1d63ac758eb1d63ac758eb0b1f0b96630c010791f1a4b46000201fe218a7b9ac5a928398a41c44002040520cbbdcd62d4941cc520c418090202907136f7358b52507100838c0a04080a41c4dbdcd62d4941cc200e302010202907139f7b9ac5a928398a200e304a04041c4e63ee6b16a4a0e6290401c604100e27314fa02909a727b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cbee6b16a4a0e6290620c848e6b16a4a0e6290620ba9cd62d4941cc520c4dbcd62d4941cc520c4175c3968e92d25a4b49692d25a4b49692ca7848e8591b0b4344a86ead28001807f8862907b9ac5a928398a41c6533239ac5a928398a41c64ea7358b52507314838b6f712460b5615cd62d4941cc520d979ac5a928398a41882ebcd62d4941cd180c40290a0520c4136bdcd62d4941cc58c0620092041882036e6b16a4a0e6292301880501882029b7b9ac5a9288c083104050a40a4193533dcd62d4941e301882022920520c9a937b9ac5a928398a41ca305239ac5a928398a41c9b7dcd62d4941cc520e5180151532992110884916e6b16a4a0e62906cb07b9ac5a928398a41c6723239ac5a928398a41ca2ea7358b5250731483936f358b52507314831061227358b5250731483105d6f7358b5250734a301880248c0a418827dcd62d4941cc594603100a3020c4101f7b9ac5a928398a4946033a4603104053e8c0a4268c9ee6b16a4a0e629062081491814832ee6b16a4a0e6290620ca2518148311b402f7358b52507314831024a48c0a418827dcd6d64b682b0560ac1582b0560ac1582b055c831251e9ccf79761d0b4e000e00ff21ca20520c9a2c60f5f000f181dcd62d4941cc522ec22f7358b52507314831040a48148326e6b16a4a0e6290620c6050290622e805ee6b16a4a0e6290620454902906209b51b9972c6c5f9adcd5f420a0c5845c11cd26000600ff11c67b9ac5a9283c083104050a148389341ee6b16a4a0e62907194c48e6b16a4a0e62907193a9cd62d4941cc520e2db49bdcd62d4941cc520e328291cd62d4941cc520e2dbee6b16a4a0e6290719400a8a994c908844248b7358b525073148365e6b16a4a0e6290620c224e6b16a4a0e6290620badee6b16a4a0e68ca0310049281483104fb9ac5a928398b194062014a04188203ee6b16a4a0e62923280c45280c41014fa502909a517b9ac5a928398a418820524a0520cbb9ac5a928398a418831914a0520c46d00bdcd62d4941cc520c408a92502906209f730c752c6084108210420841082104208410716c3547a733de5d8742d38003803fc47182907126e69a0ccf7e0406877358b525073148365f7358b52507314831060247358b5250731483105d602906512002029065d483414470080a41a0da0d07288c010148341cfb41cc511402020d0731f7b9ac5a928398a4104030a040341cc53e80a426945ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2fb9ac5a928398a4188311239ac5a928398a41882ea7358b5250731483136f358b5250731483105d6ba4ce99d33a674ce99d33a67485874fa9cdb1860083c8f8d25a3000101ff10c5285c8c3e30f17e00527097358b525073148bbee6b16a4a0e6290620800a117b9ac5a928398a4188205214831137358b5250731483106002290620977b9ac5a92839803106040a1483104ba0c4131762098a5dcd62d4941cc520c417580a4194470080a4197520ce5118020290673683398a228040419cc6dee6b16a4a0e62904100c28100ce629b4052134a2f7358b52507314831040a47358b52507314831369cd62d4941cc520d97dcd62d4941cc520c418891cd62d4941cc520c417539ac5a928398a4189b79ac5a928398a41882eb30a3ac758eb1d63ac758eb1d63ac2c7c2e598c30041e47c692d18000807f88629ee6b16a4a0e629071100081014832ee6b16a4a0e6290620baf358b52507104c520e202080a41c4db9ac5a928398410148389040520e273e8f7358b525073144100e2640808389cc7dee6b16a4a0e6290401c508100e27314fa02909a727b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cbee6b16a4a0e6290620c848e6b16a4a0e6290620ba9cd62d4941cc520c4db3148389b5bfa8d3e67ccf99f33e67ccf99f33e6404026f6be1701ef1fe375694000c03fc4314f7358b52507314838ca6647358b52507314838c9d4e6b16a4a0e6290716de1c47416ac2b9ac5a928398a41b2c60f7358b52507314831040a401483104db9ac5a92839a20188302100a418826dcd62d4941cc5880620c08041882636f7358b525073149100c48400c41314dbdcd62d49444041882628500520c9a41ee6b16a4a0f100c4131548029064d49bdcd62d4941cc520e510291cd62d4941cc520e4dbee6b16a4a0e6290728800a8a994c908844248b7358b525073148365f7358b52507314838ce4647358b5250731483945d4e6b16a4a0e6290726d941ee6b16a4a0e62906208149101483104fb9ac5a92839a5100c4181440520c413e8f7358b525073165100c46488083104c7dee6b16a4a0e62925100ce9100c41314fa202909a327b9ac5a928398a41882052440520cbb9ac5a928398a41883289440520c46d00bdcd62d4941cc520c409291cd62d4941cc520c4175e836e26443a8750ea1d43a8750ea1d43a874ef19aab252c848cc8e85a70007007f90e50029064d17b092f98078c0ee6b16a4a0e6291762f7358b52507314831060a40148326e6b16a4a0e6290620c4040290622ee6b16a4a0e6290620bad04197cc355de2d0d58a1c90a7836c11cd26000600ff11c67b9ac5a92838083104c50a14838937b9ac5a928398a41c6531239ac5a928398a41c64ea7358b52507314838b6d26f7358b52507314838c80a47358b52507314838b6fb9ac5a928398a41c64002a2a6532422110922dcd62d4941cc520d96307b9ac5a928398a41882052480520c413ee6b16a4a0e68c80310605201483104fa3dcd62d4941cc58c80311924020c4131f7358b525073149190062290062098a7d201484d28bdcd62d4941cc520c4102924029065dcd62d4941cc520c418c8a402906236805ee6b16a4a0e62906204548e6b16a4a0e6290620baf3cc9930e1ac3586b0d61ac3586b0d61ac3576ecc159296424664742d38003803fc47182907126e40a0fcf960406877358b525073148365e6b16a4a0e6290620bac0520ca240040520cba9068288e010148341b41a0e51180202906839f68398a22804041a0e63ef7358b525073148208061408068398a7d01484d28bdcd62d4941cc520c410291cd62d4941cc520c4da7358b525073148365f7358b52507314831062247358b5250731483105d4e6b16a4a0e6290626de6b16a4a0e6290620bad1b99d33a674ce99d33a674ce90b0e9f539b630c010791f1a4b46000203fe218a4eb113244c82cf80a4e12e6b16a4a0e6291762f7358b52507314831060a42906226f7358b5250731483104005fb06585880ee6b16a4a0e62906cb4831137358b5250731483105d6b01ac06a8da8529f5a75c24003fc0e50261c4c000401fc4104b16ec04b012b850149c25cd62d4941cc520d96906226e6b16a4a0e62906208204520c412eaedb5db6b9056a7ad1159a96e78130022c0289e4c000401fe0184

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch11v1Checked {F : Frame R 3} (h : Rules F branch11v0Rules) : Blocked F branch11v1 :=
  certified (q := branch11v1) (w := branch11v1Data) h (by decide +kernel)

def branch11v1Rules : List Pattern := branch11v0Rules ++ [branch11v1]

def branch11v2 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,16),(16,3),(16,4),(16,5)]⟩
def branch11v2Data : ℕ := 0x1cd62d4941cc520c418008a418825d0620c0bb106052ef7358b52507314831060247358b5250731483105d602906511c02029065d01067288c010148339b403398a228040419cc6d00ce629844008067314da02909a517b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cbee6b16a4a0e6290620c448e6b16a4a0e6290620ba9cd62d4941cc520c4db07b9ac5a928398a4188201239ac5a928398a41882eb55657caf95f2be57caf95f2be57c66830f29bbb5f4dc5f8692d18000807f88629ee6b16a4a0e6290620c048e6b16a4a0e6290620bac0520ca230040520cba020cc511402020cc5d00cc528880100cc52e80a426945ee6b16a4a0e62906208148e6b16a4a0e6290626df7358b525073148310400533438c06090ee6b16a4a0e62906cbee6b16a4a0e6290620c448e6b16a4a0e6290620ba9cd62d4941cc520c4db07b9ac5a928398a4188201239ac5a928398a41882eb49a9348086efb9d2b8d42c4983d2c98000803f88629ee6b16a4a0e020c4181428520e24dcd62d4941cc0188302908a41c49b9ac5a928398a41c64209040520e26d27b9ac5a928398a41c44152040520cbbdcd62d4941cc520c418091cd62d4941cc520c4175e6b16a4a0e6288201c644181071900fb9ac5a928398a4104038906038c8053e80a426a4dee6b16a4a0e6290620814a337b9ac5a928398a41882052480520c46dee6b16a4a0e62907195048e6b16a4a0e62907193a9cd62d4941cc520e2dbee6b16a4a0e6290719000ab47b9ac5a928398a41c6405239ac5a928398a41c5b654d313a42b9ac5a928398a41b2f358b5250731483106112900a418827dcd62d4941cd1900620c0a402906299f7358b525073163200c4129008310607dcd62d4941cc524640188a401883029f48052134a2f7358b52507314831040a4900a41977358b5250731483106322900a4188db9ac5a928398a4188208939ac5a928398a41882ebe3381e1394b09e13c2784f09e13c2784f09e13ba9656ab548a0d3283cd6a4003c01fe238c85c7fa7fa03c6077358b5250731483136fb9ac5a928398a41882002f7358b525073148310401534e2042041560a80a8c16e6b16a4a0e62906cbee6b16a4a0e6290620cc48e6b16a4a0e6290620bafb9ac5a928398a41c6531239ac5a928398a41c64ea7358b52507314838b6d26f7358b52507314838c80a47358b52507314838b6fb9ac5a928398a41c64002a2a6532422110922dcd62d4941cc520d979ac5a928398a41883089480520c413ee6b16a4a0e68c80310605201483104fb9ac5a928398b190062094804188263ee6b16a4a0e62923200c45200c41314fa402909a517b9ac5a928398a41882052480520cbb9ac5a928398a41883191480520c46dcd62d4941cc520c410449cd62d4941cc520c4175e2788e4d41c8390720e41c8390720e41c838e79902a250c808c48e85a70007007f88e3206ddd40c1815cd62d4941cc520c4db07b9ac5a928398a41882012060520e323eb12d896b5952da43d0267173734c40490136d2a000e007e218a0a41c49a307b9ac5a928398a4188205ac1d5f1aeaf757babdd5c1c60e3040b48b9ac5a928398a41b2fb9ac5a928398a4188301239ac5a928398a41882eb01483289001014832e8083414470080a41a0da01a0e51180202906839f40341cc611402020d0731f40341cc538880100d07314fa02909a517b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cbee6b16a4a0e6290620c448e6b16a4a0e6290620ba9cd62d4941cc520c4db07b9ac5a928398a4188201239ac5a928398a41882eb6f28b516a2d45a8b516a2d45a66c7f858f51bbb5f4dc5f8692d1800080ff886294cec82cf5f0c80029384b9ac5a928398a45df7358b5250731483104005ee6b16a4a0e6290620802a2f7358b52507314831060a42906226e6b16a4a0e6290620bafb9ac5a928398a180c404a4083100bbdcd62d4941cc52040311d203100a5dcd62d4941cc180c4029080520c9bdcd62d4941cc520c3011900520c25dee6b16a4a0e6288030c108020c302ef7358b525073148200c28400c302974052134a2f7358b52507314831040a5cd62d4941cc520c5108080520c45dcd62d4941cc520c4175e6b16a4a0e6080a418a2402906289b7358b525073142020c51201062898dbdcd62d4941cc52040311d003144c536f7358b5250101483144c040148326e6b16a4a0e100c5131484029064d49bdcd62d4941cc520e410291cd62d4941cc520e4dbee6b16a4a0e6290720800a8a994c908844248b7358b525073148365945ee6b16a4a0e6290620814810148311b7b9ac5a928398a4186123239ac5a928398a41882ebcd62d4941cd2080831448202906289f47b9ac5a928398b20806232040418a263e83dcd62d4941cc52482019102018a2629f4052137358b5250731483148202080a41977b9ac5a928398a4186723239ac5a928398a41882ea7358b5250731483136c1ee6b16a4a0e629061048c818148311b72eb4b4723b4768ed1da3b4768ed1da3b4767f0dc5742d04b85b0742d38003803fc8728014832689c8287b903c6077358b525073148bb48326e6b16a4a0e6290620ba9cd62d4941cc520c4db0290622ec5dbe9b9cb23aaaa2c15113c0a50846130003007f1883351751738f38c15015182dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c4100573c07504981e303b9ac5a928398a41b2d20c9b9ac5a928398a41882eb12f897c2da16d03d7e23eb01e00db0473498000801f886293dcd62d4941cc520e2182902029065dee6b16a4a0e6290620c04802907109b7358b52507314401c4302010710c0db9ac5a928398a4100710900710c0a6d01484d393dcd62d4941cc520c41029464f7358b52507314831040a4080a4188da937b9ac5a928398a41c4205239ac5a928398a41c5b7dcd62d4941cc520e2100151532992110884916e6b16a4a0e62906cbcd62d4941cc520c418449cd62d4941cc520c4175e6b16a4a0e68840418a44101483148fa3dcd62d4941cc58840311902020c5231f7358b525073149108062208062918a7d01484dcd62d4941cc520c5108082029065dcd62d4941cc520c419c49cd62d4941cc520c417539ac5a928398a4189b6017b9ac5a928398a41881152060520c46dc7b4ad0c8d71ae35c6b8d71ae35c6b8d71adf6b665d0b412e1711d0b4e000e00ff11c67dfefa0b5615cd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c4100549549508105582a02a305b9ac5a928398a41b2d20e25dcd62d4941cc520c4175c5dbe1b63b63aeaa71a590eb0d10846130003003f10c50029064dee6b16a4a0e6290620c04802906809b40520ca240040520cba9068288e010148341b41a0e51180202906839f680c0a22804041a0e63ed0181444008068398a7d01484dee6b16a4a020290628c808e6b16a4a020290626d39ac5a928080a41b2d20d05dcd62d4941cc520c417586eee5dcbb9772ee5dcbb9772dc192ad550c8dd0f93923e34968c000407fc431400a41937b9ac5a92838604188050a00a419347e51c1c7069110aec2bb01e003e387b9ac5a928398a45da41937358b5250731483105d60f7358b52507314831040c59d024880ae6b16a4a0e6290626d814831174eab3aace113844d1f30b03ca0e8017204c3898000801f84419480d155429cfb2029384b9ac5a928398a41b2d20c44dcd62d4941cc520c4175a9b7536ea33d467a89150a9527010901de0289e4c000400fc0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch11v2Checked {F : Frame R 3} (h : Rules F branch11v1Rules) : Blocked F branch11v2 :=
  certified (q := branch11v2) (w := branch11v2Data) h (by decide +kernel)

def branch11v2Rules : List Pattern := branch11v1Rules ++ [branch11v2]

def branch11v3Data : ℕ := 0x107b9ac5a928398a41882012f7358b525073148310602507b9ac5a928398a4188206af7358b5250731483106025b0f64880ae6b16a4a0e6290620b8a483f7358b5250731483106025b33f09d215cd62d4941cc520c4170c9074dc881a068a0ee6b16a4a0e6290620b8a38383dcd62d4941cc520c410096fe43854a0ae6b16a4a0e6290620b8a40383dcd62d4941cc520c410094661140b5615cd62d4941cc520c4170c8075627d838070b0ee6b16a4a0e6290620b8a303

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch11v3Checked {F : Frame R 3} (h : Rules F branch11v2Rules) : Blocked F local11 :=
  certified (q := local11) (w := branch11v3Data) h (by decide +kernel)

theorem step11 {F : Frame R 3} (r0 : Rules F prior11) : Blocked F local11 := by
  have r1 : Rules F branch11v0Rules := r0.expand (branch11v0Checked r0)
  have r2 : Rules F branch11v1Rules := r1.expand (branch11v1Checked r1)
  have r3 : Rules F branch11v2Rules := r2.expand (branch11v2Checked r2)
  exact branch11v3Checked r3

def prior12 : List Pattern := prior11 ++ [local11]

/- A second penultimate giving the same terminal is incompatible with each of three possible chords. -/
def local12 : Pattern := ⟨17,[(1,3),(2,16),(16,0)]⟩
def branch12v0Data : ℕ := 0x83dcd62d4941cc520c410115ee6b16a4a0e629062801680290622ee6b16a4a0e62840418a04314004dcd62d4941cc520403140862800a5dee6b16a4a0e10148314008029064dee6b16a4a0e60808314028029064d393dcd62d4941cc520e21029527b9ac5a928398a41c42052040520e26d013dcd62d4941cc520e2102902029065d383dcd62d4941cc520c410291cd62d4941cc520c4dbcd62d4941cc2080838c88202907191f7358b525073144100e322080838c8c7dcd62d4941cc5208201c48201c64629f405213526f7358b52507314831040a47358b5250731483136fb9ac5a928398a41882002a2a6532422110922dcd62d4941cc520d9600290713683dcd62d4941cc520c410111cd62d4941cc520c4175d17816c0cd59ab3566acd59ab3566acd59ab15decb5b6866e8ca0e85a70007007f10c53a66ea05ab0ae6b16a4a0e6290716df7358b5250731483884005ee6b16a4a0e6290710802a25e25c4082ac15015182dcd62d4941cc520d96307b9ac5a928398a41882052040520c46dcd62d4941cc58840314082314005dcd62d4941cc524420188823140053680a426c5ee6b16a4a0e629062801481014832e93dcd62d4941cc520c4102d404f7358b52507314838840a4080a41974a0f7358b52507314831040a47358b5250731483136f358b5250730820290712800a41c427dcd62d4941cc5104041c4a0020e2131f7b9ac5a928398a4104030a4003884c53e80a426f7358b5250731483104005393dcd62d4941cc520c410291cd62d4941cc520c4db2a6989d215cd62d4941cc520d96002907136f7358b52507314831040347358b5250731483105d6bdcf7896f35a7acc5685189007a5930003007f10c532c658bf77ec2704e58b7358b5250731483136f358b525073148310411208c5026943a6b1246923457a0d903c79e07e8239a4c000c00fe238c00a41937b9ac5a928080a418a110239ac5a928080a4189b602906512002029065d01068288e010148341b40341ca230040520d073e8068398c22804041a0e63e8068398a71100201a0e629f4052137b9ac5a928080a418a320239ac5a928080a4189b4e6b16a4a0202906cb00148341b41ee6b16a4a0e62906208088e6b16a4a0e6290620bace288310620c4188310620c417f0ea9abaff544a28d217e1a4b46000203fe218a00520c9b2798c8c2a15f809ad12e6b16a4a0e6291769064d17b9ac5a928398a4188205a8c1ee6b16a4a0e62906208148e6b16a4a0e6290626df7358b525073400418829401483104dbdcd62d4941cc58006209d0041882636e6b16a4a0e6292001882401882629b460f7358b52507314831040a47358b5250731483136fb9ac5a92839a0020c414a00a418826dee6b16a4a0e62c003104e8020c4131b7358b525073149000c41200c41314db9ac5a9283c003104c52100a41937b9ac5a928398a41c600029c9ee6b16a4a0e62907180148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb283dcd62d4941cc520c410291cd62d4941cc520c4dbee6b16a4a0e68c003104e9001483104fb9ac5a928398b180062094004188263ef7358b525073149180067480062098a7d001484d08bdcd62d4941cc520c4102920029065d17b9ac5a928398a4188205a400520c46dcd62d4941cc520c410449cd62d4941cc520c4175bbb1bde1b405848fd1199f2361e964c000c01fe238c00a41937b9ac5a92880083104c50a00a4193752dc7b8c5b8435897358b525073148bb4832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c4175b17b17a6b9ed96f8f61651500d10846130001007f18a13dcd62d4941cc520e300014e4f7358b52507314838c00a47358b52507314838b6ca9a6274857358b525073148365941ee6b16a4a0e62906208148e6b16a4a0e6290626df7358b5250734600188274800a418827dcd62d4941cc58c003104a0020c4131f7358b525073149180062280062098a7d001484d08bdcd62d4941cc520c4102920029065d17b9ac5a928398a4188205a400520c46dcd62d4941cc520c410449cd62d4941cc520c4175bb11a9df33b57a8fd1199f2361e964c000c01fe238c00a41937b9ac5a92880083104c50a00a41937358b5250780062098a420148326963cb1e58e77e0ab855c1c607468f7358b525073148bb4832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c4175b4b5a5abd556ca7751d42de15a06d8239a4c000401fe0284bac5bec066d0ae6b16a4a0e6290626de6b16a4a0e6290620bae6e99ba65f397ce51590b3136c4301ca04c3898000801f8441907b9ac5a928398a41882022d0e409300d9c15cd62d4941cc520c4171480707b9ac5a928398a41882022d4a409300d9c15cd62d4941cc520c4170c807b13eb940220088e0ee6b16a4a0e6290620b8a303

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch12v0Checked {F : Frame R 3} (h : Rules F prior12) : Blocked F local12 :=
  certified (q := local12) (w := branch12v0Data) h (by decide +kernel)

theorem step12 {F : Frame R 3} (r0 : Rules F prior12) : Blocked F local12 := by
  exact branch12v0Checked r0

def prior13 : List Pattern := prior12 ++ [local12]

def local13 : Pattern := ⟨17,[(1,4),(2,16),(16,0)]⟩
def branch13v0 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,4),(1,5),(2,16),(3,16),(16,0),(16,4),(16,5)]⟩
def branch13v0Data : ℕ := 0x80a419747b9ac5a928398a2080703204041c0bb9ac5a928398a410403810403814ba02909a517b9ac5a928398a41882052c5ee6b16a4a0e629062801480290622ebdcd62d4941cc520c5002d00520c45d5ee6b16a4a0e6080628116802906289b418a2636c51314dbdcd62d494040520c5130100520c9b9ac5a92838403144c52100a419362f7358b52507314831400a4014831175ee6b16a4a0e629062801680290622eaf7358b52507304031408b401483144da0c5131b62898a6dee6b16a4a0202906289808029064dcd62d4941c2018a2629080520c9a937b9ac5a928398a41c8205239ac5a928398a41c9b7dcd62d4941cc520e4100151532992110884916e6b16a4a0e62906cb28bdcd62d4941cc520c410290202906236941ee6b16a4a0e6290620814810148311b45ee6b16a4a0e69040314168101483144fa0f7358b525073164100c4b408083144c7dee6b16a4a0e62924100ce8100c51314fa02909b27b9ac5a928398a418a0052040520cba6f7358b52507314831040b47358b5250731483136fb9ac5a928398a4184124204a418a06db56a64c38750ea1d43a8750ea1d43a8750e9d8b2854aa35069661d0b4e000e00ff21ca00520c9a10df3dd800f181dcd62d4941cc522ed20c9a4f7358b52507314831040b47358b5250731483136d20c502eb9bb1baa0a1e9ff9e115f14a0a30846130003007f18832937b9ac5a928398a41c8205239ac5a928398a41c9b7dcd62d4941cc520e4100151532992110884916e6b16a4a0e62906cb28bdcd62d4941cc520c410290202906236941ee6b16a4a0e6290620814810148311b45ee6b16a4a0e69040314168101483144fa0f7358b525073164100c4b408083144c7dcd62d4941cc52482018882018a2629f40521364f7358b52507314831400a4080a41974dee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e6290620824412906281b6cba852e6184308610c2184308610c21843074ec7950288410584742d38003803fc87280148326a2c4f926eb3753d41ea0f507a83d40239a4dcd62d4941cc522ed20c9a4f7358b52507314831040b47358b5250731483136d20c502ebdd5cead7f63db0f58002d21540568239a4c000c01fc220cc5462a308d84602d0169a2dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c41005677c1dc097020343b9ac5a928398a41b2c5ee6b16a4a0e6290620816a307b9ac5a928398a4188205239ac5a928398a4189b6bdcd62d4941cd000c4122d00520c413683104c6d882629b7358b5250780062098a420148326f7358b52507314838c0005393dcd62d4941cc520e300291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96507b9ac5a928398a4188205239ac5a928398a4189b79ac5a92839a3000c4121400520c413ee6b16a4a0e62c60018825001062098fbdcd62d4941cc52460019d2001882629f4005213422f7358b52507314831040a4800a419745ee6b16a4a0e6290620816900148311b7358b525073148310411281483104dad844272cc614d2173f65dc7987a5930003007f88e30029064dee6b16a4a20020c4131428029064dc975b6b616e10d625cd62d4941cc522ed20c9a0f7358b52507314831040b401483117520c412ea06a0695a8d88b989b1371220a30846130001007f18a12b169a00c1815cd62d4941cc520c4db07b9ac5a928398a4188202204a41c0ba76e9dba7519d466d4998264830941170261c4c000400fc4314

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch13v0Checked {F : Frame R 3} (h : Rules F prior13) : Blocked F branch13v0 :=
  certified (q := branch13v0) (w := branch13v0Data) h (by decide +kernel)

def branch13v0Rules : List Pattern := prior13 ++ [branch13v0]

def branch13v1 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,4),(1,5),(2,16),(16,0)]⟩
def branch13v1Data : ℕ := 0x1183dcd62d4941cc520c410295ee6b16a4a0e629062801680290622ee6b16a4a0e6080a418a0402906281b418a0636c50314daf7358b52507314831400b4014831177358b525073040520c50201483140da0c5031b62818a6dcd62d4941c2018a0629080520c9bdcd62d4941cc520e210014e4f7358b52507314838840a47358b52507314838b6ca9a6274857358b5250731483658c1ee6b16a4a0e6290620814810148311b7358b525073442020c502080a418a07dcd62d4941cc58840314082020c5031f7b9ac5a928398a4884033a0403140c53e80a426c5ee6b16a4a0e629062801481014832e93dcd62d4941cc520c4102d1cd62d4941cc520c4dbee6b16a4a0e6290610450812906281b5ad87eed99c2ba46e87ccf8f80f4b26000600ff11c600520c9bdcd62d494040418a0628500520c9b916b3d662dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da418a05d3e33e32ed1fb1bd1802be294146108c26000200fe31067b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c410290202906236e6b16a4a0e68840418a04101483140fb9ac5a928398b10806281040418a063ee6b16a4a0e62922100c44100c50314fa02909b17b9ac5a928398a418a0052040520cba4f7358b52507314831040b47358b5250731483136f358b525073148310411209483140dad1c35758cb9582324346687987a5930003007f88e30029064dee6b16a4a02020c5031428029064dcd62d4941c2018a0629080520c9a2d916c8b61d242ae15707181d1a3dcd62d4941cc522ed20c9a2f7358b52507314831040b47358b5250731483136d20c502ea22d1167953519994c502d21540568239a4c000401fc220ca8652a8066d0ae6b16a4a0e6290626de6b16a4a0e62c00310484020c412ee6b16a4a0e629200188240188252eaf7358b52507340031048b4014832680a41977b9ac5a9283984100e041a040520e06d1ee6b16a4a0e6288201c0c810107031b7358b525073148208070208070314da02909a517b9ac5a928398a4188205239ac5a928398a4189b7dcd62d4941cc520c410014cd0e3018243b9ac5a928398a41b2c5ee6b16a4a0e62906208168e6b16a4a0e6290626d83dcd62d4941cc520c4101102520e05d31662ca8854ea197b173403e43d2c98000803f8862907b9ac5a928398a4188206a8c1ee6b16a4a0e6290620814af7358b52507314831400b59ccbe11f23e2f45e8640c8b1ee6b16a4a0e629062690107183dcd62d4941cc520c410295ee6b16a4a0e6290628016a307b9ac5a928398a4188205283dcd62d4941cc520c410355ee6b16a4a0e6290628016a029065dcd62d4941cc20807029082029070368f7358b525073144100e06408083818db9ac5a928398a410403810403818a6d01484d28bdcd62d4941cc520c410291cd62d4941cc520c4dbee6b16a4a0e6290620800a6687180c121dcd62d4941cc520d962f7358b52507314831040b47358b5250731483136c1ee6b16a4a0e629062080881290702e98130251c2a750cbd8b9a01f21e964c000401fc4314cc7806d25a4b4952c2cac6b9ac5a928398a4189a5041f4abe53e53b438782a305b9ac5a928398a4189a6041ce4f7358b52507314838c00a549ee6b16a4a0e6290718014810148389b41ee6b16a4a0e629071105481014832e80a41c4da4f7358b52507308201c60b4080a41c647dcd62d4941cc5104038c082020e3231f7358b525073148208071208071918a7d01484d49bdcd62d4941cc520c410291cd62d4941cc520c4dbee6b16a4a0e6290620800a8a994c908844248b7358b5250731483659bdcd62d4941cc520c4102d1cd62d4941cc520c4db07b9ac5a928398a4188202204a41c606d982ed55ba734e69cd39a734e69cd39a734e658432768e710996c1d0b4e000e00fe218a721d7e0b5615cd62d4941cc520e2dbee6b16a4a0e6290718000bdcd62d4941cc520e3000543643608105582a02a305b9ac5a928398a41b2ca0f7358b52507314831040a507b9ac5a928398a41c44152040520cba02907136e6b16a4a0e6104041c6041014838c0fb9ac5a928398a2080718104041c6063ee6b16a4a0e62904100e24100e30314fa02909bdcd62d4941cc520c410014e4f7358b52507314831040a47358b5250731483136ca9a6274857358b52507314836593dcd62d4941cc520c4102d1cd62d4941cc520c4db07b9ac5a928398a4188202204a41c606d51a63ca584eea595b1334a3f83d2c98001803f886298a3145c6b8c138272c5b9ac5a928398a4189b79ac5a928398b18006209400418826dcd62d4941cc524600188a001882536800a426845ee6b16a4a0e629062081490014832e8bdcd62d4941cc520c4102d2002906236e6b16a4a0e62906208224e6b16a4a0e6290620bac99936c3451a28b304a62370d984bc11cd260006007f11c600520c9a0290683680a4194480080a41974041a0a238040520d06d00d07288c010148341cfa01a0e6308a0101068398fa01a0e629c44008068398a7d01484d28bdcd62d4941cc520c410291cd62d4941cc520c4da7358b5250731483658bdcd62d4941cc520c4102d1cd62d4941cc520c4db07b9ac5a928398a4188202204a41a206d31e52ca594b29652ca594b2962e40e776d8d832ee3fa558692d1800080ff886280148326f7358b5250780083104a140148326a0827a89ea18bb181860603c007c70f7358b525073148bb4832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c4175803f007d5652aca54aca7880c1816e01de0289e4c000400fe0284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch13v1Checked {F : Frame R 3} (h : Rules F branch13v0Rules) : Blocked F branch13v1 :=
  certified (q := branch13v1) (w := branch13v1Data) h (by decide +kernel)

def branch13v1Rules : List Pattern := branch13v0Rules ++ [branch13v1]

def branch13v2Data : ℕ := 0x41ee6b16a4a0e6290620808a307b9ac5a928398a4188205239ac5a928398a4189b79ac5a92839a00290620900a418826dcd62d4941cc5800620908041882636e6b16a4a0e6292001882401882629b460f7358b52507314831040a47358b5250731483136f358b525073400520c41201483104db9ac5a928398b000c41210083104c6dcd62d4941cc524003104803104c536e6b16a4a0f000c4131484029064dee6b16a4a0e6290718000a727b9ac5a928398a41c6005239ac5a928398a41c5b654d313a42b9ac5a928398a41b2ca0f7358b52507314831040a47358b5250731483136f358b5250734600188242800a418827dcd62d4941cc58c003104a0020c4131f7b9ac5a928398a48c0033a4003104c53e800a426845ee6b16a4a0e629062081490014832e8bdcd62d4941cc520c4102d2002906236e6b16a4a0e62906208224e6b16a4a0e6290620badd88d4ef9a02c247e88ccf91b0f4b26000600ff11c600520c9bdcd62d49440041882628500520c9ba6ededbc2dc21ac4b9ac5a928398a45da419341ee6b16a4a0e629062081680290622ee6b16a4a0e6290620bad8458452e4f1cb54788b28a80688423098000803f8c509ee6b16a4a0e6290718000a727b9ac5a928398a41c6005239ac5a928398a41c5b654d313a42b9ac5a928398a41b2ca0f7358b52507314831040a47358b5250731483136f358b5250734600188242800a418827dcd62d4941cc58c003104a0020c4131f7358b525073149180062280062098a7d001484d08bdcd62d4941cc520c4102920029065d17b9ac5a928398a4188205a400520c46dcd62d4941cc520c410449cd62d4941cc520c4175ba7195dcb3b57a8fd1199f2361e964c000c01fe238c00a41937b9ac5a92880083104c50a00a41937358b5250780062098a420148326959cace5667790ab855c1c607468f7358b525073148bb4832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c4175b3c59e2b99553a6d51842de15a06d8239a4c000401fe028483dcd62d4941cc520c4103941ee6b16a4a0e6290620818a2f7358b52507314831040b507b9ac5a928398a4188205ac4fe27c3ea1980cc04ec2760de040b48b9ac5a928398a4189a4005c1ee6b16a4a0e6290620808b30e090019b42b9ac5a928398a41882e2900e0f7358b5250731483104045a7404800cda15cd62d4941cc520c4170c807b6ed888100080d0ee6b16a4a0e6290620b8a303

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch13v2Checked {F : Frame R 3} (h : Rules F branch13v1Rules) : Blocked F local13 :=
  certified (q := local13) (w := branch13v2Data) h (by decide +kernel)

theorem step13 {F : Frame R 3} (r0 : Rules F prior13) : Blocked F local13 := by
  have r1 : Rules F branch13v0Rules := r0.expand (branch13v0Checked r0)
  have r2 : Rules F branch13v1Rules := r1.expand (branch13v1Checked r1)
  exact branch13v2Checked r2

def prior14 : List Pattern := prior13 ++ [local13]

def local14 : Pattern := ⟨17,[(1,6),(2,16),(16,0)]⟩
def branch14v0Data : ℕ := 0xf7358b5250731483104035183dcd62d4941cc520c410291cd62d4941cc520c4dbcd62d4941cd00148310480520c4136e6b16a4a0e62c00418824020c4131b7358b525073149000c41200c41314da307b9ac5a928398a4188205239ac5a928398a4189b79ac5a92839a00290620900a418826dcd62d4941cc5800831048041882636e6b16a4a0e6292001882401882629b7358b5250780062098a420148326f7358b52507314838c0005393dcd62d4941cc520e300291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96507b9ac5a928398a4188205239ac5a928398a4189b79ac5a92839a300106209400520c413ee6b16a4a0e62c60018825001062098fbdcd62d4941cc52460019d2001882629f4005213422f7358b52507314831040a4800a419745ee6b16a4a0e6290620816900148311b7358b52507314831041127358b5250731483105d6ec46a77cd016123f44667c8d87a5930003007f88e30029064dee6b16a4a20020c4131428029064dd376f6de16e10d625cd62d4941cc522ed20c9a0f7358b52507314831040b4014831177358b5250731483105d6c22c2297278e5aa3c459454034421184c000401fc6284f7358b52507314838c0005393dcd62d4941cc520e300291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96507b9ac5a928398a4188205239ac5a928398a4189b79ac5a92839a300106209400520c413ee6b16a4a0e62c60018825001062098fb9ac5a928398a48c003114003104c53e800a426845ee6b16a4a0e629062081490014832e8bdcd62d4941cc520c4102d2002906236e6b16a4a0e62906208224e6b16a4a0e6290620badd38caee59dabd47e88ccf91b0f4b26000600ff11c600520c9bdcd62d49440041882628500520c9b9ac5a9283c003104c52100a41934ace5672b33bc855c2ae0e303a347b9ac5a928398a45da419341ee6b16a4a0e629062081680290622ee6b16a4a0e6290620bad9e2cf15ccaa9d36a8c216f0ad036c11cd26000200ff01427b9ac5a928398a4188201ab9a0228066d0ae6b16a4a0e6290620b8a403f7358b525073148310403581b04500cda15cd62d4941cc520c4170c80790fc5c0100080d0ee6b16a4a0e6290620b8a303

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch14v0Checked {F : Frame R 3} (h : Rules F prior14) : Blocked F local14 :=
  certified (q := local14) (w := branch14v0Data) h (by decide +kernel)

theorem step14 {F : Frame R 3} (r0 : Rules F prior14) : Blocked F local14 := by
  exact branch14v0Checked r0

def prior15 : List Pattern := prior14 ++ [local14]

/- The indegree and outdegree hypotheses now rule out the second penultimate. -/
def sameEnd : Pattern := ⟨17,[(2,16),(16,0)]⟩
def proofDatacommon : ℕ := 0x41ee6b16a4a0e629062081ca0f7358b52507314831040d507b9ac5a928398a418820628bdcd62d4941cc520c4102d41ee6b16a4a0e6290620816a378ddda7697d4812030c665117358b5250731483134a00b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem stepcommon {F : Frame R 3} (hrs : Rules F prior15) : Blocked F sameEnd :=
  certified (w := proofDatacommon) (q := sameEnd) hrs (by decide +kernel)

def prior16 : List Pattern := prior15 ++ [sameEnd]

/- Eliminate the final long jump from the penultimate vertex. -/
def local15 : Pattern := ⟨16,[(1,6)]⟩
def branch15v0 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(1,3),(1,6)]⟩
def branch15v0Data : ℕ := 0x1ee6b16a4a0e60148310528520c412e83104c5d882629740520ca240040520cba020d0511c02029068368068394460080a41a0e7d00d073184500808341cc7dee6b16a4a0e62904100c28100d07314fa02909a307b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb07b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c4100d1cd62d4941cc520c417592b131ff3ab6a6b415c1c72401e964c000007fc431480a4194470080a419740419ca230040520ce6d00ce6288a010106731b7b9ac5a928398a4104030a0403398a6d01484d183dcd62d4941cc520c410291cd62d4941cc520c4da7358b52507314836583dcd62d4941cc520c4102d1cd62d4941cc520c4dbee6b16a4a0e62906208068e6b16a4a0e6290620bac287bee45a1ac555a6f08a86f591000000ff10c53dcd62d4941c04188262850a41c09a4f7358b52507314838440b47358b5250731483836fb9ac5a928398a41c220029c9ee6b16a4a0e62907088148e6b16a4a0e6290706d9534c4e90ae6b16a4a0e62906cbee6b16a4a0e684403104e9101483104fb9ac5a928398b088062094404188263ee6b16a4a0e62921100c45100c41314fa202909a307b9ac5a928398a41882052440520cba0f7358b52507314831040b4880a4188db9ac5a928398a4188208139ac5a928398a41882eb74e963be676af51fa2333e46c3d2c98001803fc07082907026f7358b52507314838464647358b5250731483845d4e6b16a4a0e6290706df7358b5250731483808204080a41977358b52507104c520e002080a41c0db9ac5a928398410148381040520e073e8f7358b525073144100e0640808381cc7dee6b16a4a0e62904100c28100e07314fa02909a517b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb17b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c4100d0262907036af540680d01a0340680d01a034064440a706c01741f72a034968c000403fc4314da97901c0385877358b525073148365f7358b525073400418829401483104dbdcd62d4941cc58006209d0041882636e6b16a4a0e6292001882401882629b7358b5250780062098a420148326f7358b52507314838c0005393dcd62d4941cc520e300291cd62d4941cc520e2db2a6989d215cd62d4941cc520d964f7358b52507314838c00b47358b52507314838b6fb9ac5a92839a3000c413a400520c413ee6b16a4a0e62c60018825001062098fbdcd62d4941cc52460019d2001882629f4005213422f7358b52507314831040a4800a419745ee6b16a4a0e6290620816900148311b7358b52507314831041127358b5250731483105d6ec46a786d016123f44667c8d87a5930003007f88e30029064dee6b16a4a20020c4131428029064dd376f6de16e10d625cd62d4941cc522ec1ee6b16a4a0e62906208188029064d07b9ac5a928398a4188205a00a4188bb9ac5a928398a41882eb1ed8f6ab554ae9d94b007502b40db0473498000803fc0709902c47623a4d804d6897358b5250731483658b1e2c778019a6018006070b7358b525073148bb07b9ac5a928398a4188206214831137b9ac5a9283980520c414a1483104ba0c4131762098a5d01483289001014832ea41a0a238040520d06d068394460080a41a0e7da0e6288a0101068398fbdcd62d4941cc5208201850201a0e629f405213460f7358b52507314831040a47358b52507314831369cd62d4941cc520d960f7358b52507314831040b47358b5250731483136f358b5250731483105d616be4732d257d2774be5b86387a593000001ff10c5202906511c02029065d483394460080a419cda0ce6288a010106731b7b9ac5a928398a4104030a0403398a6d01484d183dcd62d4941cc520c410291cd62d4941cc520c4da7358b52507314836583dcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c4175f0377cb2e198e4b568b3199444000003fc4314f7358b5250701062098a14290702693dcd62d4941cc520e1102d1cd62d4941cc520e0dbee6b16a4a0e6290708800a727b9ac5a928398a41c2205239ac5a928398a41c1b654d313a42b9ac5a928398a41b2fb9ac5a92839a1100c413a440520c413e8f7358b525073161100c46488083104c7dcd62d4941cc524220188a201882629f4405213460f7358b52507314831040a4880a419741ee6b16a4a0e6290620816910148311b7358b52507314831021127358b5250731483105d6ee53578ed115ea3f44667c8d87a5930003007f80e10520e04dee6b16a4a0e6290708c8c8e6b16a4a0e6290708ba9cd62d4941cc520e0dbee6b16a4a0e629070100081014832ee6b16a4a0e2098a41c00410148381b7358b5250730820290702080a41c0e7d1ee6b16a4a0e6288201c0c8101070398fbdcd62d4941cc5208038210201c0e629f4052134a2f7358b52507314831040a47358b52507314831369cd62d4941cc520d962f7358b52507314831040b47358b5250731483136cc520e06d47a52ca594b29652ca594b29652c2c75cc9d5228c3363d0692d18000807f886299e2c4038070b0ee6b16a4a0e62906cbee6b16a4a0e6800831052802906209b7b9ac5a928398b000c413a0083104c6dee6b16a4a0e6292001890801882629b7358b5250780062098a420148326f7358b52507314838c0005393dcd62d4941cc520e300291cd62d4941cc520e2db2a6989d215cd62d4941cc520d964f7358b52507314838c00b47358b52507314838b6fb9ac5a92839a3000c413a400520c413e8f7358b525073163000c46480083104c7dee6b16a4a0e62923000ce9000c41314fa002909a117b9ac5a928398a41882052400520cba2f7358b52507314831040b4800a4188db9ac5a928398a4188118139ac5a928398a41882eb78639bcc692b091fa2333e46c3d2c98001803fc47180148326f7358b5251001062098a140148326eadb9f738b7086b12e6b16a4a0e6291760f7358b52507314831040c4014832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c41758cfc67d5c6a654f3a5a43a815a06d8239a4c000401fe0384c5ee12709321e026b44b9ac5a928398a41b2c3650d93aa6cb080c0030385b9ac5a928398a45df7358b525073148310400507b9ac5a928398a4188206214831137acf12202b9ac5a928398a41b2d20c44dcd62d4941cc520c4175930e44a90ae40d08700e3032407c70f0000007f10413dcd62d4941cc520c410014c6931a4b752dd018a03700dce1ae6b16a4a0e62906cb4831137358b5250731483105d658fcaa6950f29a53b180eb01a20211e3c000001fc0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch15v0Checked {F : Frame R 3} (h : Rules F prior16) : Blocked F branch15v0 :=
  certified (q := branch15v0) (w := branch15v0Data) h (by decide +kernel)

def branch15v0Rules : List Pattern := prior16 ++ [branch15v0]

def branch15v1 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(1,4),(1,6)]⟩
def branch15v1Data : ℕ := 0x520c41280c0520c412e83104c5d882629740520ca240040520cba020d0511c02029068368068394460080a41a0e7d00d073184500808341cc7dee6b16a4a0e62904100c28100d07314fa02909a307b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb07b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c4100d1cd62d4941cc520c417592b131ff3ab6a6b415c1c72401e964c000007fc431480a4194470080a419740419ca230040520ce6d00ce6288a010106731b7b9ac5a928398a4104030a0403398a6d01484d183dcd62d4941cc520c410291cd62d4941cc520c4da7358b52507314836583dcd62d4941cc520c4102d1cd62d4941cc520c4dbee6b16a4a0e62906208068e6b16a4a0e6290620bac287bee45a1ac555a6f08a86f591000000ff10c53dcd62d4941c04188262850a41c09a4f7358b52507314838440b47358b5250731483836fb9ac5a928398a41c220029c9ee6b16a4a0e62907088148e6b16a4a0e6290706d9534c4e90ae6b16a4a0e62906cbcd62d4941cd088062090a202906209f7358b525073161100c41288083104c7dcd62d4941cc524220188a201882629f4405213460f7358b52507314831040a4880a419741ee6b16a4a0e6290620816910148311b7358b52507314831041027358b5250731483105d6e7527772ced5ea3f44667c8d87a5930003007f80e10520e04dee6b16a4a0e6290708c8c8e6b16a4a0e6290708ba9cd62d4941cc520e0dbee6b16a4a0e629070104081014832ef7358b5250710483800a04080a41c0db9ac5a928398410148381040520e073e8f7358b525073144100e0640808381cc7dee6b16a4a0e62904100c28100e07314fa02909a517b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb17b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c4100d0262907036aff41a83506a0d41a83506a0d41a4440a706c01741f72a034968c000403fc4314db37a41c0385877358b525073148365e6b16a4a0e6800a41882402906209b7358b525073160018824201062098db9ac5a928398a480062090062098a6dcd62d4941e001882629080520c9bdcd62d4941cc520e300014e4f7358b52507314838c00a47358b52507314838b6ca9a6274857358b52507314836593dcd62d4941cc520e3002d1cd62d4941cc520e2dbcd62d4941cd180062090a002906209f7358b525073163000c41280083104c7dee6b16a4a0e62923000ce9000c41314fa002909a117b9ac5a928398a41882052400520cba2f7358b52507314831040b4800a4188db9ac5a928398a4188208939ac5a928398a41882eb74e32bbe680b091fa2333e46c3d2c98001803fc47180148326f7358b5251001062098a140148326e91b676c8b7086b12e6b16a4a0e6291760f7358b52507314831040d4014832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c41758f1c78d58ca4d4ea256c3a815a06d8239a4c000401fe0384c79e1ff0ff262026b44b9ac5a928398a41b2c57115c3be2ccb80c0030385b9ac5a928398a45d83dcd62d4941cc520c410350a41889a9062094060290620974188262ec41314ba02906512002029065d483414470080a41a0da0d07288c010148341cfb41cc511402020d0731f7b9ac5a928398a4104030a040341cc53e80a4268c1ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c1ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e6290620bac2d7c8e65a4afa4ee97cb70c70f4b26000003fe218a40520ca238040520cba9067288c010148339b419cc511402020ce636f7358b525073148208061408067314da02909a307b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb07b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882ebe06ef965c331c96ad166332888000007f88629ee6b16a4a0e020c4131428520e04d27b9ac5a928398a41c2205a39ac5a928398a41c1b7dcd62d4941cc520e110014e4f7358b52507314838440a47358b5250731483836ca9a6274857358b525073148365e6b16a4a0e68440310485101483104fa3dcd62d4941cc58440311922020c4131f7358b525073149088062288062098a7d101484d183dcd62d4941cc520c4102922029065d07b9ac5a928398a4188205a440520c46dcd62d4941cc520c408449cd62d4941cc520c4175baf4c1e134457a8fd1199f2361e964c000c01fe038414838137b9ac5a928398a41c2323239ac5a928398a41c22ea7358b5250731483836fb9ac5a928398a41c04002040520cbbdcd62d4941c4120e002810202907036e6b16a4a0e61040520e0410148381cfa3dcd62d4941cc51040381902020e0731f7b9ac5a928398a41007042040381cc53e80a426945ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c5ee6b16a4a0e62906208168e6b16a4a0e6290626d98a41c0da91caa9552aa554aa9552aa554aa858eb993aa451866c7a0d25a3000100ff10c533ed8d0700e161dcd62d4941cc520d979ac5a92839a00290620900a418826dcd62d4941cc5800620908041882636f7358b525073149000c48400c41314db9ac5a9283c003104c52100a41937b9ac5a928398a41c600029c9ee6b16a4a0e62907180148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb27b9ac5a928398a41c6005a39ac5a928398a41c5b79ac5a92839a3000c4121400520c413e8f7358b525073163000c46480083104c7dee6b16a4a0e62923000ce9000c41314fa002909a117b9ac5a928398a41882052400520cba2f7358b52507314831040b4800a4188db9ac5a928398a4188118139ac5a928398a41882eb772373c7692b091fa2333e46c3d2c98001803fc47180148326f7358b5251001062098a140148326ea3b8b710b7086b12e6b16a4a0e6291760f7358b52507314831040d4014832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c41758cac6555a8a5b4f125903a815a06d8239a4c000401fe0384c5760eb075214026b44b9ac5a928398a41b2c3470d1ba88ca900c0030385b9ac5a928398a45df7358b525073148310400507b9ac5a928398a4188206a14831137acf12202b9ac5a928398a41b2d20c44dcd62d4941cc520c4175921a43b90723fe08700e3032407c70f0000007f10413dcd62d4941cc520c410014bef2fbcafb2be818a03700dce1ae6b16a4a0e62906cb4831137358b5250731483105d6552ca5a9477287539300eb01a20211e3c000001fc0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch15v1Checked {F : Frame R 3} (h : Rules F branch15v0Rules) : Blocked F branch15v1 :=
  certified (q := branch15v1) (w := branch15v1Data) h (by decide +kernel)

def branch15v1Rules : List Pattern := branch15v0Rules ++ [branch15v1]

def branch15v2 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(1,5),(1,6)]⟩
def branch15v2Data : ℕ := 0x7b9ac5a92839803104a40a1483104ba0c4131762098a5d01483289001014832e8083414470080a41a0da01a0e51180202906839f40341cc611402020d0731f7b9ac5a928398a4104030a040341cc53e80a4268c1ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c1ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b52507314831040347358b5250731483105d64ac4c7fceada9ad057071c9007a593000001ff10c5202906511c02029065d01067288c010148339b403398a228040419cc6dee6b16a4a0e62904100c28100ce629b405213460f7358b52507314831040a47358b52507314831369cd62d4941cc520d960f7358b52507314831040b47358b5250731483136fb9ac5a928398a4188201a39ac5a928398a41882eb0a1efb91686b15569bc22a1bd644000003fc4314f7358b5250701062098a14290702693dcd62d4941cc520e1102d1cd62d4941cc520e0dbee6b16a4a0e6290708800a727b9ac5a928398a41c2205239ac5a928398a41c1b654d313a42b9ac5a928398a41b2f358b5250734220188252880a418827dcd62d4941cc584403104a2020c4131f7358b525073149088062288062098a7d101484d183dcd62d4941cc520c4102922029065d07b9ac5a928398a4188205a440520c46dcd62d4941cc520c410409cd62d4941cc520c4175b9d49ddcb3b57a8fd1199f2361e964c000c01fe038414838137b9ac5a928398a41c2323239ac5a928398a41c22ea7358b5250731483836fb9ac5a928398a41c04102040520cbbdcd62d4941c41290700050202907036e6b16a4a0e61040520e0410148381cfa3dcd62d4941cc51040381902020e0731f7b9ac5a928398a4104030a040381cc53e80a426945ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c5ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b5250731483104034098a41c0dabfd06a0d41a83506a0d41a83506911029c1b005d07dca80d25a3000100ff10c536cde90700e161dcd62d4941cc520d979ac5a92839a00188252100a418826dcd62d4941cc5800831048041882636e6b16a4a0e6292001882401882629b7358b5250780062098a420148326f7358b52507314838c0005393dcd62d4941cc520e300291cd62d4941cc520e2db2a6989d215cd62d4941cc520d964f7358b52507314838c00b47358b52507314838b6f358b5250734600188252800a418827dcd62d4941cc58c003104a0020c4131f7b9ac5a928398a48c0033a4003104c53e800a426845ee6b16a4a0e629062081490014832e8bdcd62d4941cc520c4102d2002906236e6b16a4a0e62906208224e6b16a4a0e6290620badd38caef9a02c247e88ccf91b0f4b26000600ff11c600520c9bdcd62d49440041882628500520c9ba46d9db22dc21ac4b9ac5a928398a45d83dcd62d4941cc520c4103900520c9a0f7358b52507314831040b4014831177358b5250731483105d63c71e356329353a895b0ea05681b608e6930001007f80e131e787fc3fc98809ad12e6b16a4a0e62906cb15c4570ef8b32e03000c0e16e6b16a4a0e6291760f7358b52507314831040e42906226f7358b5250730062094814290620974188262ec41314ba02906512002029065d483414470080a41a0da0d07288c010148341cfb41cc511402020d0731f7b9ac5a928398a4104030a040341cc53e80a4268c1ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c1ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e6290620bac2d7c8e65a4afa4ee97cb70c70f4b26000003fe218a40520ca238040520cba9067288c010148339b419cc511402020ce636f7358b525073148208061408067314da02909a307b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb07b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882ebe06ef965c331c96ad166332888000007f88629ee6b16a4a0e020c4131428520e04d27b9ac5a928398a41c2205a39ac5a928398a41c1b7dcd62d4941cc520e110014e4f7358b52507314838440a47358b5250731483836ca9a6274857358b525073148365e6b16a4a0e684403104a5101483104fa3dcd62d4941cc58440311922020c4131f7358b525073149088062288062098a7d101484d183dcd62d4941cc520c4102922029065d07b9ac5a928398a4188205a440520c46dcd62d4941cc520c408449cd62d4941cc520c4175baf4c1e134457a8fd1199f2361e964c000c01fe038414838137b9ac5a928398a41c2323239ac5a928398a41c22ea7358b5250731483836fb9ac5a928398a41c04002040520cbbdcd62d4941c41290700050202907036e6b16a4a0e61040520e0410148381cfa3dcd62d4941cc51040381902020e0731f7b9ac5a928398a41007042040381cc53e80a426945ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c5ee6b16a4a0e62906208168e6b16a4a0e6290626d98a41c0da91caa9552aa554aa9552aa554aa858eb993aa451866c7a0d25a3000100ff10c533ed8d0700e161dcd62d4941cc520d979ac5a92839a00188252100a418826dcd62d4941cc5800831048041882636f7358b525073149000c48400c41314db9ac5a9283c003104c52100a41937b9ac5a928398a41c600029c9ee6b16a4a0e62907180148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb27b9ac5a928398a41c6005a39ac5a928398a41c5b79ac5a92839a3000c4129400520c413e8f7358b525073163000c46480083104c7dee6b16a4a0e62923000ce9000c41314fa002909a117b9ac5a928398a41882052400520cba2f7358b52507314831040b4800a4188db9ac5a928398a4188118139ac5a928398a41882eb772373c7692b091fa2333e46c3d2c98001803fc47180148326f7358b5251001062098a140148326ea3b8b710b7086b12e6b16a4a0e6291760f7358b52507314831040e4014832683dcd62d4941cc520c4102d00520c45dcd62d4941cc520c41758cac6555a8a5b4f125903a815a06d8239a4c000401fe0384c5760eb075214026b44b9ac5a928398a41b2c3470d1ba88ca900c0030385b9ac5a928398a45df7358b525073148310400507b9ac5a928398a4188207214831137acf12202b9ac5a928398a41b2d20c44dcd62d4941cc520c417592d243b90723fe08700e3032407c70f0000007f10413dcd62d4941cc520c410014c4b312cb572d5818a03700dce1ae6b16a4a0e62906cb4831137358b5250731483105d6580ca8894d3292d3aa00eb01a20211e3c000001fc0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch15v2Checked {F : Frame R 3} (h : Rules F branch15v1Rules) : Blocked F branch15v2 :=
  certified (q := branch15v2) (w := branch15v2Data) h (by decide +kernel)

def branch15v2Rules : List Pattern := branch15v1Rules ++ [branch15v2]

def branch15v3Data : ℕ := 0xf7358b5250731483104035ee6b16a4a0e6290620822bdcd62d4941cc520c4104141ee6b16a4a0e6290620816bdcd62d4941cc520c410496929af67b26484916e6b16a4a0e629062698017ee6b16a4a0e6290620806a7d2042a5057358b5250731483105c5201fb9ac5a928398a4188201ad6c810a9415cd62d4941cc520c4170c80711df8038070b0ee6b16a4a0e6290620b8a303

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch15v3Checked {F : Frame R 3} (h : Rules F branch15v2Rules) : Blocked F local15 :=
  certified (q := local15) (w := branch15v3Data) h (by decide +kernel)

theorem step15 {F : Frame R 3} (r0 : Rules F prior16) : Blocked F local15 := by
  have r1 : Rules F branch15v0Rules := r0.expand (branch15v0Checked r0)
  have r2 : Rules F branch15v1Rules := r1.expand (branch15v1Checked r1)
  have r3 : Rules F branch15v2Rules := r2.expand (branch15v2Checked r2)
  exact branch15v3Checked r3

def prior17 : List Pattern := prior16 ++ [local15]

/- The empty pattern is impossible. Its only arcs are those of the path itself. -/
def branch16v0 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,3),(1,4),(2,4),(2,16)]⟩
def branch16v0Data : ℕ := 0x8c1ee6b16a4a0e6290620814bdcd62d4941cc520c500c100520c45dee6b16a4a0e6080a41892802906281b41ee6b16a4a0e62840311048020c5031b62818a6dcd62d4941c2018a0629080520c9bdcd62d4941cc520e210014e4f7358b52507314838840a47358b52507314838b6ca9a6274857358b5250731483658c1ee6b16a4a0e6290620814810148311b41ee6b16a4a0e68840311048101483140fb9ac5a928398b10806221040418a063ee6b16a4a0e62922100c44100c50314fa02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b47358b5250731483136f358b52507314831041127358b5250731483105d6e545c7a6d296624e46c7088d87a5930003007f88e30029064dee6b16a4a0202906281808029064dcff686d016e10d625cd62d4941cc522ed20c9a2f7358b52507314831040b47358b5250731483136f358b5250731483105d6a92a928ae6b64a642c6345e034421184c000401fc220ce6b16a4a0e629062804040290622e83dcd62d4941cc50806220900418a05d8a052ef7358b5250708083140a140148326e6b16a4a0e60806281484029064d393dcd62d4941cc520e21029527b9ac5a928398a41c42052040520e26d013dcd62d4941cc520e2102902029065d383dcd62d4941cc520c410291cd62d4941cc520c4dbcd62d4941cc2080838c88202907191f7358b525073144100e322080838c8c7d00e32314fa02909a937b9ac5a928398a4188205239ac5a928398a4189b7dcd62d4941cc520c4100151532992110884916e6b16a4a0e62906cb0290712e83dcd62d4941cc520c4101920520e2136c0f6067ec518a314628c518a314628c518a2f4daab2e62c634b60e85a70007007f10c536466605ab0ae6b16a4a0e6290716df7358b5250731483884005ee6b16a4a0e6290710802a04e04c4082ac15015182dcd62d4941cc520d96307b9ac5a928398a41882052040520c46dcd62d4941cc58840311082020c5036e6b16a4a0e62922100c44100c5029b4052137358b5250731483144202080a419749ee6b16a4a0e6290620816bdcd62d4941cc520c41041787849c99e1e205b9ac5a928398a4189b79ac5a928398a4188208939ac5a928398a41882eb9788ca7b87b86c65d45a44bc24a108c260006007f11c600520c9bdcd62d494040520c508811cd62d494040520c4db01483289001014832e8083414470080a41a0da01a0e51180202906839f40341cc611402020d0731f40341cc53e80a426f7358b52501014831464047358b52501014831369cd62d494040520d960520d05d07b9ac5a928398a4188203240a41a026d1fdef3de7bcf79ef3de7bcf79cab475e8a713aa5d2ee558692d1800080ff886280148326984ca5644c51b026b44b9ac5a928398a45da419345ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b79ac5a928398a41882eb665b32d7c6be3572aac88443f80db0473498000801f84419183dcd62d4941cc520c41029460f7358b52507314831040a5ee6b16a4a0e629062806080290622eaf7358b52507304031408b401483140da0f7358b525073142018882401062818db140c536e6b16a4a0e100c5031484029064dee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188da0f7358b5250734420188824080a418a07dcd62d4941cc58840311082020c5031f7358b525073149108062208062818a7d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188208939ac5a928398a41882eb72a2e3d3694b312723638446c3d2c98001803fc47180148326f7358b5250101483140c040148326e7fb43680b7086b12e6b16a4a0e6291769064d17b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882eb55155145f35b25321631a2f01a2108c26000200fe11067b9ac5a928398a418a018200a4188bbdcd62d4941cc100c5024100520c503683dcd62d4941cc50806220900418a0636c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c41029020290623683dcd62d4941cd1080622090202906281f7358b525073162100c44208083140c7dcd62d4941cc52442018882018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e62906208224e6b16a4a0e6290620badca8b8f4da52cc49c8d8e111b0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b9fed0da02dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e6290620bad52552515cd6c94c858c68bc0688423098000803f84419ee6b16a4a0e6290628060a0f7358b52507314831040c5754b795bcade4c1860c05082840eb047349b9ac5a928398a4189a6241fb9ac5a928398a418a018200a4188bbdcd62d4941cc100c5024100520c503683dcd62d4941cc50806220900418a0636c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c41029020290623683dcd62d4941cd1080622090202906281f7358b525073162100c44208083140c7dcd62d4941cc52442018882018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e62906208224e6b16a4a0e6290620badca8b8f4da52cc49c8d8e111b0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b9fed0da02dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e6290620bad52552515cd6c94c858c68bc0688423098000803f84419cd62d4941cc520c5008080520c45d07b9ac5a928398a100c44120083140bb140a5dee6b16a4a0e10106281428029064d5ee6b16a4a0e60806281168029064d393dcd62d4941cc520e21029527b9ac5a928398a41c42052040520e26d013dcd62d4941cc520e2102902029065d383dcd62d4941cc520c410291cd62d4941cc520c4dbcd62d4941cc2080838c88202907191f7358b525073144100e322080838c8c7d00e32314fa02909a937b9ac5a928398a4188205239ac5a928398a4189b7dcd62d4941cc520c4100151532992110884916e6b16a4a0e62906cb0290712e83dcd62d4941cc520c4101920520e2136c0f6067ec518a314628c518a314628c518a2f4daab2e62c634b60e85a70007007f10c536466605ab0ae6b16a4a0e6290716df7358b5250731483884005ee6b16a4a0e6290710802a04e04c4082ac15015182dcd62d4941cc520d96307b9ac5a928398a41882052040520c46dcd62d4941cc58840311082020c5036e6b16a4a0e62922100c44100c5029b4052137358b5250731483144202080a419749ee6b16a4a0e6290620816bdcd62d4941cc520c41041787849c99e1e205b9ac5a928398a4189b79ac5a928398a4188208939ac5a928398a41882eb9788ca7b87b86c65d45a44bc24a108c260006007f11c600520c9bdcd62d494040520c508811cd62d494040520c4db01483289001014832e8083414470080a41a0da01a0e51180202906839f40341cc611402020d0731f40341cc53e80a426f7358b52501014831464047358b52501014831369cd62d494040520d960520d05d07b9ac5a928398a4188203240a41a026d1fdef3de7bcf79ef3de7bcf79cab475e8a713aa5d2ee558692d1800080ff8862801483269894a7a44c51b026b44b9ac5a928398a45da419345ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b79ac5a928398a41882eb66eb3757eabf557bab108443f80db0473498000801f84419183dcd62d4941cc520c410297358b525073148314020307b9ac5a928398a418820628c0d82d063418d04ac12b036407c70f7358b52507314831348383e6b16a4a0e629062804060f7358b52507314831040c5e58789de27494525149440a3828e07a8130e26e6b16a4a0e629062694907ee6b16a4a0e629062806080290622ef7358b5250730403140b0401483140da0f7358b525073142018882401062818db140c536e6b16a4a0e100c5031484029064dee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188da0f7358b5250734420188824080a418a07dcd62d4941cc58840311082020c5031f7358b525073149108062208062818a7d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188208939ac5a928398a41882eb72a2e3d3694b312723638446c3d2c98001803fc47180148326f7358b5250101483140c040148326e7fb43680b7086b12e6b16a4a0e6291769064d17b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882eb54954945735b25321631a2f01a2108c26000200fe11067b9ac5a928398a418a018200a4188bbdcd62d4941cc100c5024100520c503683dcd62d4941cc50806220900418a0636c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c41029020290623683dcd62d4941cd1080622090202906281f7358b525073162100c44208083140c7dcd62d4941cc52442018882018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e62906208224e6b16a4a0e6290620badca8b8f4da52cc49c8d8e111b0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b9fed0da02dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e6290620bad52552515cd6c94c858c68bc0688423098000803f84419183dcd62d4941cc520c410297b9ac5a928398a418a018283dcd62d4941cc520c410315cdae6cc600c504a02500d103a347b9ac5a928398a4189a61c1fb9ac5a928398a418a018200a4188bbdcd62d4941cc100c502c100520c503683dcd62d4941cc50806220900418a0636c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c41029020290623683dcd62d4941cd1080622090202906281f7358b525073162100c44208083140c7dcd62d4941cc52442018882018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e62906208224e6b16a4a0e6290620badca8b8f4da52cc49c8d8e111b0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b9fed0da02dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e6290620bad52552515cd6c94c858c68bc0688423098000803f84419cd62d4941cc520c5008080520c45d07b9ac5a928398a100c44120083140bb140a5dee6b16a4a0e10106281428029064d5ee6b16a4a0e60806281168029064d393dcd62d4941cc520e21029527b9ac5a928398a41c42052040520e26d013dcd62d4941cc520e2102902029065d383dcd62d4941cc520c410291cd62d4941cc520c4dbcd62d4941cc2080838c88202907191f7358b525073144100e322080838c8c7d00e32314fa02909a937b9ac5a928398a4188205239ac5a928398a4189b7dcd62d4941cc520c4100151532992110884916e6b16a4a0e62906cb0290712e83dcd62d4941cc520c4101920520e2136c0f6067ec518a314628c518a314628c518a2f4daab2e62c634b60e85a70007007f10c536466605ab0ae6b16a4a0e6290716df7358b5250731483884005ee6b16a4a0e6290710802a04e04c4082ac15015182dcd62d4941cc520d96307b9ac5a928398a41882052040520c46dcd62d4941cc58840311082020c5036e6b16a4a0e62922100c44100c5029b4052137358b5250731483144202080a419749ee6b16a4a0e6290620816bdcd62d4941cc520c41041787849c99e1e205b9ac5a928398a4189b79ac5a928398a4188208939ac5a928398a41882eb9788ca7b87b86c65d45a44bc24a108c260006007f11c600520c9bdcd62d494040520c508811cd62d494040520c4db01483289001014832e8083414470080a41a0da01a0e51180202906839f40341cc611402020d0731f40341cc53e80a426f7358b52501014831464047358b52501014831369cd62d494040520d960520d05d07b9ac5a928398a4188203240a41a026d1fdef3de7bcf79ef3de7bcf79cab475e8a713aa5d2ee558692d1800080ff8862801483269894a7a44c51b026b44b9ac5a928398a45da419345ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b79ac5a928398a41882eb66eb3757eabf557bab108443f80db0473498000801f84419183dcd62d4941cc520c410297358b525073148314020307b9ac5a928398a418820628c0d82d60b418d04ac12b036407c70f7358b5250731483134a3838c1ee6b16a4a0e6290620814b9ac5a928398a418a010183dcd62d4941cc520c4103178ed274031a0c6825609581b203e387b9ac5a928398a4189a41c1f358b525073148314020307b9ac5a928398a418820629d009c9e9c9e91c87b313e29015b015b010900ac8137358b52507314831368000400020284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v0Checked {F : Frame R 3} (h : Rules F prior17) : Blocked F branch16v0 :=
  certified (q := branch16v0) (w := branch16v0Data) h (by decide +kernel)

def branch16v0Rules : List Pattern := prior17 ++ [branch16v0]

def branch16v1 : Pattern := ⟨18,[(0,3),(0,4),(0,5),(1,3),(1,4),(2,16),(2,17)]⟩
def branch16v1Data : ℕ := 0x4a0f7358b52507314831040a5183dcd62d4941cc520c410297358b5250731483144202014831177b9ac5a928398a418a018200a4188ba2f7358b525073040418a0b401483140da2f7358b525073142018a0b401062818db140c536f7358b5250101483140c040148326e6b16a4a0e100c5031484029064d49bdcd62d4941cc520e410291cd62d4941cc520e4dbee6b16a4a0e6290720800a8a994c908844248b7358b525073148365945ee6b16a4a0e6290620814810148311b4a0f7358b52507314831040a4080a4188da2f7358b525073482018a0b4080a418a07dcd62d4941cc59040314082020c5031f7358b525073149208062208062818a7d01484dcd62d4941cc520c5208082029065d37b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188209139ac5a928398a41882ebb72a9cca88310620c4188310620c41883105dc33a578a91181891d0b4e000e00ff21ca00520c9a129f59d9c0f181dcd62d4941cc522ed20c9a4f7358b52507314831040b47358b5250731483136f358b5250731483105d70a6ed6cf2ae28d28586345e034421184c000c01fc220ce6b16a4a0e629062884040290622ee6b16a4a0e629062804040290622e8bdcd62d4941cc50806282d00418a05d8a052ee6b16a4a0e60806281484029064d49bdcd62d4941cc520e41029537b9ac5a928398a41c82052040520e46d013dcd62d4941cc520e4102902029065d48bdcd62d4941cc520c410291cd62d4941cc520c4db483dcd62d4941cc520c410291cd62d4941cc520c4dbcd62d4941cc20808394c8202907299f7358b525073144100e5320808394cc7dcd62d4941cc5208201c88201ca6629f4052137b9ac5a928398a41882002ad1ee6b16a4a0e62906208148e6b16a4a0e6290626d9534c4e90ae6b16a4a0e62906cb0290722e83dcd62d4941cc520c4101920520e4136df59d2f85449312624c4989312624c4989312620d39c63cc18cc1771e6b52001e00fe218a7c6ec9d901c2c3b9ac5a928398a41c9b7dcd62d4941cc520e410017b9ac5a928398a41c8200a9111021020ab05405460b7358b525073148365945ee6b16a4a0e6290620814810148311b4a0f7358b52507314831040a4080a4188db9ac5a928398b20806281040418a06dcd62d4941cc52482018882018a053680a426e6b16a4a0e629062904041014832e9bdcd62d4941cc520c4102d7b9ac5a928398a41882082d87b244057358b5250731483136f358b52507314831041227358b5250731483105d78df8dd389164f40d5cb78b189484c4241854001c00fe439400a41937b9ac5a928080a418a320239ac5a928080a4189b7dcd62d494040520c509011cd62d494040520c4db01483289001014832e8083414470080a41a0da01a0e51180202906839f40341cc611402020d0731f40341cc538880100d07314fa02909bdcd62d494040520c529811cd62d494040520c4da7358b5250101483658148341741ee6b16a4a0e629062080c902906809b56198107e0fc1f83f07e0fc1f83ef59c43355baa01341822c2375694000c07fc431400a41937b9ac5a9283840418a050a00a41935636a3d51e34c1a60d300e803a347b9ac5a928398a45da419349ee6b16a4a0e6290620816bdcd62d4941cc520c41041787849c99e1e205b9ac5a928398a4189b79ac5a928398a41882eb975c80e23711b80ebfa88a44280db0473498001801f84419283dcd62d4941cc520c41029460f7358b52507314831040a5283dcd62d4941cc520c41029460f7358b52507314831040a5cd62d4941cc520c5108080520c45dee6b16a4a0e629062806080290622eaf7358b52507304031408b401483140da2f7358b525073142018a0b401062818db140c536f7358b5250101483140c040148326e6b16a4a0e100c5031484029064d49bdcd62d4941cc520e410291cd62d4941cc520e4dbee6b16a4a0e6290720800a8a994c908844248b7358b525073148365945ee6b16a4a0e6290620814810148311b4a0f7358b52507314831040a4080a4188da2f7358b525073482018a0b4080a418a07dcd62d4941cc59040314082020c5031f7358b525073149208062208062818a7d01484dcd62d4941cc520c5208082029065d37b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188209139ac5a928398a41882ebb72a9cca88310620c4188310620c41883105dc33a578a91181891d0b4e000e00ff21ca00520c9a129f59d9c0f181dcd62d4941cc522ed20c9a4f7358b52507314831040b47358b5250731483136f358b5250731483105d709eececeaae28d28586345e034421184c000c01fc220ce6b16a4a0e629062884040290622ef7358b5250731483140304014831177b9ac5a9283982018a048200a418a06d17b9ac5a928398a100c50120083140c6d8a0629b7b9ac5a928080a418a060200a41937358b5250708062818a420148326a4dee6b16a4a0e62907208148e6b16a4a0e6290726df7358b5250731483904005454ca64844221245b9ac5a928398a41b2ca2f7358b52507314831040a4080a4188da507b9ac5a928398a41882052040520c46d17b9ac5a92839a4100c5012040520c503ee6b16a4a0e62c82018a04101062818fb9ac5a928398a490403110403140c53e80a426e6b16a4a0e629062904041014832e9bdcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c410489cd62d4941cc520c4175db954e6544188310620c4188310620c41882ee19d2bc5488c0c48e85a70007007f90e50029064d094facece078c0ee6b16a4a0e6291769064d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882eb84775f66d57146942c31a2f01a2108c26000600fe11067b9ac5a928398a418a018283dcd62d4941cc520c410316b07583a5fcfee7f5b48da40a7853c1f009b6957358b5250731483134c483e6b16a4a0e629062884040290622ef7358b5250731483140304014831177b9ac5a9283982018a048200a418a06d17b9ac5a928398a100c50120083140c6d8a0629b7b9ac5a928080a418a060200a41937358b5250708062818a420148326a4dee6b16a4a0e62907208148e6b16a4a0e6290726df7358b5250731483904005454ca64844221245b9ac5a928398a41b2ca2f7358b52507314831040a4080a4188da507b9ac5a928398a41882052040520c46d17b9ac5a92839a4100c5012040520c503ee6b16a4a0e62c82018a04101062818fb9ac5a928398a490403110403140c53e80a426e6b16a4a0e629062904041014832e9bdcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c410489cd62d4941cc520c4175db954e6544188310620c4188310620c41882ee19d2bc5488c0c48e85a70007007f90e50029064d094facece078c0ee6b16a4a0e6291769064d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882eb84775f66d57146942c31a2f01a2108c26000600fe11067358b5250731483144202014831177358b52507314831402020148311745ee6b16a4a0e62840314048020c502ec5029757b9ac5a9283982018a045a00a4193526f7358b52507314839040a54dee6b16a4a0e6290720814810148391b404f7358b52507314839040a4080a4197522f7358b52507314831040a47358b5250731483136d20f7358b52507314831040a47358b5250731483136f358b525073082020e532080a41ca67dcd62d4941cc51040394c82020e5331f7358b525073148208072208072998a7d01484dee6b16a4a0e6290620800ab47b9ac5a928398a4188205239ac5a928398a4189b654d313a42b9ac5a928398a41b2c0a41c8ba0f7358b525073148310406481483904db7d674be15124c4989312624c4989312624c498834e718f3063305dc79ad48007803f88629f1bb2764070b0ee6b16a4a0e6290726df7358b5250731483904005ee6b16a4a0e6290720802a4444084082ac15015182dcd62d4941cc520d96517b9ac5a928398a41882052040520c46d283dcd62d4941cc520c410290202906236e6b16a4a0e62c82018a0410106281b7358b525073149208062208062814da02909b9ac5a928398a418a4101040520cba6f7358b52507314831040b5ee6b16a4a0e6290620820b61ec91015cd62d4941cc520c4dbcd62d4941cc520c410489cd62d4941cc520c4175e37e374e24593d03572de2c62521310906150007003f90e50029064dee6b16a4a020290628c808e6b16a4a020290626df7358b52501014831424047358b5250101483136c0520ca240040520cba020d0511c02029068368068394460080a41a0e7d00d073184500808341cc7d00d07314e220040341cc53e80a426f7358b525010148314a6047358b52501014831369cd62d494040520d960520d05d07b9ac5a928398a4188203240a41a026d5866041f83f07e0fc1f83f07e0fbd6710cd56ea804d0608b08dd5a5000301ff10c50029064dee6b16a4a0e10106281428029064d596a8f5478d3069834c03a00e8d1ee6b16a4a0e6291769064d27b9ac5a928398a4188205af7358b5250731483104105e1e127267878816e6b16a4a0e6290626de6b16a4a0e6290620bae5fb215896c4b605effc22910a036c11cd260006007e11064a0f7358b52507314831040a5183dcd62d4941cc520c410297358b525073148314020307b9ac5a928398a418820629fd1b9f07bc18d04ac12b036407c70f7358b52507314831348383e6b16a4a0e629062804060f7358b52507314831040c516262c4c527898aa6b14d629ac02c0058008700b17957358b5250731483134a483941ee6b16a4a0e6290620814a307b9ac5a928398a41882052941ee6b16a4a0e6290620814a307b9ac5a928398a41882052e6b16a4a0e629062884040290622ef7358b5250731483140304014831177b9ac5a9283982018a058200a418a06d17b9ac5a928398a100c50120083140c6d8a0629b7b9ac5a928080a418a060200a41937358b5250708062818a420148326a4dee6b16a4a0e62907208148e6b16a4a0e6290726df7358b5250731483904005454ca64844221245b9ac5a928398a41b2ca2f7358b52507314831040a4080a4188da507b9ac5a928398a41882052040520c46d17b9ac5a92839a4100c5012040520c503ee6b16a4a0e62c82018a04101062818fb9ac5a928398a490403110403140c53e80a426e6b16a4a0e629062904041014832e9bdcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c410489cd62d4941cc520c4175db954e6544188310620c4188310620c41882ee19d2bc5488c0c48e85a70007007f90e50029064d094facece078c0ee6b16a4a0e6291769064d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882eb84775f66d57146942c31a2f01a2108c26000600fe11067358b5250731483144202014831177b9ac5a928398a418a018200a4188bbdcd62d4941cc100c5024100520c50368bdcd62d4941cc50806280900418a0636c50314dbdcd62d494040520c5030100520c9b9ac5a92838403140c52100a4193526f7358b52507314839040a47358b5250731483936fb9ac5a928398a41c82002a2a6532422110922dcd62d4941cc520d96517b9ac5a928398a41882052040520c46d283dcd62d4941cc520c4102902029062368bdcd62d4941cd2080628090202906281f7358b525073164100c50208083140c7dcd62d4941cc52482018882018a0629f4052137358b5250731483148202080a41974dee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e62906208244e6b16a4a0e6290620baedcaa732a20c4188310620c4188310620c41770ce95e2a4460624742d38003803fc8728014832684a7d676703c6077358b525073148bb4832693dcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c4175c23bafb36ab8a34a1618d1780d10846130003007f08833dcd62d4941cc520c500c141ee6b16a4a0e6290620818b57babdd2de7e73f2da40a7853c29e0f804db4ab9ac5a928398a4189a61c1f358b5250731483144202014831177b9ac5a928398a418a018200a4188bbdcd62d4941cc100c5024100520c50368bdcd62d4941cc50806280900418a0636c50314dbdcd62d494040520c5030100520c9b9ac5a92838403140c52100a4193526f7358b52507314839040a47358b5250731483936fb9ac5a928398a41c82002a2a6532422110922dcd62d4941cc520d96517b9ac5a928398a41882052040520c46d283dcd62d4941cc520c4102902029062368bdcd62d4941cd2080628090202906281f7358b525073164100c50208083140c7dcd62d4941cc52482018882018a0629f4052137358b5250731483148202080a41974dee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e62906208244e6b16a4a0e6290620baedcaa732a20c4188310620c4188310620c41770ce95e2a4460624742d38003803fc8728014832684a7d676703c6077358b525073148bb4832693dcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c4175c23bafb36ab8a34a1618d1780d10846130003007f088339ac5a928398a418a210100a4188bb9ac5a928398a418a010100a4188ba2f7358b525073142018a0240106281762814babdcd62d4941cc100c5022d00520c9a937b9ac5a928398a41c82052a6f7358b52507314839040a4080a41c8da027b9ac5a928398a41c82052040520cba917b9ac5a928398a4188205239ac5a928398a4189b6907b9ac5a928398a4188205239ac5a928398a4189b79ac5a928398410107299040520e533ee6b16a4a0e6288201ca64101072998fb9ac5a928398a41040391040394cc53e80a426f7358b52507314831040055a3dcd62d4941cc520c410291cd62d4941cc520c4db2a6989d215cd62d4941cc520d960520e45d07b9ac5a928398a4188203240a41c826dbeb3a5f0a892624c4989312624c4989312624c41a738c79831982ee3cd6a4003c01fc4314f8dd93b20385877358b5250731483936fb9ac5a928398a41c82002f7358b52507314839040152222042041560a80a8c16e6b16a4a0e62906cb28bdcd62d4941cc520c410290202906236941ee6b16a4a0e6290620814810148311b7358b525073164100c50208083140db9ac5a928398a490403110403140a6d01484dcd62d4941cc520c5208082029065d37b9ac5a928398a4188205af7358b5250731483104105b0f64880ae6b16a4a0e6290626de6b16a4a0e62906208244e6b16a4a0e6290620baf1bf1ba7122c9e81ab96f16312909884830a8003801fc87280148326f7358b52501014831464047358b5250101483136fb9ac5a928080a418a120239ac5a928080a4189b602906512002029065d01068288e010148341b40341ca230040520d073e8068398c22804041a0e63e8068398a71100201a0e629f4052137b9ac5a928080a418a530239ac5a928080a4189b4e6b16a4a0202906cb0290682e83dcd62d4941cc520c4101920520d0136ac33020fc1f83f07e0fc1f83f07deb38866ab75402683045846ead2800180ff886280148326f7358b5250708083140a140148326acb547aa3c69834c1a601d007468f7358b525073148bb4832693dcd62d4941cc520c4102d7b9ac5a928398a41882082f0f093933c3c40b7358b5250731483136f358b5250731483105d72fd90ac4b625b02f7fe11488501b608e6930003003f08832507b9ac5a928398a418820528c1ee6b16a4a0e6290620814b9ac5a928398a418a010183dcd62d4941cc520c410314fe8dcf83de0c6825609581b203e387b9ac5a928398a4189a41c1f358b525073148314020307b9ac5a928398a418820628b0b1616291c4c15358a6b00b0016002c00438058bcab9ac5a928398a4189a51c1f358b525073148314020307b9ac5a928398a41882062b3efb3efb38db32ba6d08d294748016b016b011900bc8157358b52507314831368000400020284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v1Checked {F : Frame R 3} (h : Rules F branch16v0Rules) : Blocked F branch16v1 :=
  certified (q := branch16v1) (w := branch16v1Data) h (by decide +kernel)

def branch16v1Rules : List Pattern := branch16v0Rules ++ [branch16v1]

def branch16v2 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(1,3),(1,4)]⟩
def branch16v2Data : ℕ := 0x1ee6b16a4a0e6290620800bdcd62d4941cc520c410057b9ac5a928398a41882002f7358b5250731483104015cd62d4941cc520c5008080520c45dcd62d4941cc5080831408041889b1149bdcd62d4941c202906280100520c9bdcd62d4941cc10106228500520c9a727b9ac5a928398a41c42052a4f7358b52507314838840a4080a41c4da027b9ac5a928398a41c42052040520cba707b9ac5a928398a4188205239ac5a928398a4189b79ac5a928398410107191040520e323e80838c8c7dcd62d4941cc5208201c48201c64629f405213526f7358b52507314831040a47358b5250731483136fb9ac5a928398a41882002a2a6532422110922dcd62d4941cc520d9690712683dcd62d4941cc520c410190a41c425d7eebacf188b11622c4588b11622c4588b115e3ba0644c28c09671d0b4e000e00fe218a6bccb40b5615cd62d4941cc520e2dbee6b16a4a0e6290710800bdcd62d4941cc520e21005403c0388105582a02a305b9ac5a928398a41b2c60f7358b52507314831040a4080a4188db9ac5a928398b108062810404188bb9ac5a928398a488403110403114ba02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b5ee6b16a4a0e6290620820bc3c24e4cf0f102dcd62d4941cc520c4dbcd62d4941cc520c410449cd62d4941cc520c4175ca645b3d23d235e2ea2d225e1250846130003003f88e30029064dee6b16a4a0202906284408e6b16a4a020290626d80a4194480080a41974041a0a238040520d06d00d07288c010148341cfa020d0731f40341cc538880100d07314fa02909bdcd62d494040520c519011cd62d494040520c4da7358b525010148365a41a09a0f7358b5250731483104064290680974787aef5debbd77aef5debbd771cd0176ac64d2944b59511a4b46000203fe218a00520c9a5e327d904945009ad12e6b16a4a0e6291769064d17b9ac5a928398a4188205af7358b5250731483104105b0f64880ae6b16a4a0e6290626de6b16a4a0e6290620bad8e2c715c4ae25556a822110fe036c11cd260002007e110641ee6b16a4a0e6290620822a307b9ac5a928398a41882092e6b16a4a0e629062804040290622ee6b16a4a0e62840418a04418804d880526f7358b52507080a418a0040148326f7358b525073040418a01401483269c9ee6b16a4a0e6290710814a93dcd62d4941cc520e210290202907136809ee6b16a4a0e629071081481014832e9c1ee6b16a4a0e62906208148e6b16a4a0e6290626d93dcd62d4941cc2010710890202907191f49ee6b16a4a0e62880388448101071918fb9ac5a928398a4100710904038c8c53e80a426a4dee6b16a4a0e62906208148e6b16a4a0e6290626df7358b5250731483104005454ca64844221245b9ac5a928398a41b2d20e25dcd62d4941cc520c4175c6d6c2964809012024048090120240480900fddb72f05b053c9a8e85a70007007f10c537be9505ab0ae6b16a4a0e6290716df7358b5250731483884005ee6b16a4a0e6290710802a10a1084082ac15015182dcd62d4941cc520d96307b9ac5a928398a41882052040520c46d1ee6b16a4a0e62c420188c8120c402ee6b16a4a0e62922100c441188052e80a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d7b9ac5a928398a41882082f0f093933c3c40b7358b5250731483136f358b52507314831022120906226cb84323a93a932c2b82a022c0f30846130003003f88e30029064dee6b16a4a0202906284408e6b16a4a020290626d80a4194480080a4197520d0511c02029068368341ca230040520d073ed073144500808341cc7da0e629844008068398a7d01484dee6b16a4a020290628c808e6b16a4a020290626d39ac5a928080a41b2d20d05dcd62d4941cc520c41758beef9df3be77cef9df3be77cdd5952da5168dd0f93923e34968c000407fc431400a41934baa4ed20227d8135a25cd62d4941cc522ed20c9a2f7358b52507314831040b5ee6b16a4a0e6290620820b61ec91015cd62d4941cc520c4dbcd62d4941cc520c4175b1b58dab855c2aa9d4e84221fc06d8239a4c000400fc220cbb26e72b86d7b15d517545d516f20229c45cd62d4941cc520d90089fb9ac5a928398a41882002f7358b5250731483104015ee6b16a4a0e62840311128020c44d88a4d28bdcd62d4941cc520e01029517b9ac5a928398a41c02052040520e06dcd62d4941cc520e0208082029065dcd62d4941cc2080838448202907089f4041c2263e8070898a7d01484dee6b16a4a0e6290620800a727b9ac5a928398a4188205239ac5a928398a4189b654d313a42b9ac5a928398a41b2d20e04dee6b16a4a0e629062080e8520e012e8b2f4dafae1574a4d3d90d1e61e964c000c01fc4314a774ee6ccd909c13962dcd62d4941cc520e0dbee6b16a4a0e6290700800bdcd62d4941cc520e0100566a1cc23c1c2c3b9ac5a928398a41b2f358b525073160100c442080831177358b5250731490080622080622974052137358b5250731483140202080a419745ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b79ac5a928398a4188208139ac5a928398a41882eb4d14d077477468c5a457448c24a108c260002007f01c200520c9a02906512002029065d01068288e010148341b40341ca230040520d073e808341cc7d00d07314fa02909bdcd62d494040520c508811cd62d494040520c4da7358b525010148365a41a09bdcd62d4941cc520c4101d0a41a025d9cde15149f14402f4a06748e0a26000003fe218a00520c9a02906511c02029065d01067288c010148339b40419cc6d00ce629b4052137b9ac5a9283840520c500239ac5a9283840520db6906726f7358b52507314831040742906709751b223ecea364cd1f26f8cca22000001fe218a00520c9bdcd62d4941cc10106228500520c9a3ed1f639f9cfc76e0db033b46b9ac5a928398a45da419341ee6b16a4a0e6290620816bdcd62d4941cc520c4104170704196203b9ac5a928398a4189b79ac5a928398a41882eb4afa1dd09c3e41dd05a019da34000000fc220c83dcd62d4941cc520c410457b9ac5a928398a100c44421062013620149a7b9ac5a928398a41c02062040520cbbdcd62d4941cc51007009d08380405dc024d01484d28bdcd62d4941cc520c41029422f7358b52507314831040a4080a4188dbdcd62d4941cc520e010014e4f7358b52507314838040a47358b5250731483836ca9a6274857358b5250731483658bdcd62d4941cd0080622090202906289f47b9ac5a928398b00806232040418a263ee6b16a4a0e62920100c44100c51314fa02909b9ac5a928398a418a0101040520cba4f7358b52507314831040b47358b5250731483136f358b52507314831020120906226b43461d5321534871021901d21e964c000c01fe0384d07a0f10e2109c13962dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c410057b21cc23c1c2c3b9ac5a928398a41b2d20e05d0700934e7ce7ca9ca9c6d46345705c04f0423098000801f88628014832680a4194480080a4197520d0511c02029068368341ca230040520d073ed073144500808341cc7d00d07314fa02909bdcd62d494040520c508811cd62d494040520c4da7358b525010148365a41a0ba0d0126bf2b39a218725a2628a422870513000001ff10c50029064d01483288e01014832ea419ca230040520ce6d06731445008083398da019cc53680a426f7358b52507080a418a0047358b52507080a41b6d20ce5d0670934a905b80baaa69d934400cca22000001fe218a00520c9bdcd62d4941cc10148310d00520c9a1cf0e73649b246fc0db033b46b9ac5a928398a45da419341ee6b16a4a0e6290620816bdcd62d4941cc520c4104170704196203b9ac5a928398a4189b79ac5a928398a41882eb3a5998cc603e41dd05a019da34000000fc220caa16a85aa16a85aa16a2ea75d4f6526549952654990309c65cd62d4941cc520d84089fb9ac5a928398a4188200af7358b52507314241880740106226c4526945ee6b16a4a0e6290700814a8bdcd62d4941cc520e0102902029070369ee6b16a4a0e629070081881014832e8bdcd62d4941cc2010700890202907089f4041c2263ee6b16a4a0e6290401c024100e11314fa02909bdcd62d4941cc520c410014e4f7358b52507314831040a47358b5250731483136ca9a6274857358b525073148365a41c0ba90700974697c6d9d6f2b7472884598990f4b26000600fe218a54ba973a67484e09cb16e6b16a4a0e6290706df7358b5250731483804005ee6b16a4a0e6290700802b3d0e611e0e161dcd62d4941cc520d963dcd62d4941cc58040311902020c45dcd62d4941cc524020188820188a5d01484dcd62d4941cc520c5008082029065d17b9ac5a928398a4188205af7358b5250731483104105b0f64880ae6b16a4a0e6290626de6b16a4a0e62906204024120c44d49f49e7227226285405104281e6108c260002007f01c200520c9a02906512002029065d483414470080a41a0da0d07288c010148341cfa020d0731f68398a61100201a0e629f4052137b9ac5a928080a418a110239ac5a928080a4189b4e6b16a4a0202906cb483417520d012ec1abd9ca227eda763ca923c70513000001ff10c50029064d01483288e01014832ea419ca230040520ce6d0106731b67314a2200403398a6d01484dee6b16a4a0e10148314008e6b16a4a0e1014836da419cba90670974b107b88d12b0a013e428cca22000001fe218a00520c9bdcd62d4941cc10106228500520c9a2eb17536b9b5c7040db033b46b9ac5a928398a45da419341ee6b16a4a0e6290620816bdcd62d4941cc520c4104170704196203b9ac5a928398a4189b79ac5a928398a41882eb42e9dd4e983e41dd05a019da34000000fc220cf7358b525073142018888420c4026c402934f7358b52507314838040c4080a41977b9ac5a928398a200e013a1070080bb8049a02909a517b9ac5a928398a41882052845ee6b16a4a0e6290620814810148311b7b9ac5a928398a41c020029c9ee6b16a4a0e62907008148e6b16a4a0e6290706d9534c4e90ae6b16a4a0e62906cb17b9ac5a92839a0100c4412040520c513e8f7358b525073160100c46408083144c7dcd62d4941cc52402018882018a2629f4052137358b5250731483140202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e62906204024120c44d6868c3aa642a690e2043203a43d2c98001803fc0709a0f41e21c42138272c5b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200af64398478385877358b525073148365a41c0ba0e01269cf9cf9539538da8c68ae0b809e0846130001003f10c50029064d01483289001014832ea41a0a238040520d06d068394460080a41a0e7da0e6288a0101068398fa01a0e629f4052137b9ac5a928080a418a110239ac5a928080a4189b4e6b16a4a0202906cb48341741a024d7e56734430e4b44c5148450e0a26000003fe218a00520c9a02906511c02029065d483394460080a419cda0ce6288a010106731b403398a6d01484dee6b16a4a0e10148314008e6b16a4a0e1014836da419cba0ce1269520b7017554d3b26880199444000003fc431400a41937b9ac5a92839820290621a00a4193439e1ce6c93648df81b606768d7358b525073148bb4832683dcd62d4941cc520c4102d7b9ac5a928398a41882082e0e0832c4077358b5250731483136f358b5250731483105d674b33198c07c83ba0b4033b468000001f84419cd62d4941cc520c5008080520c45dcd62d4941cc5080831408831009b100a4dee6b16a4a0e10148314008029064dee6b16a4a0e60808314028029064d393dcd62d4941cc520e21029527b9ac5a928398a41c42052040520e26d013dcd62d4941cc520e2102902029065d383dcd62d4941cc520c410291cd62d4941cc520c4db27b9ac5a9283984020e2112040520e323e93dcd62d4941cc51007108902020e3231f7358b525073148200e21208071918a7d01484d49bdcd62d4941cc520c410291cd62d4941cc520c4dbee6b16a4a0e6290620800a8a994c908844248b7358b525073148365a41c4bb9ac5a928398a41882eb8dad852c9012024048090120240480901201fbb6e5e0b60a79351d0b4e000e00fe218a6f7d2a0b5615cd62d4941cc520e2dbee6b16a4a0e6290710800bdcd62d4941cc520e2100542142108105582a02a305b9ac5a928398a41b2c60f7358b52507314831040a4080a4188da3dcd62d4941cc58840311902418805dcd62d4941cc524420188823100a5d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205af7358b5250731483104105e1e127267878816e6b16a4a0e6290626de6b16a4a0e62906204424120c44d9708647527526585705404581e6108c260006007f11c600520c9bdcd62d494040520c508811cd62d494040520c4db01483289001014832ea41a0a238040520d06d068394460080a41a0e7da0e6288a0101068398fb41cc530880100d07314fa02909bdcd62d494040520c519011cd62d494040520c4da7358b525010148365a41a0bb9ac5a928398a41882eb17ddf3be77cef9df3be77cef9bab2a5b4a2d1ba1f27247c692d1800080ff88628014832697549da4044fb026b44b9ac5a928398a45da419345ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b79ac5a928398a41882eb636b1b570ab85553a9d08443f80db0473498000801f84419ee6b16a4a0e6290620800bfc9fdcab125ced73b034c0d301f1c3dcd62d4941cc520d81009cdc54dc54dc54dc54d99cd6e35e02074207420742074006640bb9ac5a928398a41b0a113

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v2Checked {F : Frame R 3} (h : Rules F branch16v1Rules) : Blocked F branch16v2 :=
  certified (q := branch16v2) (w := branch16v2Data) h (by decide +kernel)

def branch16v2Rules : List Pattern := branch16v1Rules ++ [branch16v2]

def branch16v3 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,3),(1,5),(2,0),(2,16)]⟩
def branch16v3Data : ℕ := 0x2307b9ac5a928398a41882052f7358b5250731483140304014831177358b525073040520c50201483140da0c5031b7b9ac5a928398a4080623a0062818a6dcd62d4941c2018a0629080520c9bdcd62d4941cc520e210014e4f7358b52507314838840a47358b52507314838b6ca9a6274857358b5250731483658c1ee6b16a4a0e6290620814810148311b7358b525073442020c502080a418a07d1ee6b16a4a0e62c420188c8101062818fb9ac5a928398a488403110403140c53e80a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c4088482520c45d66e16ba464ca7d10a0932a3b83d2c98001803fc47180148326f7358b5250101483140c040148326e21a87508b7086b12e6b16a4a0e6291769064d17b9ac5a928398a4188205a39ac5a928398a4189b6906226a38a389bf9469278a915a14509e0846130001007f088339ac5a928398a418a010100a4188ba0c502ef7358b525073148100c47400c502977b9ac5a9283840418a050a00a41937358b5250730403140a4201483269c9ee6b16a4a0e6290710814a93dcd62d4941cc520e210290202907136809ee6b16a4a0e629071081481014832e9c1ee6b16a4a0e62906208148e6b16a4a0e6290626de6b16a4a0e610071094841014838c8fa4f7358b52507314401c4224080838c8c7dcd62d4941cc5208038848201c64629f405213526f7358b52507314831040a47358b5250731483136fb9ac5a928398a41882002a2a6532422110922dcd62d4941cc520d9690712e81483884db0257e9f513a2744e89d13a2744e89d13a273d068eb255892821c3a169c001c01fc4314d8b98c16ac2b9ac5a928398a41c5b7dcd62d4941cc520e210017b9ac5a928398a41c4200a8108101020ab05405460b7358b5250731483658c1ee6b16a4a0e6290620814810148311b47b9ac5a928398b10806232040418a06dcd62d4941cc52442018882018a053680a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d7b9ac5a928398a41882082f0f093933c3c40b7358b5250731483136f358b52507314831022120948311764aa209dc1dc19b15e95291887c0423098001801fc47180148326f7358b52501014831422047358b5250101483136c0520ca240040520cba9068288e010148341b41a0e51180202906839f68398a22804041a0e63ed0129444008068398a7d01484dee6b16a4a020290628c808e6b16a4a020290626d39ac5a928080a41b2d20d05d02906809b433724e49c9392724e49c9392692bf95725f4207e0890f81a4b46000203fe218a00520c9a52d2228d9933c09ad12e6b16a4a0e6291769064d17b9ac5a928398a4188205af7358b5250731483104105b0f64880ae6b16a4a0e6290626da41889ab755baaa3551aa594b30ef072415008e6930001003f08832307b9ac5a928398a418820528c1ee6b16a4a0e6290620814bdcd62d4941cc520c500c100520c45d5ee6b16a4a0e6080628116802906281b418a0636f7358b525073148100c47400c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c410290202906236e6b16a4a0e68840314084101483140fa3dcd62d4941cc58840311902020c5031f7358b525073149108062208062818a7d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188110904a4188bacdc2d748c994fa214126547707a5930003007f88e30029064dee6b16a4a0202906281808029064dc4350ea116e10d625cd62d4941cc522ed20c9a2f7358b52507314831040b47358b5250731483136d20c44d48348339128d24f1522b428a13c108c26000200fe11067b9ac5a928398a418a018200a4188bbdcd62d4941cc100c5024100520c503683140c6dee6b16a4a0e629020188e8018a0629b7358b5250708062818a420148326f7358b5250731483884005393dcd62d4941cc520e210291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96307b9ac5a928398a41882052040520c46dee6b16a4a0e68840314108101483140fa3dcd62d4941cc58840311902020c5031f7358b525073149108062208062818a7d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188110904a4188bad0432752c994fa214126547707a5930003007f88e30029064dee6b16a4a0202906281808029064dc57536a616e10d625cd62d4941cc522ed20c9a2f7358b52507314831040b47358b5250731483136d20c44d48548539329725915c2b428a13c108c26000200fe11067b9ac5a928398a418a018283dcd62d4941cc520c410315a2ec53629b14aed976c1420a103ac11cd26e6b16a4a0e629062698907ee6b16a4a0e629062806080290622ef7358b525073040314090401483140da0c5031b7b9ac5a928398a4080623a0062818a6dcd62d4941c2018a0629080520c9bdcd62d4941cc520e210014e4f7358b52507314838840a47358b52507314838b6ca9a6274857358b5250731483658c1ee6b16a4a0e6290620814810148311b7b9ac5a92839a2100c5042040520c503e8f7358b525073162100c46408083140c7dcd62d4941cc52442018882018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e629062044241290622eb410c9d4b2653e885049951dc1e964c000c01fe238c00a41937b9ac5a928080a418a060200a4193715d4da985b8435897358b525073148bb483268bdcd62d4941cc520c4102d1cd62d4941cc520c4db4831135215214e4ca5c964570ad0a284f0423098000803f84419cd62d4941cc520c5008080520c45d0628177b9ac5a928398a4080623a0062814bbdcd62d4941c2020c5028500520c9abdcd62d4941cc100c5022d00520c9a727b9ac5a928398a41c42052a4f7358b52507314838840a4080a41c4da027b9ac5a928398a41c42052040520cba707b9ac5a928398a4188205239ac5a928398a4189b79ac5a928398401c42521040520e323e93dcd62d4941cc51007108902020e3231f7358b525073148200e21208071918a7d01484d49bdcd62d4941cc520c410291cd62d4941cc520c4dbee6b16a4a0e6290620800a8a994c908844248b7358b525073148365a41c4ba0520e2136c095fa7d44e89d13a2744e89d13a2744e89cf41a3ac95624a0870e85a70007007f10c5362e6305ab0ae6b16a4a0e6290716df7358b5250731483884005ee6b16a4a0e6290710802a0420404082ac15015182dcd62d4941cc520d96307b9ac5a928398a41882052040520c46d1ee6b16a4a0e62c420188c810106281b7358b525073149108062208062814da02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b5ee6b16a4a0e6290620820bc3c24e4cf0f102dcd62d4941cc520c4dbcd62d4941cc520c4088482520c45d92a88277077066c57a54a4621f0108c260006007f11c600520c9bdcd62d494040520c508811cd62d494040520c4db01483289001014832ea41a0a238040520d06d068394460080a41a0e7da0e6288a0101068398fb404a51100201a0e629f4052137b9ac5a928080a418a320239ac5a928080a4189b4e6b16a4a0202906cb48341740a41a026d0cdc9392724e49c9392724e49a4afe55c97d081f82243e0692d1800080ff88628014832694fc8ae3664cf026b44b9ac5a928398a45da419345ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b6906226ae1d70ea9f54fa9ad2f03bc1c90540239a4c000400fc220c8c1ee6b16a4a0e6290620814b9ac5a928398a418a010183dcd62d4941cc520c4103143ecbc1031a0c6825609581b203e387b9ac5a928398a4189a41c1f358b525073148314020307b9ac5a928398a41882062eb6ba78e9e23958e56395051c14703d40987137358b5250731483134a483f7358b5250731483140304014831177b9ac5a9283982018a058200a418a06d062818dbdcd62d4941cc52040311d003140c536e6b16a4a0e100c5031484029064dee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188dbdcd62d4941cd1080628210202906281f47b9ac5a928398b10806232040418a063ee6b16a4a0e62922100c44100c50314fa02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b47358b5250731483136f358b5250731483102212094831175a0864ea59329f442824ca8ee0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b8aea6d4c2dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a90a90a72652e4b22b856851427821184c000401fc220cf7358b5250731483140304014831177b9ac5a9283982018a048200a418a06d062818dbdcd62d4941cc52040311d003140c536e6b16a4a0e100c5031484029064dee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188dbdcd62d4941cd1080628210202906281f47b9ac5a928398b10806232040418a063ee6b16a4a0e62922100c44100c50314fa02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b47358b5250731483136f358b5250731483102212094831175a0864ea59329f442824ca8ee0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b8aea6d4c2dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a90a90a72652e4b22b856851427821184c000401fc220c8c1ee6b16a4a0e6290620814bdcd62d4941cc520c500c141ee6b16a4a0e6290620818ace56725ff062825012806881d1a3dcd62d4941cc520c4d30e0fdcd62d4941cc520c500c100520c45dee6b16a4a0e6080628160802906281b418a0636f7358b525073148100c47400c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c410290202906236f7358b525073442018a084080a418a07d1ee6b16a4a0e62c420188c8101062818fb9ac5a928398a488403110403140c53e80a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c4088482520c45d682193a964ca7d10a0932a3b83d2c98001803fc47180148326f7358b5250101483140c040148326e2ba9b530b7086b12e6b16a4a0e6291769064d17b9ac5a928398a4188205a39ac5a928398a4189b6906226a42a429c994b92c8ae15a14509e0846130001007f088339ac5a928398a418a010100a4188ba0c502ef7358b525073148100c47400c502977b9ac5a9283840418a050a00a419357b9ac5a9283982018a045a00a41934e4f7358b52507314838840a549ee6b16a4a0e6290710814810148389b404f7358b52507314838840a4080a41974e0f7358b52507314831040a47358b5250731483136f358b5250730803884a42080a41c647d27b9ac5a928398a200e211204041c6463ee6b16a4a0e6290401c424100e32314fa02909a937b9ac5a928398a4188205239ac5a928398a4189b7dcd62d4941cc520c4100151532992110884916e6b16a4a0e62906cb48389740a41c426d812bf4fa89d13a2744e89d13a2744e89d139e8347592ac49410e1d0b4e000e00fe218a6c5cc60b5615cd62d4941cc520e2dbee6b16a4a0e6290710800bdcd62d4941cc520e2100540840808105582a02a305b9ac5a928398a41b2c60f7358b52507314831040a4080a4188da3dcd62d4941cc58840311902020c5036e6b16a4a0e62922100c44100c5029b4052137358b5250731483144202080a419749ee6b16a4a0e6290620816bdcd62d4941cc520c41041787849c99e1e205b9ac5a928398a4189b79ac5a928398a4188110904a4188bb255104ee0ee0cd8af4a948c43e021184c000c00fe238c00a41937b9ac5a928080a418a110239ac5a928080a4189b602906512002029065d483414470080a41a0da0d07288c010148341cfb41cc511402020d0731f68094a220040341cc53e80a426f7358b52501014831464047358b52501014831369cd62d494040520d9690682e81483404da19b92724e49c9392724e49c93495fcab92fa103f04487c0d25a3000101ff10c50029064d29f915c6cc99e04d6897358b525073148bb483268bdcd62d4941cc520c4102d7b9ac5a928398a41882082d87b244057358b5250731483136d20c44d5c3ae1d53ea9f535a5e07783920a80473498000801f84419183dcd62d4941cc520c410297358b525073148314020307b9ac5a928398a4188206287d97825e0818d04ac12b036407c70f7358b5250731483134a3838c1ee6b16a4a0e6290620814b9ac5a928398a418a010183dcd62d4941cc520c41031754b1ed831a0c6825609581b203e387b9ac5a928398a4189a41c1f358b525073148314020307b9ac5a928398a41882062984297e097e08d76778a3c58015b015b010900ac8137358b52507314831368000400020284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v3Checked {F : Frame R 3} (h : Rules F branch16v2Rules) : Blocked F branch16v3 :=
  certified (q := branch16v3) (w := branch16v3Data) h (by decide +kernel)

def branch16v3Rules : List Pattern := branch16v2Rules ++ [branch16v3]

def branch16v4 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(1,3),(1,5),(2,0)]⟩
def branch16v4Data : ℕ := 0x1ee6b16a4a0e6290620802a0c44dee6b16a4a0e629020188e80188a4d3dcd62d4941cc520e0103102029065d0700977358b525073148200e01200e012974052134a2f7358b52507314831040a508bdcd62d4941cc520c410290202906236f7358b5250731483804005393dcd62d4941cc520e010291cd62d4941cc520e0db2a6989d215cd62d4941cc520d962f7358b5250734020188ab4080a418a27d1ee6b16a4a0e62c020188c8101062898fb9ac5a928398a480403110403144c53e80a426e6b16a4a0e629062804041014832e93dcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c4080482520c45d69a8ebaf64ca7d10a0932a3b83d2c98001803fc0709a2344626c4c138272c5b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200af6e398478385877358b525073148365a41c0ba90700974ed4ed4af4af4a246845c05e8518423098000801f88628014832680a4194480080a4197520d0511c02029068368341ca230040520d073e808341cc7da02528880100d07314fa02909bdcd62d494040520c508811cd62d494040520c4da7358b525010148365a41a0ba90680976035c4db0ebecd3b1e5491e38289800000ff88628014832680a4194470080a4197520ce511802029067368083398db384a511002019cc53680a426f7358b52507080a418a0047358b52507080a41b6d20ce5d483384ba5883dc4689585009f21466511000000ff10c50029064dee6b16a4a0e60808311428029064d0fb87d9b48da438206d819da35cd62d4941cc522ed20c9a0f7358b52507314831040b5ee6b16a4a0e6290620820b83820cb101dcd62d4941cc520c4db4831134e0a6db2f90df86a810206768d0000003f088320c4126c412937b9ac5a92838070104a40a040520cbbdcd62d4941c41014838410202907036e6b16a4a0e61040520e0410148381cfb9ac5a928398a2080838104041c0e63e8070398a7d01484dee6b16a4a0e0290628c828e6b16a4a0e0290626d39ac5a928380a41b2fb9ac5a928380a4188310a39ac5a928380a4189b6520e073695b0d21a4348690d21a4348690d1db338574a4d3d9951e834968c000403fc4314148381341ee6b16a4a0e601483104c8520e04d7b9ac5a928398a41c2205a00a41c0ba2f7358b52507314838040c40148326e1101341ee6b16a4a0e629020188483844052ef7358b52507304041c221401483269ee6b16a4a0e629072081881014832e9ee6b16a4a0e6290708816810148381b5ee6b16a4a0e629070101681014832ec9ee6b16a4a0e62880384548020e412e8e11014da02909a937b9ac5a928398a4188205284dee6b16a4a0e6290620814910148311b460f7358b52507314839040a4880a419751ee6b16a4a0e62907088168e6b16a4a0e6290706df7358b52507314838440055a3dcd62d4941cc520e110291cd62d4941cc520e0db2a6989d215cd62d4941cc520d963dcd62d4941cd0880620892202906299f49ee6b16a4a0e62c22018849101062998fb9ac5a928398a48440311440314cc53e880a4268c1ee6b16a4a0e629062081491014832e83dcd62d4941cc520c4102d2202906236e6b16a4a0e62906204224e6b16a4a0e6290620baf68dbf96eda44688d11a2344688d11a2344688cefd9b2b8538860ca0f35a9000f007f80e120e1f59f580f181dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c410054c188108105582a02a305b9ac5a928398a41b2d20e45d2907089b662e62e24de45a6d66d55d4986605904830a8003801f886280148326f7358b5250101483844504080a41c0daf7358b52507314838080b4080a41977b9ac5a9281040520e1102040520cbbdcd62d4941c40290708850202906836e6b16a4a0e6100a41c22410148341cfb9ac5a928398a2010708904041a0e63e8068398a7d01484dee6b16a4a0202906294c08e6b16a4a020290626d39ac5a928080a41b2d20d05d2907089b52a9590c618c318630c618c31862ee19d2bc47c85cff9191fe375694000c07fc431400a41937b9ac5a9283840520e110200a41934fa66eb3753309984cc20e803a347b9ac5a928398a45da419349ee6b16a4a0e6290620816bdcd62d4941cc520c41041787849c99e1e205b9ac5a928398a4189b690708975ec2e6b6bbb5dda8ac461fb0f302b411cd260006007e11060a41c09af7358b52507314838080b4080a419747b9ac5a928398a208070320470013470014ba02909a517b9ac5a928398a41882052f7358b525073148314430401483117422f7358b52507314831040a4080a4188dbdcd62d4941cc520e010014e4f7358b52507314838040a47358b5250731483836ca9a6274857358b525073148365e6b16a4a0e68006209484101483144fa3dcd62d4941cc58006208902020c5131f7b9ac5a928398a480062420403144c53e80a42683dcd62d4941cc520c4103102029065d4831174a4188ba63c3e5a0948e59482602c44b87a5930003007f80e10029064d07b9ac5a92839820290621200a418a26d062898da0f7358b525073148100c42400c51314dbdcd62d494040520c5130100520c9b9ac5a92838403144c52100a4193526f7358b52507314839040a47358b5250731483936fb9ac5a928398a41c82002a2a6532422110922dcd62d4941cc520d96517b9ac5a928398a41882052040520c46dcd62d4941cc520e1208082029065d17b9ac5a92839a4100c4412040520c513e83dcd62d4941cc59040310902020c5131f7358b525073149208062208062898a7d01484dcd62d4941cc520c5208082029065d37b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188120904a4188bb52d1c92707e0fc1f83f07e0fc1f83f07e0fb9661aa3d3ba032b83a169c001c01fe439400a4193409bcfb9801e303b9ac5a928398a45da419349ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a0d8ff356ea9654749b60b2053c15008e6930003007f088322b515a87c43e00b405a68b7358b5250731483136fb9ac5a928398a41882002f7358b5250731483104015291077025c080d0ee6b16a4a0e62906cb17b9ac5a928398a4188205af7358b5250731483104105b0f64880ae6b16a4a0e6290626d94838175726b9354eaa7535a9734a10e602ac11cd260002007e218a67857635c98b2680a4e12e6b16a4a0e62906cb01483289001014832ea41a0a238040520d06d068394460080a41a0e7da0e6288a0101068398fa01a0e629f405213460f7358b52507314831040a47358b52507314831369cd62d4941cc520d960f7358b52507314831040b47358b5250731483136f358b5250731483105d7c7dfb33b8e949b655590bd1c144c000007fc431480a4194470080a4197520ce5118020290673683398a228040419cc6d00ce629b405213460f7358b52507314831040a47358b52507314831369cd62d4941cc520d960f7358b52507314831040b47358b5250731483136f358b5250731483105d764c6ed0a166392d5a2cc66511000000ff10c5202906511802029065d01066288a01010662e80662974052137b9ac5a928398a418820028c1ee6b16a4a0e62906208148e6b16a4a0e6290626d9534c4e90ae6b16a4a0e62906cb07b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a41882ebc2e7979dad5f2a0548b8a1e000000fe218a7f75fdd17685da0f7621280dce1ae6b16a4a0e629177dcd62d4941cc520c410017b9ac5a928398a4188200a83dcd62d4941cc520c410310a41889ac30a59acc72912e6b16a4a0e62906cb4831137358b5250731483105d6156c29384f40a0406e00c200eaf1a0000007e208241ee6b16a4a0e6290620828bdcd62d4941cc520c410015822af97105c09c013801b6036c0423c7b9ac5a928398a41b02013

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v4Checked {F : Frame R 3} (h : Rules F branch16v3Rules) : Blocked F branch16v4 :=
  certified (q := branch16v4) (w := branch16v4Data) h (by decide +kernel)

def branch16v4Rules : List Pattern := branch16v3Rules ++ [branch16v4]

def branch16v5 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,4),(1,5),(2,0),(2,16),(16,3)]⟩
def branch16v5Data : ℕ := 0x7b9ac5a928398a418a018200a4188bbdcd62d4941cc100c502c100520c503683140c6d8a0629b7b9ac5a928398a418a018200a4188bbdcd62d4941cc100c502c100520c503683140c6d8a0629b7358b5250708062818a420148326f7358b5250731483884005393dcd62d4941cc520e210291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96307b9ac5a928398a41882052040520c46dee6b16a4a0e68840314108101483140fa3dcd62d4941cc58840311902020c5031f7b9ac5a928398a4884033a0403140c53e80a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d1cd62d4941cc520c4dbee6b16a4a0e629061045081290622eb550f1d9b305528990719a1e61e964c000c01fe238c00a41937b9ac5a928080a418a060200a419371fd61ac05b8435897358b525073148bb483268bdcd62d4941cc520c4102d1cd62d4941cc520c4db4831134f64f64b9c7ac6b45c0ad0a284f0423098000803f8c419ee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188dbdcd62d4941cd1080628210202906281f47b9ac5a928398b10806232040418a063ee6b16a4a0e62922100c44100c50314fa02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b47358b5250731483136f358b5250731483102212094831175a0864ea59329f442824ca8ee0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b9ac5a92838403140c52100a419345922c91643a3055c2ae0e303a347b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a87743b9e14d1264b3070b2053c15008e6930001007f08833dcd62d4941cc520c500c100520c45dee6b16a4a0e6080628120802906281b418a0636c50314dbdcd62d4941cc520c500c100520c45dee6b16a4a0e6080628120802906281b418a0636c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c410290202906236f7358b525073442018a084080a418a07d1ee6b16a4a0e62c420188c8101062818fbdcd62d4941cc52442019d02018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b5250731483082284094831175aa878ecd982a944c838cd0f30f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b8feb0d602dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a7b27b25ce3d635a2e056851427821184c000401fc620cf7358b5250731483884005393dcd62d4941cc520e210291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96307b9ac5a928398a41882052040520c46dee6b16a4a0e68840314108101483140fa3dcd62d4941cc58840311902020c5031f7358b525073149108062208062818a7d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188110904a4188bad0432752c994fa214126547707a5930003007f88e30029064dee6b16a4a0202906281808029064dcd62d4941c2018a0629080520c9a2c91648b21d182ae15707181d1a3dcd62d4941cc522ed20c9a2f7358b52507314831040b47358b5250731483136d20c44d43ba1dcf0a689325983859029e0a80473498000803f84419183dcd62d4941cc520c410297b9ac5a928398a418a018283dcd62d4941cc520c4103554d95362bfe0c9026009801b203e387b9ac5a928398a4189a61c1fb9ac5a928398a418a018200a4188bbdcd62d4941cc100c502c100520c503683140c6d8a0629b7b9ac5a928398a418a018200a4188bbdcd62d4941cc100c502c100520c503683140c6d8a0629b7358b5250708062818a420148326f7358b5250731483884005393dcd62d4941cc520e210291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96307b9ac5a928398a41882052040520c46dee6b16a4a0e68840314108101483140fa3dcd62d4941cc58840311902020c5031f7b9ac5a928398a4884033a0403140c53e80a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d1cd62d4941cc520c4dbee6b16a4a0e629061045081290622eb550f1d9b305528990719a1e61e964c000c01fe238c00a41937b9ac5a928080a418a060200a419371fd61ac05b8435897358b525073148bb483268bdcd62d4941cc520c4102d1cd62d4941cc520c4db4831134f64f64b9c7ac6b45c0ad0a284f0423098000803f8c419ee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188dbdcd62d4941cd1080628210202906281f47b9ac5a928398b10806232040418a063ee6b16a4a0e62922100c44100c50314fa02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b47358b5250731483136f358b5250731483102212094831175a0864ea59329f442824ca8ee0f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b9ac5a92838403140c52100a419345922c91643a3055c2ae0e303a347b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a87743b9e14d1264b3070b2053c15008e6930001007f088339ac5a928398a418a010100a4188ba0c502ec5029757b9ac5a9283982018a045a00a4193460f7358b52507314831040a5ee6b16a4a0e629062806080290622eaf7358b52507304031408b401483140da0c5031b62818a6dcd62d4941c2018a0629080520c9bdcd62d4941cc520e210014e4f7358b52507314838840a47358b52507314838b6ca9a6274857358b5250731483658c1ee6b16a4a0e6290620814810148311b7b9ac5a92839a2100c5042040520c503e8f7358b525073162100c46408083140c7dee6b16a4a0e62922100ce8100c50314fa02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b47358b5250731483136fb9ac5a928398a4184114204a4188bad543c766cc154a2641c6687987a5930003007f88e30029064dee6b16a4a0202906281808029064dc7f586b016e10d625cd62d4941cc522ed20c9a2f7358b52507314831040b47358b5250731483136d20c44d3e13e12ef1eb1ad1702b428a13c108c26000200fe310655a529018302b9ac5a928398a4189b7dcd62d4941cc51006122120418405dee6b16a4a0e629040185090184052e80a426945ee6b16a4a0e6290620814bdcd62d4941cc520c510c100520c45dcd62d4941cc520c5008080520c45d5ee6b16a4a0e6080628116802906289b418a2636c51314dbdcd62d494040520c5130100520c9b9ac5a92838403144c52100a4193526f7358b52507314839040a47358b5250731483936fb9ac5a928398a41c82002a2a6532422110922dcd62d4941cc520d96517b9ac5a928398a41882052040520c46d283dcd62d4941cc520c4102902029062368bdcd62d4941cd2080628090202906289f47b9ac5a928398b20806232040418a263ef7358b525073149208067408062898a7d01484dcd62d4941cc520c5208082029065d37b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c2092102520c45db0a9ccb084f09e13c2784f09e13c2784f09dcf3175289f1041611d0b4e000e00ff21ca00520c9a0c1ef1d340f181dcd62d4941cc522ed20c9a4f7358b52507314831040b47358b5250731483136d20c44d6eb5f951140d3cf3922b428a13c108c26000600fe310662ee2edfddfd82a02a305b9ac5a928398a4189b7dcd62d4941cc520c410017b9ac5a928398a4188200ad900ea09303c6077358b525073148365a419340a4184bb53fa9f7d13e89e52eb074c031015e08e6930001003f10c52727b9ac5a928398a41c42052a4f7358b52507314838840a4080a41c4da027b9ac5a928398a41c42052040520cba707b9ac5a928398a4188205239ac5a928398a4189b6bdcd62d4941cc200e2122d0202907191f49ee6b16a4a0e62880388568101071918fb9ac5a928398a4100710904038c8c53e80a426a4dee6b16a4a0e62906208148e6b16a4a0e6290626df7358b5250731483104005454ca64844221245b9ac5a928398a41b2d20e25d02907109b60db0f40e2bc578af15e2bc578af15e2bc577a0d1d64ab1250438742d38003803f88629b3b3602d5857358b52507314838b6fb9ac5a928398a41c42002f7358b52507314838840150330322041560a80a8c16e6b16a4a0e62906cb183dcd62d4941cc520c4102902029062368f7358b525073162100c46408083140db9ac5a928398a488403110403140a6d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205af7358b5250731483104105e1e127267878816e6b16a4a0e6290626de6b16a4a0e629062044241290622ec9e4413b83b83362bd2a52310f80846130003003f88e30029064dee6b16a4a0202906284408e6b16a4a020290626d80a4194480080a4197520d0511c02029068368341ca230040520d073ed073144500808341cc7da02528880100d07314fa02909bdcd62d494040520c519011cd62d494040520c4da7358b525010148365a41a0ba0520d0136866e49c9392724e49c9392724d257f2ae4be840fc1121f034968c000407fc431400a41937b9ac5a9283840418a050a00a41935b516985a6092f8ae42b901e003e387b9ac5a928398a45da419345ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b6906226c1db076c00b002bfa2fcf07a01d302c80987130001003f08832307b9ac5a928398a41882052e6b16a4a0e629062804060f7358b52507314831040d51aa991eb23d032a04cc09980e10108f1ee6b16a4a0e629062694707183dcd62d4941cc520c410297358b525073148314020307b9ac5a928398a4188206ae6b7225c0ca8195026604cc070808478f7358b52507314831348383

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v5Checked {F : Frame R 3} (h : Rules F branch16v4Rules) : Blocked F branch16v5 :=
  certified (q := branch16v5) (w := branch16v5Data) h (by decide +kernel)

def branch16v5Rules : List Pattern := branch16v4Rules ++ [branch16v5]

def branch16v6 : Pattern := ⟨17,[(0,3),(0,4),(0,5),(1,4),(1,5),(2,0),(2,16)]⟩
def branch16v6Data : ℕ := 0x2307b9ac5a928398a41882052f7358b5250731483140304014831177358b525073040520c50201483140da0c5031b62818a6dee6b16a4a0e629062806080290622ee6b16a4a0e6080a418a0402906281b418a0636c50314db9ac5a92838403140c52100a41937b9ac5a928398a41c420029c9ee6b16a4a0e62907108148e6b16a4a0e6290716d9534c4e90ae6b16a4a0e62906cb183dcd62d4941cc520c410290202906236e6b16a4a0e68840418a04101483140fa3dcd62d4941cc58840311902020c5031f7b9ac5a928398a4884033a0403140c53e80a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d1cd62d4941cc520c4dbee6b16a4a0e629061045081290622eb4b0ddd73305528990719a1e61e964c000c01fe238c00a41937b9ac5a928080a418a060200a419371ad57aac5b8435897358b525073148bb483268bdcd62d4941cc520c4102d1cd62d4941cc520c4db4831134f14f14b4c78468c598ad0a284f0423098000803f8c419ee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188db9ac5a92839a210106281040520c503e8f7358b525073162100c46408083140c7dcd62d4941cc52442018882018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e629062044241290622eb370b5d232653e885049951dc1e964c000c01fe238c00a41937b9ac5a928080a418a060200a41937358b5250708062818a4201483268aac5562aa7410ab855c1c607468f7358b525073148bb483268bdcd62d4941cc520c4102d1cd62d4941cc520c4db483113509e84f3ae99acc5a5f01640a782a011cd26000200fe11067358b525073148314020201483117418a05d8a052ee6b16a4a0e60806281484029064d183dcd62d4941cc520c410297b9ac5a928398a418a018200a4188bbdcd62d4941cc100c502c100520c503683140c6d8a0629b7358b5250708062818a420148326f7358b5250731483884005393dcd62d4941cc520e210291cd62d4941cc520e2db2a6989d215cd62d4941cc520d96307b9ac5a928398a41882052040520c46dcd62d4941cd1080628148202906281f47b9ac5a928398b10806232040418a063ef7358b525073149108067408062818a7d01484dcd62d4941cc520c5108082029065d27b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c208a102520c45d6961bbae660aa51320e3343cc3d2c98001803fc47180148326f7358b5250101483140c040148326e35aaf558b7086b12e6b16a4a0e6291769064d17b9ac5a928398a4188205a39ac5a928398a4189b69062269e79e796e8f08d18b315a14509e0846130001007f18832aae9240c1815cd62d4941cc520c4dbee6b16a4a0e62880309108020c24dee6b16a4a0e629040185080184a4d01484d28bdcd62d4941cc520c410297b9ac5a928398a418a218200a4188bb9ac5a928398a418a010100a4188bb9ac5a9283982018a052100a418a26d062898db144c536f7358b5250101483144c040148326e6b16a4a0e100c5131484029064d49bdcd62d4941cc520e410291cd62d4941cc520e4dbee6b16a4a0e6290720800a8a994c908844248b7358b525073148365945ee6b16a4a0e6290620814810148311b4a0f7358b52507314831040a4080a4188da2f7358b525073482018a0b4080a418a27d1ee6b16a4a0e62c820188c8101062898fbdcd62d4941cc52482019d02018a2629f4052137358b5250731483148202080a41974dee6b16a4a0e62906208168e6b16a4a0e6290626df7358b5250731483082484094831176c2a732c213c2784f09e13c2784f09e13c2773cc5d4a27c410584742d38003803fc872801483268307bc74d03c6077358b525073148bb4832693dcd62d4941cc520c4102d1cd62d4941cc520c4db4831135b6579d3fd034f3ce48ad0a284f0423098001803f8c4198a98a97e57e40a80a8c16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802b61c3a824c0f181dcd62d4941cc520d969064d0290612ed41ea0df1ef8f78dba9dd1e0c40578239a4c000400fc43149c9ee6b16a4a0e6290710814a93dcd62d4941cc520e210290202907136809ee6b16a4a0e629071081481014832e9c1ee6b16a4a0e62906208148e6b16a4a0e6290626daf7358b52507308038848b4080a41c647d27b9ac5a928398a200e215a04041c6463ee6b16a4a0e6290401c424100e32314fa02909a937b9ac5a928398a4188205239ac5a928398a4189b7dcd62d4941cc520c4100151532992110884916e6b16a4a0e62906cb48389740a41c426d836c3d038af15e2bc578af15e2bc578af15de8347592ac49410e1d0b4e000e00fe218a6cecd80b5615cd62d4941cc520e2dbee6b16a4a0e6290710800bdcd62d4941cc520e2100540cc0c88105582a02a305b9ac5a928398a41b2c60f7358b52507314831040a4080a4188da3dcd62d4941cc58840311902020c5036e6b16a4a0e62922100c44100c5029b4052137358b5250731483144202080a419749ee6b16a4a0e6290620816bdcd62d4941cc520c41041787849c99e1e205b9ac5a928398a4189b79ac5a928398a4188110904a4188bb279104ee0ee0cd8af4a948c43e021184c000c00fe238c00a41937b9ac5a928080a418a110239ac5a928080a4189b602906512002029065d483414470080a41a0da0d07288c010148341cfb41cc511402020d0731f68094a220040341cc53e80a426f7358b52501014831464047358b52501014831369cd62d494040520d9690682e81483404da19b92724e49c9392724e49c93495fcab92fa103f04487c0d25a3000101ff10c50029064dee6b16a4a0e10106281428029064d6c1da2968a24be2b90ae407800f8e1ee6b16a4a0e6291769064d17b9ac5a928398a4188205af7358b5250731483104105b0f64880ae6b16a4a0e6290626da41889b051c146fddbf76fc3bea81e8074c0b20261c4c000400fc220ce6b16a4a0e629062804040290622e831009b1409bdcd62d4941cc10106280500520c9a307b9ac5a928398a41882052f7358b5250731483140304014831177b9ac5a9283982018a048200a418a06d062818db140c536e6b16a4a0e100c5031484029064dee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188db9ac5a92839a2100c5021040520c503e8f7358b525073162100c46408083140c7dee6b16a4a0e62922100ce8100c50314fa02909b9ac5a928398a418a2101040520cba4f7358b52507314831040b47358b5250731483136fb9ac5a928398a4184114204a4188bad2c3775ccc154a2641c6687987a5930003007f88e30029064dee6b16a4a0202906281808029064dc6b55eab16e10d625cd62d4941cc522ed20c9a2f7358b52507314831040b47358b5250731483136d20c44d3cf3cf2dd1e11a31662b428a13c108c26000200fe3106555d24818302b9ac5a928398a4189b7dcd62d4941cc51006122120418405dee6b16a4a0e629040185080184a4d01484d28bdcd62d4941cc520c410297b9ac5a928398a418a218200a4188bb9ac5a928398a418a010100a4188ba2f7358b525073040418a0b401483144da0c5131b62898a6dee6b16a4a0202906289808029064dcd62d4941c2018a2629080520c9a937b9ac5a928398a41c8205239ac5a928398a41c9b7dcd62d4941cc520e4100151532992110884916e6b16a4a0e62906cb28bdcd62d4941cc520c410290202906236941ee6b16a4a0e6290620814810148311b45ee6b16a4a0e69040314168101483144fa3dcd62d4941cc59040311902020c5131f7b9ac5a928398a4904033a0403144c53e80a426e6b16a4a0e629062904041014832e9bdcd62d4941cc520c4102d1cd62d4941cc520c4dbee6b16a4a0e629061049081290622ed854e65842784f09e13c2784f09e13c2784ee798ba944f8820b08e85a70007007f90e50029064d060f78e9a078c0ee6b16a4a0e6291769064d27b9ac5a928398a4188205a39ac5a928398a4189b6906226b77afea8aa069e79c915a14509e0846130003007f1883317f17eff6ff415015182dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c410056c907504981e303b9ac5a928398a41b2d20c9a041849b51da8e7cd3e69e42ead74a82fc15408e6930001003f10c52727b9ac5a928398a41c42052a4f7358b52507314838840a4080a41c4da027b9ac5a928398a41c42052040520cba707b9ac5a928398a4188205239ac5a928398a4189b6bdcd62d4941cc200e2122d0202907191f49ee6b16a4a0e62880388568101071918fb9ac5a928398a4100710904038c8c53e80a426a4dee6b16a4a0e62906208148e6b16a4a0e6290626df7358b5250731483104005454ca64844221245b9ac5a928398a41b2d20e25d020e212ec1160a7f4528a514a294528a514a294528a4f2da12c455848c848e85a70007007f10c5364e6705ab0ae6b16a4a0e6290716df7358b5250731483884005ee6b16a4a0e6290710802a0520504082ac15015182dcd62d4941cc520d96307b9ac5a928398a41882052040520c46d1ee6b16a4a0e62c420188c8120c402ee6b16a4a0e62922100c44100c502e80a426e6b16a4a0e629062884041014832e93dcd62d4941cc520c4102d7b9ac5a928398a41882082f0f093933c3c40b7358b5250731483136f358b525073148310221209483117647a1b9d71d719895e95291887c0423098001801fc47180148326f7358b52501014831422047358b5250101483136c0520ca240040520cba9068288e010148341b41a0e51180202906839f68398a22804041a0e63ed0129444008068398a7d01484dee6b16a4a020290628c808e6b16a4a020290626d39ac5a928080a41b2d20d05d020d012e85ce35c6b8d71ae35c6b8d71ad117caa94b482cf990d1e634968c000407fc431400a41937b9ac5a9283840520c500200a41935aff685da169258ada2b681e003e387b9ac5a928398a45da419345ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b6906226c123048bf52fd4beeafa607a01d302c80987130001003f088320f7358b5250731483104165cd62d4941cc520c50080c1ee6b16a4a0e629062081abbb37704ee098aad91401ae02a2054407f80a27937358b52507314831368000400020284

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v6Checked {F : Frame R 3} (h : Rules F branch16v5Rules) : Blocked F branch16v6 :=
  certified (q := branch16v6) (w := branch16v6Data) h (by decide +kernel)

def branch16v6Rules : List Pattern := branch16v5Rules ++ [branch16v6]

def branch16v7 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(1,4),(1,5),(2,0)]⟩
def branch16v7Data : ℕ := 0x7b9ac5a928398a4188200a83113622937b9ac5a9283982020c450a00a419341849bdcd62d4941cc5208030a10030949a02909bdcd62d4941cc520c410017b9ac5a928398a4188200a8c1ee6b16a4a0e6290620814bdcd62d4941cc520c500c100520c45d07b9ac5a9283982020c455a00a418a06d062818db140c536e6b16a4a0e100c5031484029064dee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188da0f7358b5250734420188ab4080a418a07d1ee6b16a4a0e62c420188c8101062818fbdcd62d4941cc52442019d02018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b5250731483082284094831175b0884ee5982a944c838cd0f30f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b92eb6d6c2dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a7e27e25fe3ee3722f856851427821184c000401fc620cabca5a0306057358b5250731483136dfddd25a6da6824304b9ac5a928398a41b2d20c9a906126d6fd5ace6cce08f07a06060d0000003f10c527b9ac5a928398a41c0206a040520cba0e012ee6b16a4a0e6290401c02401c0252e80a426945ee6b16a4a0e6290620814a117b9ac5a928398a41882052040520c46dee6b16a4a0e6290700800a727b9ac5a928398a41c0205239ac5a928398a41c1b654d313a42b9ac5a928398a41b2c5ee6b16a4a0e68040311568101483144fa3dcd62d4941cc58040311902020c5131f7358b525073149008062208062898a7d01484dcd62d4941cc520c5008082029065d27b9ac5a928398a4188205a39ac5a928398a4189b79ac5a928398a4188100904a4188bad351d75ec994fa214126547707a5930003007f80e1344688c4d8982704e58b7358b5250731483136fb9ac5a928398a41882002f7358b5250731483104015edc7308f070b0ee6b16a4a0e62906cb483817520e012e9da9da95e95e9448d08b80bd0a30846130001003f10c50029064d01483289001014832ea41a0a238040520d06d068394460080a41a0e7d01068398fb404a51100201a0e629f4052137b9ac5a928080a418a110239ac5a928080a4189b4e6b16a4a0202906cb483417520d012ec06b89b61d7d9a763ca923c70513000001ff10c50029064d01483288e01014832ea419ca230040520ce6d0106731b67094a2200403398a6d01484dee6b16a4a0e10148314008e6b16a4a0e1014836da419cba90670974b107b88d12b0a013e428cca22000001fe218a00520c9bd53e35f1ac25212866b18d81d1a3dcd62d4941cc522ed20c9a0f7358b52507314831040b5ee6b16a4a0e6290620820b83820cb101dcd62d4941cc520c4db48311341af061415c0e3036204400dce1a0000007e1106418804dcd62d4941cc5240201888031109b1109b111250a000311125d888941827000c444a0dbdcd62d4941cc1014831250031112839f62225073237358b525073149008062200c442639ac5a92100c4ab489100a1181489100ba9064d07b9ac5a928398a4188205a39ac5a928398a4189b6906226e6384cfef09b64566d504ec941e945400000ffd220c0405213405224a2400405224ba9128288e010148941b44a0e51180202912839f44a0e6308a0101128398faf7358b5250731490100664080a42639ac5a92100c4ab01484d183dcd62d4941cc520c410291cd62d4941cc520c4da7358b525073148365a44937358b5250731483105d7e0bda722d197b2a13e0760738d210ab2a000007fe218a0031109b1109b1110509c00311105dee6b16a4a0e6080a41892801888839b62220e63ee6b16a4a0e62920100c44018884c7358b5250100c4bb488100a1181488100ba9064d07b9ac5a928398a4188205a39ac5a928398a4189b6906226ceb26b8663901915193122870513000001ff40830101484d01488288e01014882ea441ca2300405220e6d10731445008088398daf7358b5250731490100664080a42639ac5a928080625d80a426f7358b52501014831422047358b52501014831369cd62d494040520d969104dcd62d4941cc520c4175df0dbd932db520768e10dc18e1e964c000007fc43140062213410148519c04101485d00a43946601040521cda010e128ca020808731b410149a7b9ac5a9283840520e113239ac5a9283840520e0ea7358b52507080a41b69cd62d4941c2029197dcd62d4941c20290628411cd62d4941c202906db00a4394610100a4397443849ba3d670aaeea25a8c91fc66511000000ff20070018884dee6b16a4a0e6080a418828018884d493a49d0918284cd06d819da35cd62d4941cc555f7358b525073040520c4340148326f7358b52507314401848840106126c252680a426f7358b5250731483104005ee6b16a4a0e6290620802a307b9ac5a928398a41882052f7358b5250731483140304014831177b9ac5a92839820290624a00a418a06d062818db140c536e6b16a4a0e100c5031484029064dee6b16a4a0e6290710800a727b9ac5a928398a41c4205239ac5a928398a41c5b654d313a42b9ac5a928398a41b2c60f7358b52507314831040a4080a4188da0f7358b5250734420188824080a418a07d1ee6b16a4a0e62c420188c8101062818fbdcd62d4941cc52442019d02018a0629f4052137358b5250731483144202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b5250731483082284094831175b0884ee5982a944c838cd0f30f4b26000600ff11c600520c9bdcd62d494040520c5030100520c9b92eb6d6c2dc21ac4b9ac5a928398a45da419345ee6b16a4a0e62906208168e6b16a4a0e6290626da41889a7ca7ca5e63ee3722f856851427821184c000401fc620cab6a540306057358b5250731483136dfadcf5a3da3824304b9ac5a928398a41b2d20c9b9ac5a928398a41882ebb37a4fa279f618415a0c0c1a0000007e218a4f7358b52507314838040d4080a41977358b52507314401c02420107009770094ba02909a517b9ac5a928398a41882052845ee6b16a4a0e6290620814810148311b7b9ac5a928398a41c020029c9ee6b16a4a0e62907008148e6b16a4a0e6290706d9534c4e90ae6b16a4a0e62906cb17b9ac5a92839a0100c4412040520c513e8f7358b525073160100c46408083144c7dcd62d4941cc52402018882018a2629f4052137358b5250731483140202080a419749ee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e629062040241290622eb4d475d7b2653e885049951dc1e964c000c01fe0384d11a231362609c13962dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c410057b71cc23c1c2c3b9ac5a928398a41b2d20e05d0700934ea4ea4ac4ac472465c5985c04f0423098000801f88628014832680a4194480080a4197520d0511c02029068368341ca230040520d073ed073144500808341cc7d00d07314fa02909bdcd62d494040520c508811cd62d494040520c4da7358b525010148365a41a0ba0d0126bf2b39a218725a2628a422870513000001ff10c50029064d01483288e01014832ea419ca230040520ce6d06709445008083398da019cc53680a426f7358b52507080a418a0047358b52507080a41b6d20ce5d0670934a905b80baaa69d934400cca22000001fe218a00520c9bd8de52f29421610a66218b81d1a3dcd62d4941cc522ed20c9a0f7358b52507314831040b5ee6b16a4a0e6290620820b83820cb101dcd62d4941cc520c4db4831136b65acc41960e3036204400dce1a0000007e110641ee6b16a4a0e629062082ebdcd62d4941cc520c41001587cb04adc7009c013801b6036c0423c7b9ac5a928398a41b02013

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v7Checked {F : Frame R 3} (h : Rules F branch16v6Rules) : Blocked F branch16v7 :=
  certified (q := branch16v7) (w := branch16v7Data) h (by decide +kernel)

def branch16v7Rules : List Pattern := branch16v6Rules ++ [branch16v7]

def branch16v8 : Pattern := ⟨16,[(0,3),(0,4),(0,5),(1,4),(1,5)]⟩
def branch16v8Data : ℕ := 0x418824d882526f7358b5250700e02094814080a41977b9ac5a928388202907082040520e06dcd62d4941cc2080a41c08202907039f7358b52507314410107020808381cc7dcd62d4941cc5208201c08201c0e629f4052134a2f7358b52507314831040a47358b52507014831369cd62d4941c0520d97dcd62d4941c0520c418c11cd62d4941c0520c4dbee6b16a4a0e629062080e812907039b56b9e53ca794f29e53ca794f29e51d1fb3785f4b88f89501a4b46000201fe218a0a41c09abdcd62d4941cc01c04122d02029065dcd62d4941cc2080a41c08202907036f7358b5250730083104a9408083818db9ac5a928398a410403810403818a6d01484d17b9ac5a9283980520c415a39ac5a9283980520db79ac5a9283980520c4ebcd62d4941cc0104a41c082520e0636f8be2d96ec9b9f5775363a4705130001007f10c50520e04d27b9ac5a928398a41c2205af7358b5250731483844105e1e127267878816e6b16a4a0e6290706d9c9ee6b16a4a0e6290708814a93dcd62d4941cc520e1102902029070369ee6b16a4a0e6290708816810148381b45ee6b16a4a0e629070105481014832e93dcd62d4941cc2080708ad0202907091f7358b525073144100e11208083848c7dcd62d4941cc5208201c08201c24629f405213526f7358b52507314831040a47358b5250731483136fb9ac5a928398a41882002a2a6532422110922dcd62d4941cc520d966f7358b52507314831040b47358b5250731483136fb9ac5a928398a4188203a04a41c226dae719db2a674ce99d33a674ce99d33a674ce5542c75ce59069661d0b4e000e00fe218a77ae300b5615cd62d4941cc520e0dbee6b16a4a0e6290708800bdcd62d4941cc520e11005462c6288105582a02a305b9ac5a928398a41b2f358b525073161100c41288083104db9ac5a928398a484403114403104a6d101484d183dcd62d4941cc520c4102922029065d07b9ac5a928398a4188205a440520c46dcd62d4941cc520c410409cd62d4941cc520c4175d7dc4433b33b2c224922d1a91250846130003003f80e10520e04dcd62d4941cc520e0208082029065d1ee6b16a4a0e6288201c0c8120e002ef7358b525073082020e014080a426e6b16a4a0e62904100e079ac5a928398a4888201904052137358b5250731483808202080a4197405213405224a2400405224bbdcd62d4941c41014838410202912836e6b16a4a0e61040520e0410148941cfa3dcd62d4941cc5104038190202250731f7358b5250731491104032080a426e6b16a4a0e62904100e0795d891015cd62d49104055580a426945ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c5ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b525073148310407409483817672bfd7faff5febfd7faff5e6b3b47e50c1a5f6b8cf914b1a4b46000207fe918a0202909b9ac5a928398a41c04101040520cba02909bdcd62d4941c410148384102029105dcd62d4941cc2080a41c082029107368f7358b525073144100e06408088398db9ac5a928398a4888201904052137358b5250731482080703caec4880ae6b16a4a0410157602909a517b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb17b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c4101d02520e05d87ed5dabb576aed5dabb576aec9d1a94307d7dae33e452c692d1800080ffa0628080a426f7358b525071040520e004080a426f44ed0ed0e7ee0f74e0e006c60f7358b525073155602909a517b9ac5a928398a41882052f7358b525073148314430401483117422f7358b52507314831040a4080a4188dbdcd62d4941cc520e010014e4f7358b52507314838040a47358b5250731483836ca9a6274857358b525073148365af7358b52507340031048b4080a418a27d17b9ac5a928398b000c415a040418a263ee6b16a4a0e62920018824100c51314fa02909a0f7358b52507314831040d4080a4197520c45dcd62d4941cc520c41759fb1d18327f3ec5e0b00e118e1e964c000c01fe038400a419341ee6b16a4a0e6080a41896802906289b418a2636c51314dbdcd62d494040520c5130100520c9b9ac5a92838403144c52100a41937b9ac5a928398a418a218200a4188ba117b9ac5a928398a41882052040520c46dee6b16a4a0e6290700800a727b9ac5a928398a41c0205239ac5a928398a41c1b654d313a42b9ac5a928398a41b2d7b9ac5a92839a00188245a040520c513e889ee6b16a4a0e62c003090a8101062898fa7b9ac5a928398a480061120403144c53e80a42683dcd62d4941cc520c4103502029065d4831177358b5250731483105d685481626a30ff1782c03846387a5930003007f80e10029064d07b9ac5a92839820290625a00a418a26d062898db144c536f7358b5250101483144c040148326e6b16a4a0e100c5131484029064d49bdcd62d4941cc520e410291cd62d4941cc520e4dbee6b16a4a0e6290720800a8a994c908844248b7358b525073148365945ee6b16a4a0e6290620814810148311b7358b5250731483848202080a419741ee6b16a4a0e69040418968101483144fa0f7358b525073164100c4b408083144c7dee6b16a4a0e62924100ce8100c51314fa02909b9ac5a928398a418a4101040520cba6f7358b52507314831040b47358b5250731483136fb9ac5a928398a4184124204a41c0bb57d2693b0a614c298530a614c298530a614ba062ea513e2082c23a169c001c01fe439400a419340ebd4b9d01e303b9ac5a928398a45da419349ee6b16a4a0e62906208168e6b16a4a0e6290626da41c09a0a6fda540a7f53bc9c00b2053c15008e6930003007f18832937b9ac5a928398a41c8205239ac5a928398a41c9b7dcd62d4941cc520e4100151532992110884916e6b16a4a0e62906cb28bdcd62d4941cc520c410290202906236e6b16a4a0e629070904041014832e83dcd62d4941cd20808312d0202906289f41ee6b16a4a0e62c82018968101062898fb9ac5a928398a490403110403144c53e80a426e6b16a4a0e629062904041014832e9bdcd62d4941cc520c4102d1cd62d4941cc520c4dbcd62d4941cc520c4104882520e05da968e49383f07e0fc1f83f07e0fc1f83f07dcb30d51e9dd0195c1d0b4e000e00ff21ca00520c9b1d5876c03e01cf047823c11e08f0408e6937358b525073148bb4832693dcd62d4941cc520c4102d1cd62d4941cc520c4db483813423b05236b0d6a356ad4b82dc0ac816404c3898001803f84419108c4230d7c35e03000c0e16e6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802a34c03c809b0111c1dcd62d4941cc520d962f7358b52507314831040b5ee6b16a4a0e6290620820b61ec91015cd62d4941cc520c4dbee6b16a4a0e629062080e81290702ed927649d7575d5d5625da970823204440987130001003f10c52744c8cf893cdb4802bbc4b9ac5a928398a41b2c0520ca240040520cba020d0511c02029068368068394460080a41a0e7d00d073184500808341cc7d00d07314e220040341cc53e80a4268c1ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c1ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b52507314831040747358b5250731483105d637c267b0e1596ad057071c9007a593000001ff10c5202906511c02029065d01067288c010148339b403398a228040419cc6d00ce629844008067314da02909a307b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb07b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c4101d1cd62d4941cc520c4175fd3abd770faf2a46cd0c199444000003fc431480a4194460080a4197404198a2280404198ba0198a5110020198a5d01484dee6b16a4a0e6290620800a307b9ac5a928398a4188205239ac5a928398a4189b654d313a42b9ac5a928398a41b2c1ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b52507314831040747358b5250731483105d6093c9700cdd8f9b121419163c000001fc4314b89b71346c00d8011be12e403abc6b9ac5a928398a45d83dcd62d4941cc520c410350a41889bdcd62d4941cc520c410617b9ac5a928398a41882002f7358b5250731483104015cae5542a0f95112d235cd62d4941cc520d96906226e6b16a4a0e6290620badfa9bf1f7dd817500dc018401d5e34000000fc0104

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v8Checked {F : Frame R 3} (h : Rules F branch16v7Rules) : Blocked F branch16v8 :=
  certified (q := branch16v8) (w := branch16v8Data) h (by decide +kernel)

def branch16v8Rules : List Pattern := branch16v7Rules ++ [branch16v8]

def branch16v9Data : ℕ := 0xf7358b5250731483104095ee6b16a4a0e6290620820bdcd62d4941cc520c410417b9ac5a928398a418820ca831049b104a4dee6b16a4a0e01c041290281014832ef7358b525071040520e104080a41c0db9ac5a928398410148381040520e073ee6b16a4a0e62882020e04101070398fbdcd62d4941c05208238050201c0e629f4052134a2f7358b52507314831040a47358b52507014831369cd62d4941c0520d97dcd62d4941c0520c418c11cd62d4941c0520c4dbee6b16a4a0e629062080e812907039b5709ef3de7bcf79ef3de7bcf79ef1e5fdb7d5f4b88f89501a4b46000201fe218a0a41c09a0f7358b52507300a41882642907026bdcd62d4941cc520e1102d00520e05d17b9ac5a928398a41c0206200a4193708809a0f7358b525073148100c4b41c2202977b9ac5a9283982020e110a00a41937358b5250731483908202080a41974f7358b52507314838440b4080a41c0da2f7358b52507314838082a4080a419749ee6b16a4a0e6288201c16811c2202ee6b16a4a0e62904100e0411c22029b405213526f7358b52507314831040a509bdcd62d4941cc520c4102922029062368c1ee6b16a4a0e629072081491014832ea3dcd62d4941cc520e1102d1cd62d4941cc520e0dbee6b16a4a0e6290708800ab47b9ac5a928398a41c2205239ac5a928398a41c1b654d313a42b9ac5a928398a41b2cdee6b16a4a0e6844031044910148314cfa4f7358b525073161100c4b48808314cc7dcd62d4941cc524220188a2018a6629f4405213460f7358b52507314831040a4880a419741ee6b16a4a0e6290620816910148311b7358b52507314831041027358b5250731483105d7b56e1cbb6da24448891122244488911222444877ecd95c29c43065079ad48007803fc0709074fb0fb0078c0ee6b16a4a0e6290626df7358b5250731483104005ee6b16a4a0e6290620802a6144084082ac15015182dcd62d4941cc520d966f7358b52507314831040b5ee6b16a4a0e6290620820b61ec91015cd62d4941cc520c4dbee6b16a4a0e629062080e812907089b73e73e7046c3e84644e085fc11788704830a8003801f886280148326f7358b5250101483844504080a41c0da2f7358b52507314838082a4080a41977b9ac5a9281040520e1102040520cbbdcd62d4941c41010708850202906836e6b16a4a0e6104041c22410148341cfb9ac5a928398a2080708904041a0e63ef7358b525011c22029050408068398a7d01484dee6b16a4a0202906294c08e6b16a4a020290626d39ac5a928080a41b2c9ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b525012907088050409483844db39df5aed5dabb576aed5dabb5769fb1fe00b83600ba10115b1bab4a000603fe218a00520c9bdcd62d4941c202907088100520c9add3675b3a9ea8f547aa07401d1a3dcd62d4941cc522ed20c9a4f7358b52507314831040b5ee6b16a4a0e6290620820bc3c24e4cf0f102dcd62d4941cc520c4db483844bb561a35cdde6ef3459230fd879815a08e6930003003f08830520e04dcd62d4941cc520e0208082029065d1ee6b16a4a0e6288201c0c811c004dcd62d4941cc5208201c0823800a5d01484d28bdcd62d4941cc520c410297b9ac5a928398a418a218200a4188ba117b9ac5a928398a41882052040520c46dee6b16a4a0e6290700800a727b9ac5a928398a41c0205239ac5a928398a41c1b654d313a42b9ac5a928398a41b2f358b5250734003104a42080a418a27d17b9ac5a928398b000c4112040418a263ee6b16a4a0e62920018824100c51314fa02909a0f7358b52507314831040c4080a4197520c45dcd62d4941cc520c41759e91ad7ea7f3ec5e0b00e118e1e964c000c01fe038400a419341ee6b16a4a0e6080a41896802906289b418a263683dcd62d4941cc52040312d003144c536f7358b5250101483144c040148326e6b16a4a0e100c5131484029064d49bdcd62d4941cc520e410291cd62d4941cc520e4dbee6b16a4a0e6290720800a8a994c908844248b7358b525073148365945ee6b16a4a0e6290620814810148311b7358b5250731483848202080a419741ee6b16a4a0e69040418968101483144fa0f7358b525073164100c4b408083144c7dcd62d4941cc52482018882018a2629f4052137358b5250731483148202080a41974dee6b16a4a0e62906208168e6b16a4a0e6290626de6b16a4a0e629062082441290702ed4b47249c1f83f07e0fc1f83f07e0fc1f83ee5986a8f4ee80cae0e85a70007007f90e50029064d026f3ee60078c0ee6b16a4a0e6291769064d27b9ac5a928398a4188205a39ac5a928398a4189b690702684cc0815baa5951d26d82c814f0540239a4c000c01fc220c8c3c61e24b12502d0169a2dcd62d4941cc520c4dbee6b16a4a0e6290620800bdcd62d4941cc520c410054af81dc097020343b9ac5a928398a41b2c5ee6b16a4a0e6290620816bdcd62d4941cc520c410416c3d92202b9ac5a928398a4189b7dcd62d4941cc520c4101d02520e05d6a2b5158bac5d5b6aa154a84501070473498000801f88629c2f653f912ae4c029384b9ac5a928398a41b2c0520ca240040520cba020d0511c02029068368068394460080a41a0e7d00d073184500808341cc7d00d07314e220040341cc53e80a4268c1ee6b16a4a0e62906208148e6b16a4a0e6290626d39ac5a928398a41b2c1ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b52507314831040747358b5250731483105d637c267b0e1596ad057071c9007a593000001ff10c5202906511c02029065d01067288c010148339b403398a228040419cc6d00ce629844008067314da02909a307b9ac5a928398a4188205239ac5a928398a4189b4e6b16a4a0e62906cb07b9ac5a928398a4188205a39ac5a928398a4189b7dcd62d4941cc520c4101d1cd62d4941cc520c4175fd3abd770faf2a46cd0c199444000003fc431480a4194460080a4197404198a2280404198ba0198a5110020198a5d01484dee6b16a4a0e6290620800a307b9ac5a928398a4188205239ac5a928398a4189b654d313a42b9ac5a928398a41b2c1ee6b16a4a0e62906208168e6b16a4a0e6290626df7358b52507314831040747358b5250731483105d6093c9700cdd8f9b121419163c000001fc43148c4518886c00d8011be12e403abc6b9ac5a928398a45d83dcd62d4941cc520c410310a41889bdcd62d4941cc520c410557b9ac5a928398a41882002f7358b5250731483104015cae5542a0f95112d235cd62d4941cc520d96906226e6b16a4a0e6290620bac97e92c9252c17500dc018401d5e34000000fc010483dcd62d4941cc520c4102d4b3f95d12ba254880e1010802100423c7b9ac5a928398a4189a5005fb9ac5a928398a4188209af7358b5250731483104105ee6b16a4a0e6290620832a0f7358b52507314831040b59ba23b52c394897358b5250731483134800b83dcd62d4941cc520c4102d4ec29cd60b5007080e1010802100423c7b9ac5a928398a4189a3005fb9ac5a928398a4188204a9f54024001cbc2b9ac5a928398a41882e2900fdcd62d4941cc520c410255097012000e5e15cd62d4941cc520c4170c807464e89e00480090f0ee6b16a4a0e6290620b8a303

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem branch16v9Checked {F : Frame R 3} (h : Rules F branch16v8Rules) : Blocked F blank :=
  certified (q := blank) (w := branch16v9Data) h (by decide +kernel)

theorem step16 {F : Frame R 3} (r0 : Rules F prior17) : Blocked F blank := by
  have r1 : Rules F branch16v0Rules := r0.expand (branch16v0Checked r0)
  have r2 : Rules F branch16v1Rules := r1.expand (branch16v1Checked r1)
  have r3 : Rules F branch16v2Rules := r2.expand (branch16v2Checked r2)
  have r4 : Rules F branch16v3Rules := r3.expand (branch16v3Checked r3)
  have r5 : Rules F branch16v4Rules := r4.expand (branch16v4Checked r4)
  have r6 : Rules F branch16v5Rules := r5.expand (branch16v5Checked r5)
  have r7 : Rules F branch16v6Rules := r6.expand (branch16v6Checked r6)
  have r8 : Rules F branch16v7Rules := r7.expand (branch16v7Checked r7)
  have r9 : Rules F branch16v8Rules := r8.expand (branch16v8Checked r8)
  exact branch16v9Checked r9

theorem three_done [Fintype V] (F : Frame R 3) : Blocked F blank := by
  have h0 : Rules F prior0 := no_rules F
  have h1 : Rules F prior1 := h0.expand (step1 h0)
  have h2 : Rules F prior2 := h1.expand (step2 h1)
  have h3 : Rules F prior3 := h2.expand (step3 h2)
  have h4 : Rules F prior4 := h3.expand (step4 h3)
  have h5 : Rules F prior5 := h4.expand (step5 h4)
  have h6 : Rules F prior6 := h5.expand (step6 h5)
  have h7 : Rules F prior7 := h6.expand (step7 h6)
  have h8 : Rules F prior8 := h7.expand (step8 h7)
  have h9 : Rules F prior9 := h8.expand (step9 h8)
  have h10 : Rules F prior10 := h9.expand (stepTriangle h9)
  have h11 : Rules F prior11 := h10.expand (step10 h10)
  have h12 : Rules F prior12 := h11.expand (step11 h11)
  have h13 : Rules F prior13 := h12.expand (step12 h12)
  have h14 : Rules F prior14 := h13.expand (step13 h13)
  have h15 : Rules F prior15 := h14.expand (step14 h14)
  have h16 : Rules F prior16 := h15.expand (stepcommon h15)
  have h17 : Rules F prior17 := h16.expand (step15 h16)
  exact step16 h17

end JacksonSmall

open JacksonSmall

theorem OMA.solution : OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1.H1 := by
  intro n d hd h3 hn G _ hor hs hdeg
  by_contra hno
  have b := layerBounds (m := 16) G hor hs hdeg hno
  obtain ⟨p,hp,len⟩ := large_path (m := 16) G.Adj (⟨0,by omega⟩ : Fin n)
  obtain ⟨F,f,t⟩ := realise b hp len
  have hcases : d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl
  · exact JacksonSmall.two_done F f t
  · exact JacksonSmall.three_done F f t

