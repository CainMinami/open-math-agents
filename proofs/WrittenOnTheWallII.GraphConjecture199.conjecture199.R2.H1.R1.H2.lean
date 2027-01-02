import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2_H1_R1
import Mathlib
/- Credit: @MagicalGirlEclipseRequiem; AI-assisted research. Source and license notices preserved. See https://github.com/MagicalGirlEclipseRequiem/prescribed-paths-lean -/

-- Source module Conjectures.WrittenOnTheWall.RadiusInducedTreeOrder
section
namespace WowRadius84
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/- A tree certificate records the order in which pendant vertices are added. -/
inductive Sprout (G : SimpleGraph V) : Finset V → Prop
  | start (a : V) : Sprout G {a}
  | grow {T : Finset V} (old : Sprout G T) (x y : V) (fresh : x ∉ T) (hy : y ∈ T)
      (edge : G.Adj x y) (only : ∀ z ∈ T, G.Adj x z → z = y) : Sprout G (insert x T)

lemma Sprout.lift {S : Set V} {T : Finset S} (h : Sprout (G.induce S) T) :
    Sprout G (T.image Subtype.val) := by
  induction h with
  | start a =>
    rw [Finset.image_singleton]
    exact .start a.val
  | @grow T _ x y hx hy e uniq ih =>
    rw [Finset.image_insert]
    apply Sprout.grow ih x y _ (Finset.mem_image_of_mem _ hy) e
    · intro z hz ez
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact congrArg Subtype.val (uniq w hw ez)
    · intro he
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp he
      exact hx (Subtype.ext hwe ▸ hw)

lemma Sprout.inhabited {T : Finset V} (ht : Sprout G T) : T.Nonempty := by
  cases ht with
  | start a => exact ⟨a, Finset.mem_singleton_self _⟩
  | grow _ x _ _ _ _ _ => exact ⟨x, Finset.mem_insert_self _ _⟩

lemma Sprout.uniform {T : Finset V} (ht : Sprout G T) (P : V → Prop)
    (step : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → P x → P y) :
    ∀ x ∈ T, ∀ y ∈ T, P x → P y := by
  induction ht with
  | start a => simp
  | @grow T _ x y _ hy e _ ih =>
    have he := Finset.mem_insert_self x T
    have sub := fun z (hz : z ∈ T) => show z ∈ insert x T from Finset.mem_insert_of_mem hz
    have same := ih (fun u hu v hv => step u (sub u hu) v (sub v hv))
    intro u hu v hv h
    have py : P y := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact step _ he _ (sub y hy) e h
      · exact same _ hu _ hy h
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact step _ (sub y hy) _ he e.symm py
    · exact same _ hy _ hv py

lemma Sprout.connected {T : Finset V} (ht : Sprout G T) :
    (G.induce (T : Set V)).Connected := by
  obtain ⟨x, hx⟩ := ht.inhabited
  let H := G.induce (T : Set V)
  let a : (T : Set V) := ⟨x, hx⟩
  refine (connected_iff_exists_forall_reachable H).mpr ⟨a, fun b => ?_⟩
  let P := fun z : V => ∃ h : z ∈ T, H.Reachable a ⟨z, h⟩
  have st : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → P u → P v := by
    rintro u _ v hv e ⟨hu, hr⟩
    exact ⟨hv, hr.trans (show H.Adj ⟨u, hu⟩ ⟨v, hv⟩ from e).reachable⟩
  obtain ⟨_, h⟩ := ht.uniform P st x hx b b.property ⟨hx, .rfl⟩
  exact h

lemma Sprout.sparse {T : Finset V} (ht : Sprout G T)
    (A : Set V) (hne : A.Nonempty) (sub : ∀ x ∈ A, x ∈ T) :
    ∃ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z → y = z := by
  induction ht with
  | start a =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun y hy z hz _ _ =>
      (Finset.mem_singleton.mp (sub y hy)).trans (Finset.mem_singleton.mp (sub z hz)).symm⟩
  | @grow T _ x y _ _ _ uniq ih =>
    by_cases hx : x ∈ A
    · refine ⟨x, hx, fun u hu v hv eu ev => ?_⟩
      exact (uniq u ((Finset.mem_insert.mp (sub u hu)).resolve_left eu.ne.symm) eu).trans
        (uniq v ((Finset.mem_insert.mp (sub v hv)).resolve_left ev.ne.symm) ev).symm
    · apply ih
      intro z hz
      exact (Finset.mem_insert.mp (sub z hz)).resolve_left (fun h => hx (h ▸ hz))

lemma Sprout.tree {T : Finset V} (ht : Sprout G T) : (G.induce (T : Set V)).IsTree := by
  refine ⟨ht.connected, ?_⟩
  intro v p hp
  let A : Set V := {x | ∃ w ∈ p.support, w.val = x}
  obtain ⟨_, ⟨w, hw, rfl⟩, hu⟩ := ht.sparse A ⟨_, v, p.start_mem_support, rfl⟩
    (by rintro _ ⟨u, _, rfl⟩; exact u.property)
  let q := p.rotate w hw
  have hq : q.IsCycle := Walk.IsCycle.rotate hw hp
  have mem : ∀ i, (q.getVert i).val ∈ A := fun i =>
    ⟨_, (p.mem_support_rotate_iff w hw).mp (q.getVert_mem_support i), rfl⟩
  apply hq.snd_ne_penultimate
  apply Subtype.ext
  exact hu _ (mem 1) _ (mem (q.length - 1)) (Walk.adj_snd hq.not_nil)
    (Walk.adj_penultimate hq.not_nil).symm

lemma shortest (hc : G.Connected) {x y : V} (p : G.Walk x y) (hp : p.length = G.dist x y) :
    ∃ T, Sprout G T ∧ x ∈ T ∧ y ∈ T ∧ T.card = p.length + 1 ∧
      ∀ z ∈ T, G.dist z y ≤ p.length ∧ (G.dist z y = p.length → z = x) := by
  induction p with
  | @nil x =>
    exact ⟨{x}, .start _, by simp, by simp, by simp, by simp⟩
  | @cons x b y e p ih =>
    rw [Walk.length_cons] at hp ⊢
    have ed := dist_eq_one_iff_adj.mpr e
    have bd : p.length = G.dist b y := by
      have := hc.dist_triangle (u := x) (v := b) (w := y)
      have := dist_le p
      omega
    obtain ⟨T, ht, hb, hy, hn, hz⟩ := ih bd
    have hx : x ∉ T := fun h => by have := (hz x h).1; omega
    refine ⟨insert x T, .grow ht x b hx hb e ?_, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem hy, by rw [Finset.card_insert_of_notMem hx, hn], ?_⟩
    · intro z hm ez
      apply (hz z hm).2
      have := hc.dist_triangle (u := x) (v := z) (w := y)
      have := dist_eq_one_iff_adj.mpr ez
      have := (hz z hm).1
      omega
    · intro z hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨hp.ge, fun _ => rfl⟩
      · have := (hz z hm).1
        exact ⟨by omega, fun _ => by omega⟩

lemma segment (hc : G.Connected) (x y : V) :
    ∃ T, Sprout G T ∧ T.card = G.dist x y + 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨T, ht, _, _, hn, _⟩ := shortest hc p hp
  exact ⟨T, ht, hn.trans (by rw [hp])⟩

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/- A separation after deleting c, recorded by a two-coloring of the other vertices. -/
lemma spread (hc : G.Connected) (P : V → Prop)
    (step : ∀ x y, G.Adj x y → P x → P y) (a : V) (ha : P a) : ∀ x, P x := by
  intro x
  obtain ⟨p⟩ := hc.preconnected a x
  induction p with
  | nil => exact ha
  | cons e _ ih => exact ih (step _ _ e ha)

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/- Failed deletion means that every non-separating vertex next to the
    separating core has only that one neighbor. -/
end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/- Mark two non-separating vertices so that a later layer can attach to them. -/
end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

end WowRadius84

namespace WowRadius84
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

end WowRadius84


end

-- Source module Conjectures.WrittenOnTheWall.LeafBoundTraceability
section
open SimpleGraph Finset

/- Connected sets and spanning trees. Enlarge a connected centre without decreasing its
boundary until it dominates. Give each remaining vertex a single attachment to the centre. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def fringe (G : SimpleGraph V) (s : Finset V) : Finset V := by
  classical
  exact univ.filter (fun v => v ∉ s ∧ ∃ u ∈ s, G.Adj u v)

@[simp] lemma mem_fringe {s : Finset V} {v : V} :
    v ∈ fringe G s ↔ v ∉ s ∧ ∃ u ∈ s, G.Adj u v := by
  classical
  simp [fringe]

lemma add_point {s : Finset V} (hs : (G.induce (s : Set V)).Connected)
    {a : V} (ha : a ∈ fringe G s) :
    (G.induce ((insert a s : Finset V) : Set V)).Connected := by
  obtain ⟨_, u, hu, e⟩ := mem_fringe.mp ha
  have h₁ : (G.induce ({a} : Set V)).Preconnected := Preconnected.of_subsingleton
  have ee : ((insert a s : Finset V) : Set V) = (s : Set V) ∪ {a} := by
    ext x
    simp
  rw [ee]
  exact connected_induce_union hs.preconnected h₁ hu (Set.mem_singleton a) e

variable [Nontrivial V] [DecidableRel G.Adj]

/- This is the exact spanning-tree assumption from the task. -/
end Wow190

/- Equality in the boundary bound. Adding one boundary vertex with a neighbour beyond the
boundary replaces exactly one point. Different distant vertices use disjoint portions of the
boundary. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {s : Finset V} {k : ℕ}

/- A connected centre that attains the uniform boundary bound. -/
variable [DecidableRel G.Adj]

end Wow190

/- A longest simple path through w. Indices run from zero through n, so n is the number of
edges. Only positions in this closed interval matter. -/
namespace Wow190
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ}

def On (p : ℕ → V) (n : ℕ) (v : V) : Prop := ∃ i, i ≤ n ∧ p i = v
def Touch (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) (v : V) : Prop :=
  ∃ i, i ≤ n ∧ G.Adj v (p i)

structure Line (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  inj : ∀ ⦃i j⦄, i ≤ n → j ≤ n → p i = p j → i = j
  adj : ∀ i, i < n → G.Adj (p i) (p (i+1))

structure Long (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) : Prop extends Line G p n where
  root : On p n w
  longest : ∀ {q m}, Line G q m → On q m w → m ≤ n

lemma Line.simple (l : Line G p n) :
    (List.ofFn fun i : Fin (n+1) => p i.val).Nodup := by
  apply List.nodup_ofFn.mpr
  exact fun a b e => Fin.ext (l.inj (Nat.le_of_lt_succ a.2) (Nat.le_of_lt_succ b.2) e)

lemma Long.exists_path [Fintype V] (G : SimpleGraph V) (w : V) :
    ∃ p n, Long G w p n := by
  classical
  let P := fun n => ∃ p, Line G p n ∧ On p n w
  have h0 : P 0 := ⟨fun _ => w,⟨by intros; omega,by intros; omega⟩,0,le_rfl,rfl⟩
  obtain ⟨p,h,r⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
  refine ⟨p,_,h,r,?_⟩
  intro q m a b
  have c := a.simple.length_le_card
  rw [List.length_ofFn] at c
  exact Nat.le_findGreatest (by omega) (show P m from ⟨q,a,b⟩)

lemma Line.ham [DecidableEq V] (l : Line G p n) (all : ∀ v, On p n v) :
    ∃ u v : V, ∃ a : G.Walk u v, a.IsHamiltonian := by
  let t := List.ofFn fun i : Fin (n+1) => p i.val
  have ne : t ≠ [] := by simp [t]
  have c : t.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [t,List.length_ofFn] at hi
    simp only [t,List.getElem_ofFn]
    exact l.adj i (by omega)
  refine ⟨_,_,Walk.ofSupport t ne c,?_⟩
  have hp : (Walk.ofSupport t ne c).IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact l.simple
  apply hp.isHamiltonian_iff.mpr
  intro v
  rw [Walk.support_ofSupport]
  obtain ⟨i,h,e⟩ := all v
  exact List.mem_ofFn.mpr ⟨⟨i,by omega⟩,e⟩

lemma Long.mem (_l : Long G w p n) (h : i ≤ n) : On p n (p i) := ⟨_,h,rfl⟩

lemma Long.ne (l : Long G w p n) (a : i ≤ n) (b : j ≤ n) (h : i ≠ j) : p i ≠ p j :=
  fun e => h (l.inj a b e)

lemma Long.again (l : Long G w p n) (a : Line G q n) (h : On q n w) : Long G w q n :=
  ⟨a,h,l.longest⟩

def rev (p : ℕ → V) (n i : ℕ) := p (n-i)

lemma rev_on : On (rev p n) n v ↔ On p n v := by
  constructor
  · rintro ⟨i,h,e⟩
    exact ⟨n-i,by omega,e⟩
  · rintro ⟨i,h,e⟩
    exact ⟨n-i,by omega,by simpa [rev,Nat.sub_sub_self h] using e⟩

lemma Long.flip (l : Long G w p n) : Long G w (rev p n) n := by
  refine l.again ⟨?_,?_⟩ (rev_on.mpr l.root)
  · intro i j a b e
    have := l.inj (Nat.sub_le n i) (Nat.sub_le n j) e
    omega
  intro i hi
  unfold rev
  rw [show n-i = n-(i+1)+1 by omega]
  exact (l.adj _ (by omega)).symm

lemma Long.head (l : Long G w p n) (o : ¬On p n v) : ¬G.Adj v (p 0) := by
  intro e
  let q := fun k => if k=0 then v else p (k-1)
  have a : Line G q (n+1) := by
    constructor
    · intro i j hi hj eq
      simp only [q] at eq
      split_ifs at eq
      · omega
      · exact (o ⟨_,by omega,eq.symm⟩).elim
      · exact (o ⟨_,by omega,eq⟩).elim
      · have := l.inj (by omega) (by omega) eq
        omega
    intro i hi
    by_cases h : i=0
    · simpa [q,h] using e
    simp only [q,if_neg h,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using l.adj (i-1) (by omega)
  obtain ⟨i,hi,eq⟩ := l.root
  have := l.longest a ⟨i+1,by omega,by simp [q,eq]⟩
  omega

lemma Long.tail (l : Long G w p n) (o : ¬On p n v) : ¬G.Adj v (p n) := by
  simpa [rev] using l.flip.head (mt rev_on.mp o)

lemma Long.head_on (l : Long G w p n) (e : G.Adj (p 0) v) : On p n v :=
  by_contra fun h => l.head h e.symm

def turn (p : ℕ → V) (j k : ℕ) := if k < j then p (j-1-k) else p k

lemma turn_on (h : j ≤ n) : On (turn p j) n v ↔ On p n v := by
  constructor
  · rintro ⟨i,a,e⟩
    unfold turn at e
    split at e <;> exact ⟨_,by omega,e⟩
  · rintro ⟨i,a,e⟩
    by_cases b : i < j
    · exact ⟨j-1-i,by omega,by rw [turn,if_pos (by omega),show j-1-(j-1-i)=i by omega,e]⟩
    exact ⟨i,a,by rw [turn,if_neg b,e]⟩

lemma Long.rotate (l : Long G w p n) (h : j ≤ n) (e : G.Adj (p 0) (p j)) :
    Long G w (turn p j) n := by
  refine l.again ⟨?_,?_⟩ ((turn_on h).mpr l.root)
  · intro i k hi hk eq
    unfold turn at eq
    split_ifs at eq <;> have := l.inj (by omega) (by omega) eq <;> omega
  intro i hi
  simp only [turn]
  split_ifs
  · rw [show j-1-i = j-1-(i+1)+1 by omega]
    exact (l.adj _ (by omega)).symm
  · rw [show j-1-i = 0 by omega,show i+1=j by omega]
    exact e
  · omega
  exact l.adj _ hi

end Wow190

/- Path operations. The splice reverses the segment after the skipped interval. The safety
hypothesis keeps the distinguished vertex w on the new path. -/
namespace Wow190
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ}

lemma Long.ends (l : Long G w p n) (o : ¬On p n v) (t : Touch G p n v) :
    ¬G.Adj (p 0) (p n) := by
  intro e
  obtain ⟨i,hi,vi⟩ := t
  have lt : i < n := lt_of_le_of_ne hi fun h => l.tail o (h ▸ vi)
  let q := fun k => if k < n-i then p (i+1+k) else p (k-(n-i))
  have eq : ∀ z, On q n z ↔ On p n z := by
    intro z
    constructor
    · rintro ⟨k,a,b⟩
      simp only [q] at b
      split at b <;> exact ⟨_,by omega,b⟩
    rintro ⟨k,a,b⟩
    by_cases h : i < k
    · exact ⟨k-(i+1),by omega,by simp only [q,if_pos (show k-(i+1)<n-i by omega)]; rw [show i+1+(k-(i+1))=k by omega,b]⟩
    exact ⟨n-i+k,by omega,by simp [q,b]⟩
  have h : Long G w q n := by
    refine l.again ⟨?_,?_⟩ ((eq w).mpr l.root)
    · intro k j a b same
      simp only [q] at same
      split_ifs at same <;> have := l.inj (by omega) (by omega) same <;> omega
    intro k hk
    simp only [q]
    split_ifs
    · rw [← Nat.add_assoc]
      exact l.adj _ (by omega)
    · rw [show i+1+k=n by omega,show k+1-(n-i)=0 by omega]
      exact e.symm
    · omega
    rw [show k+1-(n-i)=k-(n-i)+1 by omega]
    exact l.adj _ (by omega)
  apply h.tail (mt (eq v).mp o)
  simpa [q,Nat.sub_sub_self hi, Nat.not_lt.mpr (Nat.sub_le n i)] using vi

end Wow190

/- Choose w of minimum degree and d of second smallest degree, with ties repeated. Every other
vertex has degree at least d. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

omit [DecidableRel G.Adj] in
lemma fr (o : x ∉ s) (h : y ∈ s) (e : G.Adj y x) : x ∈ fringe G s :=
  mem_fringe.mpr ⟨o,_,h,e⟩

omit [Fintype V] [DecidableEq V] in
lemma one_con (G : SimpleGraph V) (x : V) : (G.induce (({x} : Finset V) : Set V)).Connected := by
  rw [coe_singleton]
  exact Connected.of_subsingleton

omit [DecidableRel G.Adj] in
lemma join {a : V} (c : (G.induce (s : Set V)).Connected)
    (h : x ∈ s) (e : G.Adj a x) :
    (G.induce ((insert a s : Finset V) : Set V)).Connected := by
  by_cases ha : a ∈ s
  · rwa [insert_eq_of_mem ha]
  exact add_point c (fr ha h e.symm)

def block (p : ℕ → V) (b i : ℕ) := (Icc b i).image p

omit [Fintype V] in
lemma block_mem (a : b ≤ k) (h : k ≤ i) : p k ∈ block p b i :=
  mem_image.mpr ⟨_,mem_Icc.mpr ⟨a,h⟩,rfl⟩

omit [Fintype V] in
lemma block_on (h : i ≤ n) (a : v ∈ block p b i) : On p n v := by
  obtain ⟨k,hk,e⟩ := mem_image.mp a
  exact ⟨_,(mem_Icc.mp hk).2.trans h,e⟩

omit [Fintype V] in
lemma pair_count {A B F : Finset V} (a : A ⊆ F) (b : B ⊆ F) (h : Disjoint A B) :
    A.card + B.card ≤ F.card := by
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset a b)

end Wow190

/- A scene consists of a longest path through w and a vertex v outside it with a neighbour on
it. The cases d at most two use a short connected interval. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- Ports are positions adjacent to v or to one of its neighbours outside the path. Short paths
through v give spacing and nonadjacency by splicing. -/
namespace Wow190
variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ}

lemma Long.prev (l : Long G w p n) (o : ¬ On p n u)
    (h : i < n) (e : G.Adj u (p i)) : ¬ G.Adj (p 0) (p (i+1)) := by
  intro adj
  apply (l.rotate h adj).head (mt (turn_on h).mp o)
  simpa [turn] using e

end Wow190

/- Assume v and the initial endpoint have no common neighbour. The interval between the last
endpoint neighbour and the first port gives a centre with saturated boundary. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- Rotate the other endpoint while keeping the first one fixed. Saturation forces every such
terminal vertex to equal w, which must therefore have degree one. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- A saturated boundary has room for at most two distant vertices other than w. When two occur,
even one unused boundary point gives a strong obstruction. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- Use a second saturated centre when the last port immediately precedes w. This rules out
three or more ports. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- Two ports. Treat a gap of two separately because its intermediate vertex can be replaced
without lengthening the path. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- One port. All neighbours of v outside the path must see that same port. They form, together
with v, a set of d vertices attached only there. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- The port and its predecessor form another saturated centre. Counting the first endpoint and
its neighbours gives a contradiction. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190

/- For a vertex with a neighbour outside the path, count rotated endpoints, successors of
attachment points and neighbours off the path on a single boundary. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

def Ahead (p : ℕ → V) (n : ℕ) (s : Finset V) : Finset V :=
  ((range n).filter (fun k => p k ∈ s)).image (fun k => p (k+1))

omit [Fintype V] in
lemma ahead : x ∈ Ahead p n s ↔ ∃ k, k < n ∧ p k ∈ s ∧ p (k+1)=x := by
  simp [Ahead,and_assoc]

def Plus (p : ℕ → V) (n : ℕ) (s : Finset V) := insert (p 0) (Ahead p n s)
def Minus (p : ℕ → V) (n : ℕ) (s : Finset V) := Plus (rev p n) n s

omit [Fintype V] in
lemma minus : x ∈ Minus p n s ↔ x=p n ∨ ∃ k, k < n ∧ p (k+1) ∈ s ∧ p k=x := by
  rw [Minus,Plus,mem_insert,ahead]
  simp only [rev,Nat.sub_zero]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨k,h,m,rfl⟩
    exact ⟨n-(k+1),by omega,by rwa [show n-(k+1)+1=n-k by omega],rfl⟩
  rintro ⟨k,h,m,rfl⟩
  refine ⟨n-(k+1),by omega,?_,?_⟩
  · rwa [show n-(n-(k+1))=k+1 by omega]
  rw [show n-(n-(k+1)+1)=k by omega]

omit [Fintype V] [DecidableRel G.Adj] in
lemma Long.ahead_size (l : Long G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Ahead p n s).card = s.card := by
  let I := (range n).filter fun k => p k ∈ s
  have eq : I.image p = s := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,m,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp m).2
    intro hz
    obtain ⟨k,hk,rfl⟩ := on z hz
    have lt := lt_of_le_of_ne hk (by rintro rfl; contradiction)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,hz⟩,rfl⟩
  have h : ∀ k ∈ I, k < n := fun k m => mem_range.mp (mem_filter.mp m).1
  have a : (I.image p).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact l.inj (h i hi).le (h j hj).le e)
  have b : (Ahead p n s).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact Nat.succ.inj (l.inj (h i hi) (h j hj) e))
  rw [eq] at a
  exact b.trans a.symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma Long.plus_size (l : Long G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Plus p n s).card = s.card + 1 := by
  rw [Plus,card_insert_of_notMem,l.ahead_size on nx]
  intro m
  obtain ⟨i,h,_,e⟩ := ahead.mp m
  have := l.inj h (by omega) e
  omega

end Wow190

/- Choose a small subset of the neighbours of v covering all successors and the first endpoint.
Count the boundary before and after adding a vertex with the fewest neighbours among all
attachment points. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}
variable {D E F K U B : Finset V} {t : ℕ} {e : V}

end Wow190

/- Compare the two independent sets obtained by taking successors in the two orientations.
Their intersection contains an ordinary minimizer with a neighbour outside the attachment
set. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}
variable {D E F K U B : Finset V} {t : ℕ} {e : V}

end Wow190

/- The neighbours of v must occupy an initial segment of the odd positions. After an exchange
the same number of positions is forced, so the neighbourhood cannot acquire a new vertex. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}
variable {D E F K U B : Finset V} {t : ℕ} {e : V}

end Wow190

/- Exchange the common minimizer with v, preserving w. The two conclusions about the new
omitted vertex contradict each other. Orient the original path so that its first endpoint
differs from w. -/
namespace Wow190
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p q : ℕ → V} {w v u x y : V} {n m d i j k b : ℕ} {s : Finset V}

end Wow190


end

-- Source module Conjectures.WrittenOnTheWall.InducedTreeTraceability.Reduction
section
section
namespace Wow199

open Finset SimpleGraph
open WowRadius84

/- Attach an independent family whose vertices have unique neighbors in a tree. -/
theorem add_leaves {V : Type} [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
    (ht : WowRadius84.Sprout G T) (L : Finset V) (hd : Disjoint T L)
    (hi : ∀ z ∈ L, ∀ w ∈ L, ¬ G.Adj z w)
    (hu : ∀ z ∈ L, ∃! v, v ∈ T ∧ G.Adj z v) : WowRadius84.Sprout G (T ∪ L) := by
  induction L using Finset.induction_on with
  | empty => simpa using ht
  | @insert z L hz ih =>
    have hz' := mem_insert_self z L
    have sub : ∀ w ∈ L, w ∈ insert z L := fun _ h => mem_insert_of_mem h
    have hL := ih (hd.mono_right (subset_insert z L))
      (fun a ha b hb => hi a (sub a ha) b (sub b hb)) (fun a ha => hu a (sub a ha))
    obtain ⟨v, ⟨hv, e⟩, huniq⟩ := hu z hz'
    rw [union_insert]
    refine .grow hL z v ?_ (mem_union_left _ hv) e ?_
    · intro h
      exact (mem_union.mp h).elim (fun h' => disjoint_left.mp hd h' hz') hz
    · intro w hw ew
      rcases mem_union.mp hw with h | h
      · exact huniq w ⟨h, ew⟩
      · exact (hi z hz' w (sub w h) ew).elim

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/- A bridge between two anticomplete sets. Every vertex of either set has
at most one neighbor in the bridge, and both sets touch it. -/
theorem star_bridge {u w : V} (p : G.Walk u w) (U W : Finset V)
    (hu : u ∈ U) (hw : w ∈ W) (hd : Disjoint U W)
    (ha : ∀ a ∈ U, ∀ b ∈ W, ¬ G.Adj a b) :
    ∃ Z : Finset V, Sprout G Z ∧ Disjoint (U ∪ W) Z ∧
      (∀ a ∈ U ∪ W, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c) ∧
      (∃ a ∈ U, ∃ b ∈ Z, G.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ Z, G.Adj a b) := by
  induction p generalizing U with
  | nil => exact (disjoint_left.mp hd hu hw).elim
  | @cons u z w e p ih =>
    have hzw : z ∉ W := fun h => ha u hu z h e
    by_cases hz : ∃ a ∈ W, G.Adj z a
    · obtain ⟨a, hW, ez⟩ := hz
      refine ⟨{z}, .start _, ?_, ?_, ⟨u, hu, z, mem_singleton_self _, e⟩,
        ⟨a, hW, z, mem_singleton_self _, ez.symm⟩⟩
      · exact disjoint_singleton_right.mpr (fun h =>
          (mem_union.mp h).elim (fun h' => ha z h' a hW ez) hzw)
      · intro _ _ b hb c hc _ _
        exact (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm
    have hd' : Disjoint (insert z U) W := disjoint_insert_left.mpr ⟨hzw, hd⟩
    have ha' : ∀ a ∈ insert z U, ∀ b ∈ W, ¬ G.Adj a b := by
      intro a h b hb e'
      rcases mem_insert.mp h with rfl | h
      · exact hz ⟨b, hb, e'⟩
      · exact ha a h b hb e'
    obtain ⟨Z, hZ, hdis, huniq, ⟨a, haU, b, hbZ, eab⟩, hW⟩ :=
      ih (insert z U) (mem_insert_self _ _) hw hd' ha'
    have sub : U ∪ W ⊆ insert z U ∪ W := union_subset_union (subset_insert _ _) (Subset.refl _)
    by_cases hU : ∃ a ∈ U, ∃ b ∈ Z, G.Adj a b
    · exact ⟨Z, hZ, hdis.mono_left sub, fun a h => huniq a (sub h), hU, hW⟩
    have haz : a = z := (mem_insert.mp haU).resolve_right
      (fun h => hU ⟨a, h, b, hbZ, eab⟩)
    subst a
    have hzU : z ∉ U := fun h => hU ⟨z, h, b, hbZ, eab⟩
    have hz' : z ∈ insert z U ∪ W := mem_union_left _ (mem_insert_self _ _)
    have hZ' := Sprout.grow hZ z b (disjoint_left.mp hdis hz') hbZ eab
      (fun c hc ec => huniq z hz' c hc b hbZ ec eab)
    obtain ⟨v, hv, d, hdz, evd⟩ := hW
    refine ⟨insert z Z, hZ', disjoint_insert_right.mpr
      ⟨fun h => (mem_union.mp h).elim hzU hzw, hdis.mono_left sub⟩,
      ?_, ⟨u, hu, z, mem_insert_self _ _, e⟩, ⟨v, hv, d, mem_insert_of_mem hdz, evd⟩⟩
    intro t ht i hi j hj ei ej
    rcases mem_union.mp ht with htU | htW
    · have eq : ∀ q ∈ insert z Z, G.Adj t q → q = z :=
        fun q hq eqt => (mem_insert.mp hq).resolve_right (fun h => hU ⟨t, htU, q, h, eqt⟩)
      exact (eq i hi ei).trans (eq j hj ej).symm
    · have inn : ∀ q ∈ insert z Z, G.Adj t q → q ∈ Z := by
        intro q hq eqt
        rcases mem_insert.mp hq with rfl | h
        · exact (hz ⟨t, htW, eqt.symm⟩).elim
        · exact h
      exact huniq t (sub ht) i (inn i hi ei) j (inn j hj ej) ei ej

/- Join one center to a tree, using a single leaf as a connector if needed. -/
theorem star_attach {T A : Finset V} {x : V} (hT : Sprout G T)
    (hd : Disjoint (insert x A) T)
    (hn : ∀ a ∈ insert x A, ∀ b ∈ T, ∀ c ∈ T, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ insert x A, ∃ b ∈ T, G.Adj a b)
    (ha : ∀ a ∈ A, G.Adj x a) :
    ∃ T' : Finset V, Sprout G T' ∧ x ∈ T' ∧ T ⊆ T' ∧
      ∀ a ∈ T', a ∈ T ∨ a = x ∨ (a ∈ A ∧ ∃ b ∈ T, G.Adj a b) := by
  have hx := mem_insert_self x A
  have hxT : x ∉ T := disjoint_left.mp hd hx
  by_cases he : ∃ b ∈ T, G.Adj x b
  · obtain ⟨b, hb, eb⟩ := he
    have ht := Sprout.grow hT x b hxT hb eb (fun c hc ec => hn x hx c hc b hb ec eb)
    refine ⟨_, ht, mem_insert_self _ _, subset_insert _ _, ?_⟩
    intro a h
    exact (mem_insert.mp h).elim (fun h' => .inr (.inl h')) Or.inl
  obtain ⟨a, ha', b, hb, eb⟩ := hsee
  have hax : a ≠ x := fun h => he ⟨b, hb, h ▸ eb⟩
  have haA := (mem_insert.mp ha').resolve_left hax
  have ht := Sprout.grow hT a b (disjoint_left.mp hd ha') hb eb
    (fun c hc ec => hn a ha' c hc b hb ec eb)
  have hxa : x ∉ insert a T := fun h => (mem_insert.mp h).elim hax.symm hxT
  have ht' := Sprout.grow ht x a hxa (mem_insert_self _ _) (ha a haA)
    (fun c hc ec => (mem_insert.mp hc).resolve_right (fun h => he ⟨c, h, ec⟩))
  refine ⟨_, ht', mem_insert_self _ _, (subset_insert _ _).trans (subset_insert _ _), ?_⟩
  intro c hc
  rcases mem_insert.mp hc with h | h
  · exact .inr (.inl h)
  rcases mem_insert.mp h with rfl | h
  · exact .inr (.inr ⟨haA, b, hb, eb⟩)
  · exact .inl h

/- If the centers are already joined, all exclusive leaves which miss the
bridge can be attached to this tree. -/
private theorem star_pair_bound {A B Z C T : Finset V} {x y : V} {k : ℕ}
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxy : x ≠ y) (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ha : ∀ z ∈ A ∪ B, G.Adj x z ↔ z ∈ A)
    (hb : ∀ z ∈ A ∪ B, G.Adj y z ↔ z ∈ B)
    (hi : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj z w)
    (hd : Disjoint (insert x A ∪ insert y B) Z)
    (hc : A ∩ B ⊆ C) (hcs : C ⊆ A ∪ B) (hc' : ∀ z ∈ A ∪ B, ∀ w ∈ Z, G.Adj z w → z ∈ C)
    (hT : Sprout G T) (hxt : x ∈ T) (hyt : y ∈ T) (hzt : Z ⊆ T)
    (hsand : T ⊆ insert x (insert y (Z ∪ C))) :
    (A ∪ B).card + Z.card ≤ k + C.card := by
  let L := (A ∪ B) \ C
  have hsub : A ∪ B ⊆ insert x A ∪ insert y B :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  have hl : ∀ z ∈ L, z ∈ A ∪ B := fun _ h => (mem_sdiff.mp h).1
  have hdL : Disjoint T L := by
    apply Finset.disjoint_left.mpr
    intro a hat hal
    have hm := hl a hal
    rcases mem_insert.mp (hsand hat) with h | h
    · exact hx (h ▸ hm)
    rcases mem_insert.mp h with h | h
    · exact hy (h ▸ hm)
    exact (mem_union.mp h).elim (disjoint_left.mp hd (hsub hm)) (mem_sdiff.mp hal).2
  have hiL : ∀ z ∈ L, ∀ w ∈ L, ¬ G.Adj z w :=
    fun z hz w hw => hi z (hl z hz) w (hl w hw)
  have hu : ∀ z ∈ L, ∃! v, v ∈ T ∧ G.Adj z v := by
    intro z hz
    obtain ⟨hm, hnc⟩ := mem_sdiff.mp hz
    have only : ∀ w ∈ T, G.Adj z w → w = x ∨ w = y := by
      intro w hw e
      rcases mem_insert.mp (hsand hw) with h | h
      · exact .inl h
      rcases mem_insert.mp h with h | h
      · exact .inr h
      rcases mem_union.mp h with h | h
      · exact (hnc (hc' z hm w h e)).elim
      · exact (hi z hm w (hcs h) e).elim
    rcases mem_union.mp hm with h | h
    · refine ⟨x, ⟨hxt, ((ha z hm).mpr h).symm⟩, ?_⟩
      rintro w ⟨hw, ew⟩
      exact (only w hw ew).resolve_right (fun hwy =>
        hnc (hc (mem_inter.mpr ⟨h, (hb z hm).mp (hwy ▸ ew.symm)⟩)))
    · refine ⟨y, ⟨hyt, ((hb z hm).mpr h).symm⟩, ?_⟩
      rintro w ⟨hw, ew⟩
      exact (only w hw ew).resolve_left (fun hwx =>
        hnc (hc (mem_inter.mpr ⟨(ha z hm).mp (hwx ▸ ew.symm), h⟩)))
  have hsize := ht _ (add_leaves hT L hdL hiL hu).tree
  rw [card_union_of_disjoint hdL] at hsize
  have hyZ : y ∉ Z := disjoint_left.mp hd (mem_union_right _ (mem_insert_self _ _))
  have hxZ : x ∉ Z := disjoint_left.mp hd (mem_union_left _ (mem_insert_self _ _))
  have hbase : insert x (insert y Z) ⊆ T := insert_subset hxt (insert_subset hyt hzt)
  have hn := card_le_card hbase
  rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hxy hxZ),
    card_insert_of_notMem hyZ] at hn
  have hcount : (A ∪ B).card ≤ L.card + C.card := card_le_card_sdiff_add_card
  omega

/- Two disjoint anticomplete stars force one of two induced trees to
exceed the order bound, by counting the bridge in both trees. -/
private theorem star_disjoint {A B : Finset V} {x y : V} {k : ℕ} (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxy : x ≠ y) (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ha : ∀ z ∈ A ∪ B, G.Adj x z ↔ z ∈ A)
    (hb : ∀ z ∈ A ∪ B, G.Adj y z ↔ z ∈ B)
    (hi : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj z w)
    (hs : A.card = k + 1) (hk : k ≤ B.card) (hdAB : Disjoint A B)
    (hne : ¬ G.Adj x y) : False := by
  classical
  let U := insert x A
  let W := insert y B
  have hu : x ∈ U := mem_insert_self _ _
  have hw : y ∈ W := mem_insert_self _ _
  have hd : Disjoint U W := disjoint_insert_left.mpr
    ⟨fun h => (mem_insert.mp h).elim hxy (fun h' => hx (mem_union_right _ h')),
      disjoint_insert_right.mpr ⟨fun h => hy (mem_union_left _ h), hdAB⟩⟩
  have hanti : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w := by
    intro u hu' w hw' e
    rcases mem_insert.mp hu' with rfl | hU <;> rcases mem_insert.mp hw' with rfl | hW
    · exact hne e
    · exact disjoint_left.mp hdAB ((ha _ (mem_union_right _ hW)).mp e) hW
    · exact disjoint_left.mp hdAB hU ((hb _ (mem_union_left _ hU)).mp e.symm)
    · exact hi _ (mem_union_left _ hU) _ (mem_union_right _ hW) e
  obtain ⟨p⟩ := hc.preconnected x y
  obtain ⟨Z, hZ, hdZ, hnZ, hU, hW⟩ := star_bridge p U W hu hw hd hanti
  let C := (A ∪ B).filter (fun z => ∃ w ∈ Z, G.Adj z w)
  have hcs : C ⊆ A ∪ B := filter_subset _ _
  have hc' : ∀ z ∈ A ∪ B, ∀ w ∈ Z, G.Adj z w → z ∈ C :=
    fun z hz w hw' e => mem_filter.mpr ⟨hz, w, hw', e⟩
  have hsub : A ∪ B ⊆ U ∪ W :=
    union_subset_union (subset_insert _ _) (subset_insert _ _)
  have hdC : Disjoint Z C := (hdZ.mono_left (hcs.trans hsub)).symm
  have huC : ∀ z ∈ C, ∃! v, v ∈ Z ∧ G.Adj z v := by
    intro z hz
    obtain ⟨hm, v, hv, e⟩ := mem_filter.mp hz
    exact ⟨v, ⟨hv, e⟩, fun w h => hnZ z (hsub hm) w h.1 v hv h.2 e⟩
  have hsize := ht _ (add_leaves hZ C hdC
    (fun z hz w hw' => hi z (hcs hz) w (hcs hw')) huC).tree
  rw [card_union_of_disjoint hdC] at hsize
  obtain ⟨T₁, hT₁, hxt, hzt, h₁⟩ := star_attach (A := A) (x := x) hZ
    (hdZ.mono_left subset_union_left)
    (fun a h => hnZ a (mem_union_left _ h)) hU
    (fun a h => (ha _ (mem_union_left _ h)).mpr h)
  have h₁' : ∀ v ∈ T₁, v ∈ Z ∨ v ∈ U := by
    intro v hv
    rcases h₁ v hv with h | h | ⟨h, _⟩
    · exact .inl h
    · exact .inr (mem_insert.mpr (.inl h))
    · exact .inr (mem_insert_of_mem h)
  have hd₁ : Disjoint W T₁ := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (h₁' v hv').elim (disjoint_left.mp hdZ (mem_union_right _ hv))
      (fun h => disjoint_left.mp hd h hv)
  have he₁ : ∀ a ∈ W, ∀ v ∈ T₁, G.Adj a v → v ∈ Z :=
    fun a h v hv e => (h₁' v hv).resolve_right (fun h' => hanti _ h' _ h e.symm)
  obtain ⟨a, hw₁, b, hw₂, e⟩ := hW
  obtain ⟨T, hT, hyt, h₁t, h₂⟩ := star_attach (A := B) (x := y) hT₁ hd₁
    (fun w h i h' j h'' ei ej => hnZ w (mem_union_right _ h)
      i (he₁ w h i h' ei) j (he₁ w h j h'' ej) ei ej)
    ⟨a, hw₁, b, hzt hw₂, e⟩ (fun z h => (hb _ (mem_union_right _ h)).mpr h)
  have hsand : T ⊆ insert x (insert y (Z ∪ C)) := by
    intro v hv
    rcases h₂ v hv with h | h | ⟨h, w, hw', ew⟩
    · rcases h₁ v h with h | h | ⟨h, w, hw', ew⟩
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
          (hc' _ (mem_union_left _ h) _ hw' ew)))
    · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
        (hc' _ (mem_union_right _ h) _ (he₁ _ (mem_insert_of_mem h) _ hw' ew) ew)))
  have hcc : A ∩ B ⊆ C := by
    intro a h
    exact (disjoint_left.mp hdAB (mem_inter.mp h).1 (mem_inter.mp h).2).elim
  have hbound := star_pair_bound ht hxy hx hy ha hb hi hdZ hcc hcs hc'
    hT (h₁t hxt) hyt (hzt.trans h₁t) hsand
  rw [card_union_of_disjoint hdAB] at hbound
  have hp := Finset.card_pos.mpr hZ.inhabited
  omega

/- A saturated star overlaps every other large star on the same
independent leaf set in strictly more than half of its leaves. -/
theorem star_overlap {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (A B : Finset V) (x y : V) (hxy : x ≠ y) (hx : x ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ha : ∀ z ∈ A ∪ B, G.Adj x z ↔ z ∈ A)
    (hb : ∀ z ∈ A ∪ B, G.Adj y z ↔ z ∈ B)
    (hi : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj z w)
    (hs : A.card = k + 1) (hh : k ≤ B.card ∨ (A ∩ B).Nonempty) :
    B.card + 1 ≤ 2 * (A ∩ B).card := by
  have hlink : ∃ T : Finset V, Sprout G T ∧ x ∈ T ∧ y ∈ T ∧
      T ⊆ insert x (insert y (A ∩ B)) := by
    by_cases e : G.Adj x y
    · have hT := Sprout.grow (Sprout.start (G := G) y) x y
        (fun h => hxy (mem_singleton.mp h)) (mem_singleton_self _) e
        (fun _ h _ => mem_singleton.mp h)
      exact ⟨_, hT, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _),
        insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr
          (mem_insert_of_mem (mem_insert_self _ _)))⟩
    by_cases h : (A ∩ B).Nonempty
    · obtain ⟨z, hz⟩ := h
      obtain ⟨hzA, hzB⟩ := mem_inter.mp hz
      have hz' : z ∈ A ∪ B := mem_union_left _ hzA
      have hxz : x ≠ z := fun h => hx (h.symm ▸ hz')
      have hyz : y ≠ z := fun h => hy (h.symm ▸ hz')
      have h₁ := Sprout.grow (Sprout.start (G := G) z) y z
        (fun h => hyz (mem_singleton.mp h)) (mem_singleton_self _) ((hb z hz').mpr hzB)
        (fun _ h _ => mem_singleton.mp h)
      have h₂ := Sprout.grow h₁ x z
        (fun h => (mem_insert.mp h).elim hxy (fun h' => hxz (mem_singleton.mp h')))
        (mem_insert_of_mem (mem_singleton_self _)) ((ha z hz').mpr hzA)
        (fun w hw ew => mem_singleton.mp ((mem_insert.mp hw).resolve_left
          (fun h => e (h ▸ ew))))
      refine ⟨_, h₂, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
      exact insert_subset_insert x (insert_subset_insert y (singleton_subset_iff.mpr hz))
    have hdAB : Disjoint A B := Finset.disjoint_left.mpr
      (fun a hA hB => h ⟨a, mem_inter.mpr ⟨hA, hB⟩⟩)
    exact (star_disjoint hc ht hxy hx hy ha hb hi hs (hh.resolve_right h) hdAB e).elim
  obtain ⟨T, hT, hxt, hyt, hsand⟩ := hlink
  have hbound := star_pair_bound (Z := ∅) (C := A ∩ B) ht hxy hx hy ha hb hi
    (disjoint_empty_right _) (Subset.refl _)
    (fun _ h => mem_union_left _ (mem_inter.mp h).1)
    (fun _ _ _ h => (notMem_empty _ h).elim) hT hxt hyt (empty_subset T)
    (by simpa only [empty_union] using hsand)
  rw [card_empty] at hbound
  have heq := card_union_add_card_inter A B
  omega

end
end Wow199

end

/- Model -/
section
/- Path indices start at zero and stop at n.  A turn at i reverses
   the part strictly before i.  We allow reversal of the whole path. -/
open SimpleGraph Finset Wow190

namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n : ℕ}

inductive Reach (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : (ℕ → V) → Prop
  | base : Reach G p n p
  | flip {q : ℕ → V} (h : Reach G p n q) : Reach G p n (rev q n)
  | rotate {q : ℕ → V} (h : Reach G p n q) {i : ℕ}
      (hi : i ≤ n) (e : G.Adj (q 0) (q i)) : Reach G p n (turn q i)

/- The set of vertices that occur first in a reachable ordering. -/
noncomputable def ends [Fintype V] (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ q, Reach G p n q ∧ q 0 = v)

theorem mem_ends [Fintype V] {v : V} :
    v ∈ ends G p n ↔ ∃ q, Reach G p n q ∧ q 0 = v := by
  classical
  simp [ends]

theorem Reach.first [Fintype V] (h : Reach G p n q) : q 0 ∈ ends G p n :=
  mem_ends.mpr ⟨q, h, rfl⟩

theorem Reach.last [Fintype V] (h : Reach G p n q) : q n ∈ ends G p n := by
  simpa only [Wow190.rev, Nat.sub_zero] using h.flip.first

theorem Reach.long {w : V} (h : Reach G p n q) (hp : Long G w p n) : Long G w q n := by
  induction h with
  | base => exact hp
  | flip _ ih => exact ih.flip
  | rotate _ hi e ih => exact ih.rotate hi e

theorem Reach.same (h : Reach G p n q) {v : V} : On q n v ↔ On p n v := by
  induction h with
  | base => exact Iff.rfl
  | flip _ ih => exact rev_on.trans ih
  | rotate _ hi _ ih => exact (turn_on hi).trans ih

theorem Reach.prev_mem [Fintype V] (h : Reach G p n q) {i : ℕ} (hi : i ≤ n)
    (e : G.Adj (q 0) (q i)) : q (i - 1) ∈ ends G p n := by
  have hh : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact e.ne rfl)
  simpa [turn, hh] using (h.rotate hi e).first

theorem Reach.next_mem [Fintype V] (h : Reach G p n q) {i : ℕ} (hi : i ≤ n)
    (e : G.Adj (q n) (q i)) : q (i + 1) ∈ ends G p n := by
  have lt : i < n := lt_of_le_of_ne hi (fun eq => e.ne (congrArg q eq.symm))
  have e' : G.Adj (rev q n 0) (rev q n (n-i)) := by simpa [rev, Nat.sub_sub_self hi] using e
  have hh := h.flip.prev_mem (Nat.sub_le n i) e'
  simpa only [rev, show n-(n-i-1)=i+1 by omega] using hh

/- A gap is a maximal nonempty run of vertices outside X, with an X vertex on each side. -/
structure Gap (p : ℕ → V) (n : ℕ) (X : Finset V) (b : ℕ × ℕ) : Prop where
  pos : 0 < b.1
  ord : b.1 ≤ b.2
  lt : b.2 < n
  prev : p (b.1 - 1) ∈ X
  next : p (b.2 + 1) ∈ X
  off : ∀ i, b.1 ≤ i → i ≤ b.2 → p i ∉ X

noncomputable def gaps (p : ℕ → V) (n : ℕ) (X : Finset V) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (n+1)) ×ˢ (range (n+1))).filter (Gap p n X)

theorem mem_gaps {X : Finset V} {b : ℕ × ℕ} : b ∈ gaps p n X ↔ Gap p n X b := by
  classical
  unfold gaps
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (h.ord.trans h.lt.le)), mem_range.mpr (Nat.lt_succ_of_lt h.lt)⟩, h⟩⟩

def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ → V)
    (X : Finset V) (b : ℕ × ℕ) : Finset V :=
  X.filter (fun x => G.Adj x (p b.1) ∨ G.Adj x (p b.2))

theorem mem_contacts [DecidableRel G.Adj] {X : Finset V} {b : ℕ × ℕ} {x : V} :
    x ∈ contacts G p X b ↔ x ∈ X ∧ (G.Adj x (p b.1) ∨ G.Adj x (p b.2)) :=
  mem_filter

end Wow199

end

/- Bounds -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

def IsSeparator (G : SimpleGraph V) (C : Finset V) : Prop :=
  ¬ (G.induce ((C : Set V)ᶜ)).Connected ∨ C.card = Fintype.card V - 1

def TreeBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2

def CutBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : Finset V, IsSeparator G C → k ≤ C.card

def Stable (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y

def Trace (G : SimpleGraph V) : Prop :=
  ∃ u v : V, ∃ w : G.Walk u v, w.IsHamiltonian

omit [DecidableEq V] in
theorem closed_cut {S C : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∉ S)
    (ha' : a ∉ C) (hb' : b ∉ C)
    (hstep : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ C) : IsSeparator G C := by
  left
  intro hc
  let R := ((C : Set V)ᶜ)
  have hab := WowRadius84.spread hc (fun u : R => u.val ∈ S)
    (fun x y e hx => (hstep x.val hx y.val e).resolve_right y.property)
    ⟨a,ha'⟩ ha ⟨b,hb'⟩
  exact hb hab

omit [Fintype V] in
/- The two terminals of a connected finite set can be joined inside it
    by a tree obtained by successive pendant insertions. -/
theorem inside_sprout {S : Finset V} (hc : (G.induce (S : Set V)).Connected)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ T : Finset V, Sprout G T ∧ T ⊆ S ∧ x ∈ T ∧ y ∈ T := by
  let a : (S : Set V) := ⟨x,hx⟩
  let b : (S : Set V) := ⟨y,hy⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  obtain ⟨U,hU,ha,hb,_⟩ := WowRadius84.shortest hc p hp
  refine ⟨_, hU.lift, ?_, mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩
  intro z hz
  obtain ⟨u, _, rfl⟩ := mem_image.mp hz
  exact u.property

omit [Fintype V] in
theorem star_of_stable {S : Finset V} {a : V} (ha : a ∉ S)
    (hi : Stable G S) (h : ∀ v ∈ S, G.Adj v a) : Sprout G (insert a S) := by
  rw [← singleton_union]
  exact add_leaves (.start a) S (disjoint_singleton_left.mpr ha) hi
    (fun v hv => ⟨a, ⟨mem_singleton_self _, h v hv⟩, fun _ hm => mem_singleton.mp hm.1⟩)

omit [Fintype V] in
theorem saturated_neighbour {S : Finset V} {a y : V} (ht : TreeBound G k)
    (ha : a ∉ S) (hi : Stable G S) (h : ∀ v ∈ S, G.Adj v a)
    (hs : S.card = k+1) (e : G.Adj a y) (hy : y ∉ S) :
    ∃ v ∈ S, G.Adj v y := by
  by_contra! hmiss
  have hS := star_of_stable ha hi h
  have ho : y ∉ insert a S := fun h' => (mem_insert.mp h').elim e.ne.symm hy
  have hT := Sprout.grow hS y a ho (mem_insert_self _ _) e.symm
    (fun z hz ez => (mem_insert.mp hz).resolve_right (fun hz' => hmiss z hz' ez.symm))
  have hlt := ht _ hT.tree
  rw [card_insert_of_notMem ho, card_insert_of_notMem ha, hs] at hlt
  omega

end Wow199

end

/- Tight -/
section
open SimpleGraph Finset Wow190

namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n i j : ℕ} {w u v : V}

/- No ordering of the same vertices as a path can be extended at its start. -/
structure Sealed (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop extends Line G p n where
  head_on : ∀ {q : ℕ → V} {v : V}, Line G q n → (∀ y, On q n y ↔ On p n y) →
    G.Adj (q 0) v → On q n v

theorem Sealed.ofLong (hp : Long G w p n) : Sealed G p n :=
  ⟨hp.toLine, fun {_ _} hq h => (hp.again hq ((h w).mpr hp.root)).head_on⟩

theorem line_ne (hp : Line G p n) (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    p i ≠ p j := fun h => hne (hp.inj hi hj h)

/- Reversing the first j vertices covers both a turn and a full reversal.
    In the latter case there is no joining edge to check. -/
private theorem reverse_start (hp : Line G p n) (hj : j ≤ n + 1)
    (he : j ≤ n → G.Adj (p 0) (p j))
    (hq : ∀ i, i ≤ n → q i = turn p j i) : Line G q n := by
  constructor
  · intro a b ha hb h
    rw [hq a ha, hq b hb, turn, turn] at h
    split_ifs at h <;> have := hp.inj (by omega) (by omega) h <;> omega
  intro a ha
  rw [hq a ha.le, hq (a+1) ha, turn, turn]
  split_ifs
  · rw [show j-1-a = j-1-(a+1)+1 by omega]
    exact (hp.adj _ (by omega)).symm
  · rw [show j-1-a = 0 by omega, show a+1 = j by omega]
    exact he (by omega)
  · omega
  exact hp.adj a ha

theorem Reach.line (h : Reach G p n q) (hp : Line G p n) : Line G q n := by
  induction h with
  | base => exact hp
  | flip _ ih =>
    refine reverse_start ih le_rfl (fun h => (Nat.not_succ_le_self _ h).elim) ?_
    intro i hi
    simp [rev, turn, Nat.lt_succ_of_le hi]
  | rotate _ hi e ih =>
    exact reverse_start ih (Nat.le_succ_of_le hi) (fun _ => e) (fun _ _ => rfl)

theorem Reach.stays (h : Reach G p n q) (hp : Sealed G p n) (e : G.Adj (q 0) v) :
    On p n v := h.same.mp (hp.head_on (h.line hp.toLine) (fun _ => h.same) e)

theorem Sealed.pos (hp : Sealed G p n) (hc : G.Connected) (ho : ¬On p n u) :
    0 < n := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  apply ho
  refine WowRadius84.spread hc (On p 0) ?_ (p 0) ⟨0, le_rfl, rfl⟩ u
  rintro x y e ⟨i, hi, rfl⟩
  rw [Nat.eq_zero_of_le_zero hi] at e
  exact hp.head_on hp.toLine (fun _ => Iff.rfl) e

/- A closing edge permits a cyclic shift by one place at every step. -/
theorem Reach.cycle_start (h : Reach G p n q) (hp : Line G p n)
    (e : G.Adj (q 0) (q n)) (hi : i ≤ n) : ∃ r, Reach G p n r ∧ r 0 = q i := by
  induction i generalizing q with
  | zero => exact ⟨q, h, rfl⟩
  | succ i ih =>
    have hn : 0 < n := by omega
    have e' : G.Adj (rev q n 0) (rev q n n) := by simpa [rev] using e.symm
    have shift : ∀ a, a < n → turn (rev q n) n a = q (a+1) := by
      intro a ha
      rw [turn, if_pos ha, rev, show n-(n-1-a) = a+1 by omega]
    have edge : G.Adj (turn (rev q n) n 0) (turn (rev q n) n n) := by
      rw [shift 0 hn, turn, if_neg (lt_irrefl n), rev, Nat.sub_self]
      exact ((h.line hp).adj 0 hn).symm
    rw [← shift i hi]
    exact ih (h.flip.rotate le_rfl e') edge (by omega)

theorem Reach.separate (h : Reach G p n q) (hc : G.Connected)
    (hp : Sealed G p n) (ho : ¬On p n u) : ¬G.Adj (q 0) (q n) := by
  intro e
  apply ho
  refine WowRadius84.spread hc (On p n) ?_ (p 0) ⟨0, Nat.zero_le _, rfl⟩ u
  intro x y ex hx
  obtain ⟨i, hi, rfl⟩ := h.same.mpr hx
  obtain ⟨r, hr, he⟩ := h.cycle_start hp.toLine e hi
  exact hr.stays hp (he.symm ▸ ex)

end Wow199

end

/- Intervals -/
section
open Finset SimpleGraph Wow190

namespace Wow199

/- Two maximal runs outside the set are equal if they share an index. -/
theorem Gap.eq_of_meet {V : Type} {p : ℕ → V} {n i : ℕ} {X : Finset V}
    {b c : ℕ × ℕ} (hb : Gap p n X b) (hc : Gap p n X c)
    (h1 : b.1 ≤ i) (h2 : i ≤ b.2) (h3 : c.1 ≤ i) (h4 : i ≤ c.2) : b = c := by
  apply Prod.ext
  · apply le_antisymm
    · by_contra h
      exact hc.off (b.1 - 1) (by omega) (by omega) hb.prev
    · by_contra h
      exact hb.off (c.1 - 1) (by omega) (by omega) hc.prev
  · apply le_antisymm
    · by_contra h
      exact hb.off (c.2 + 1) (by omega) (by omega) hc.next
    · by_contra h
      exact hc.off (b.2 + 1) (by omega) (by omega) hb.next

/- An index outside the set lies between consecutive visits to the set. -/
theorem index_gap {V : Type} {p : ℕ → V} {n i : ℕ} {X : Finset V}
    (h0 : p 0 ∈ X) (hn : p n ∈ X) (hi : i ≤ n) (ho : p i ∉ X) :
    ∃ b ∈ gaps p n X, b.1 ≤ i ∧ i ≤ b.2 := by
  classical
  let L := (range (i + 1)).filter fun j => p j ∈ X
  let R := (Icc i n).filter fun j => p j ∈ X
  obtain ⟨a, ha, hmax⟩ := L.exists_max_image id
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ i), h0⟩⟩
  obtain ⟨b, hb, hmin⟩ := R.exists_min_image id
    ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, le_rfl⟩, hn⟩⟩
  obtain ⟨haL, haX⟩ := mem_filter.mp ha
  obtain ⟨hbR, hbX⟩ := mem_filter.mp hb
  have hai : a < i := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp haL))
    (by rintro rfl; exact ho haX)
  obtain ⟨hib, hbn⟩ := mem_Icc.mp hbR
  have hib' : i < b := lt_of_le_of_ne hib (by rintro rfl; exact ho hbX)
  refine ⟨(a + 1, b - 1), mem_gaps.mpr ?_, hai, Nat.le_sub_one_of_lt hib'⟩
  refine ⟨Nat.zero_lt_succ a, show a + 1 ≤ b - 1 by omega,
    show b - 1 < n by omega, ?_, ?_, ?_⟩
  · exact haX
  · change p (b - 1 + 1) ∈ X
    rwa [show b - 1 + 1 = b by omega]
  · intro j hj1 hj2 hjX
    change a + 1 ≤ j at hj1
    change j ≤ b - 1 at hj2
    rcases le_total j i with h | h
    · have : j ≤ a := hmax j (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h), hjX⟩)
      omega
    · have : b ≤ j := hmin j (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, by omega⟩, hjX⟩)
      omega

/- Under independence, each endpoint except the last precedes exactly one gap. -/
end Wow199

end

/- Port -/
section
open Finset SimpleGraph

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X U : Finset V} {k n : ℕ} {p : ℕ → V} {w : V}

/- Every neighbour of the last endpoint has a distinct successor on the path.
If the successors lie in X and avoid U, they contribute at least k vertices beyond U. -/
end Wow199

end

/- Orientation -/
section
open Finset SimpleGraph Wow190

namespace Wow199

section

variable {V : Type} {p q r : ℕ → V} {n i s t m : ℕ} {b : ℕ × ℕ} {X : Finset V}

/- The block p[b.1..b.2] occupies q[s..t] in its original or reversed order. -/
structure GapView (p q : ℕ → V) (n : ℕ) (X : Finset V) (b : ℕ × ℕ) (s t : ℕ) : Prop where
  ord : s ≤ t
  le : t ≤ n
  len : b.1 + t = b.2 + s
  off : ∀ i, s ≤ i → i ≤ t → q i ∉ X
  order : (∀ i, s ≤ i → i ≤ t → q i = p (b.1 + (i - s))) ∨
    (∀ i, s ≤ i → i ≤ t → q i = p (b.2 - (i - s)))

theorem GapView.endpoints (hv : GapView p q n X b s t) :
    (q s = p b.1 ∧ q t = p b.2) ∨ (q s = p b.2 ∧ q t = p b.1) := by
  have hs := hv.ord
  have hl := hv.len
  rcases hv.order with h | h
  · left
    exact ⟨by rw [h s le_rfl hs, Nat.sub_self, Nat.add_zero],
      by rw [h t hs le_rfl, show b.1 + (t - s) = b.2 by omega]⟩
  right
  exact ⟨by rw [h s le_rfl hs, Nat.sub_self, Nat.sub_zero],
    by rw [h t hs le_rfl, show b.2 - (t - s) = b.1 by omega]⟩

theorem GapView.covers (hv : GapView p q n X b s t) (hi : b.1 ≤ i) (hi' : i ≤ b.2) :
    ∃ j, s ≤ j ∧ j ≤ t ∧ q j = p i := by
  have hl := hv.len
  rcases hv.order with h | h
  · refine ⟨s + (i - b.1), by omega, by omega, ?_⟩
    rw [h _ (by omega) (by omega), show b.1 + (s + (i - b.1) - s) = i by omega]
  refine ⟨s + (b.2 - i), by omega, by omega, ?_⟩
  rw [h _ (by omega) (by omega), show b.2 - (s + (b.2 - i) - s) = i by omega]

private theorem GapView.mirror (hv : GapView p q n X b s t) (ht : t ≤ m) (hm : m ≤ n)
    (hr : ∀ j, j ≤ m → r j = q (m - j)) : GapView p r n X b (m - t) (m - s) := by
  have hs := hv.ord
  have hl := hv.len
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro i hi hi'
    rw [hr i (by omega)]
    exact hv.off _ (by omega) (by omega)
  rcases hv.order with h | h
  · right
    intro i hi hi'
    rw [hr i (by omega), h _ (by omega) (by omega)]
    congr 1
    omega
  left
  intro i hi hi'
  rw [hr i (by omega), h _ (by omega) (by omega)]
  congr 1
  omega

private theorem GapView.unchanged (hv : GapView p q n X b s t)
    (hr : ∀ j, s ≤ j → j ≤ t → r j = q j) : GapView p r n X b s t := by
  refine ⟨hv.ord, hv.le, hv.len, ?_, ?_⟩
  · intro i hi hi'
    rw [hr i hi hi']
    exact hv.off i hi hi'
  rcases hv.order with h | h
  · exact .inl fun i hi hi' => (hr i hi hi').trans (h i hi hi')
  · exact .inr fun i hi hi' => (hr i hi hi').trans (h i hi hi')

end

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {p q : ℕ → V}
  {n i j s t : ℕ} {b : ℕ × ℕ}

/- A rotation cannot cut inside a gap, since the new first vertex belongs to X. -/
theorem Gap.orientation (hg : Gap p n (ends G p n) b) (hq : Reach G p n q) :
    ∃ s t, GapView p q n (ends G p n) b s t := by
  induction hq with
  | base =>
    refine ⟨b.1, b.2, hg.ord, hg.lt.le, Nat.add_comm .., hg.off, .inl ?_⟩
    intro i hi _
    rw [Nat.add_sub_of_le hi]
  | flip _ ih =>
    obtain ⟨s, t, hv⟩ := ih
    exact ⟨_, _, hv.mirror hv.le le_rfl (fun _ _ => rfl)⟩
  | @rotate q h i hi e ih =>
    obtain ⟨s, t, hv⟩ := ih
    by_cases his : i ≤ s
    · refine ⟨s, t, hv.unchanged ?_⟩
      intro j hj _
      rw [turn, if_neg (by omega)]
    have ht : t < i - 1 := by
      by_contra! hle
      exact hv.off _ (by omega) hle (h.prev_mem hi e)
    refine ⟨_, _, hv.mirror ht.le (by omega) ?_⟩
    intro j hj
    rw [turn, if_pos (by omega)]

/- A neighbour of the first vertex inside a gap must be its first vertex in q. -/
theorem GapView.front (hv : GapView p q n (ends G p n) b s t) (hq : Reach G p n q)
    (hi : b.1 ≤ i) (hi' : i ≤ b.2) (e : G.Adj (q 0) (p i)) : q s = p i := by
  obtain ⟨j, hj, hj', eq⟩ := hv.covers hi hi'
  rw [← eq] at e
  have hjs : s = j := by
    by_contra hne
    exact hv.off (j - 1) (by omega) (by omega) (hq.prev_mem (hj'.trans hv.le) e)
  exact hjs.symm ▸ eq

theorem Gap.unique_contact (hg : Gap p n (ends G p n) b) (hp : Line G p n)
    (hx : x ∈ ends G p n) (hi : b.1 ≤ i) (hi' : i ≤ b.2) (hj : b.1 ≤ j) (hj' : j ≤ b.2)
    (ei : G.Adj x (p i)) (ej : G.Adj x (p j)) : i = j := by
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp hx
  obtain ⟨s, t, hv⟩ := hg.orientation hq
  exact hp.inj (hi'.trans hg.lt.le) (hj'.trans hg.lt.le)
    ((hv.front hq hi hi' ei).symm.trans (hv.front hq hj hj' ej))

theorem Gap.portal (hg : Gap p n (ends G p n) b) (hp : Line G p n)
    (hx : x ∈ ends G p n) (hi : b.1 ≤ i) (hi' : i ≤ b.2) (ei : G.Adj x (p i)) :
    i = b.1 ∨ i = b.2 := by
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp hx
  obtain ⟨s, t, hv⟩ := hg.orientation hq
  have h := (hv.front hq hi hi' ei).symm
  rcases hv.endpoints with hdir | hdir
  · exact .inl (hp.inj (hi'.trans hg.lt.le) (hg.ord.trans hg.lt.le) (h.trans hdir.1))
  exact .inr (hp.inj (hi'.trans hg.lt.le) hg.lt.le (h.trans hdir.1))

private theorem GapView.head_contact (hv : GapView p q n (ends G p n) b s t)
    (hq : Reach G p n q) (h : G.Adj (q 0) (p b.1) ∨ G.Adj (q 0) (p b.2)) :
    G.Adj (q 0) (q s) := by
  have hord : b.1 ≤ b.2 := by
    have := hv.ord
    have := hv.len
    omega
  rcases h with h | h
  · rwa [hv.front hq le_rfl hord h]
  rwa [hv.front hq hord le_rfl h]

/- A left rotation at a pivot beyond t would put q (t-1) immediately after
q t while keeping the last vertex fixed. The next right rotation would then
make q (t-1) an endpoint. -/
theorem Reach.pivot_le (hq : Reach G p n q) (ht : 0 < t) (et : G.Adj (q n) (q t))
    (hoff : q (t - 1) ∉ ends G p n) (hi : i ≤ n) (ei : G.Adj (q 0) (q i)) :
    i ≤ t := by
  by_contra! hti
  have e : G.Adj (turn q i n) (turn q i (i - 1 - t)) := by
    rw [turn, if_neg (by omega), turn, if_pos (by omega),
      show i - 1 - (i - 1 - t) = t by omega]
    exact et
  have h := (hq.rotate hi ei).next_mem (show i - 1 - t ≤ n by omega) e
  rw [turn, if_pos (by omega), show i - 1 - (i - 1 - t + 1) = t - 1 by omega] at h
  exact hoff h

end

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {w : V} {p q : ℕ → V} {n k : ℕ} {b : ℕ × ℕ}

/- Two opposite endpoints cannot both contact the same nonsingleton gap
when X has fewer than twice the minimum endpoint degree. -/
end Wow199

end

/- Geometry -/
section
/- The incidence sets record distinct neighbours of each endpoint.  Once
   every possible endpoint is included, an internal path edge joining two
   nonendpoints survives each turn, which forces unique contact. -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {a b : ℕ × ℕ} {x y w : V}

def portals (p : ℕ → V) (b : ℕ × ℕ) : Finset V := {p b.1, p b.2}

omit [Fintype V] [DecidableRel G.Adj] in
theorem mem_portals : y ∈ portals p b ↔ y = p b.1 ∨ y = p b.2 := by
  simp only [portals, mem_insert, mem_singleton]

omit [DecidableRel G.Adj] in
theorem Gap.port_info (h : Gap p n (ends G p n) b) (hy : y ∈ portals p b) :
    y ∉ ends G p n ∧ On p n y := by
  rcases mem_portals.mp hy with rfl | rfl
  · exact ⟨h.off _ le_rfl h.ord, _, h.ord.trans h.lt.le, rfl⟩
  · exact ⟨h.off _ h.ord le_rfl, _, h.lt.le, rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem end_on (hx : x ∈ ends G p n) : On p n x := by
  obtain ⟨q, h, rfl⟩ := mem_ends.mp hx
  exact h.same.mp ⟨0, Nat.zero_le _, rfl⟩

omit [DecidableRel G.Adj] in
theorem at_port (hp : Sealed G p n) (hx : x ∈ ends G p n)
    (e : G.Adj x y) (hy : y ∉ ends G p n) :
    ∃ b ∈ gaps p n (ends G p n), y ∈ portals p b := by
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  obtain ⟨i,hin,rfl⟩ := hq.stays hp e
  have hr : Reach G p n p := .base
  obtain ⟨b,hb,hi,hj⟩ := index_gap hr.first hr.last hin hy
  refine ⟨b,hb,mem_portals.mpr ?_⟩
  exact Or.imp (congrArg p) (congrArg p) ((mem_gaps.mp hb).portal hp.toLine hx hi hj e)

/- Each neighbour of an endpoint has a different gap, if endpoints are independent. -/
omit [DecidableEq V] [Fintype V] in
theorem contacts_sub {X : Finset V} : contacts G p X b ⊆ X :=
  fun _ hz => (mem_contacts.mp hz).1

omit [DecidableRel G.Adj] in
theorem Gap.spine (h : Gap p n (ends G p n) b) (hp : Line G p n) :
    ∃ Q : Finset V, Sprout G Q ∧ Q ⊆ block p b.1 b.2 ∧ p b.1 ∈ Q ∧ p b.2 ∈ Q := by
  refine inside_sprout ?_ (block_mem le_rfl h.ord) (block_mem h.ord le_rfl)
  suffices ∀ j, b.1 ≤ j → j ≤ n → (G.induce (block p b.1 j : Set V)).Connected from
    this _ h.ord h.lt.le
  intro j hj hjn
  induction j, hj using Nat.le_induction with
  | base =>
    rw [block, Finset.Icc_self, image_singleton]
    exact one_con G (p b.1)
  | succ i hi ih =>
    have iv : insert (i+1) (Icc b.1 i) = Icc b.1 (i+1) :=
      Finset.insert_Icc_right_eq_Icc_succ (a := b.1) (b := i) (Nat.le_succ_of_le hi)
    rw [block, ← iv, image_insert]
    exact Wow190.join (ih (Nat.le_of_succ_le hjn)) (block_mem hi le_rfl) (hp.adj i hjn).symm

omit [DecidableRel G.Adj] in
theorem Gap.outside_other (ha : Gap p n (ends G p n) a) (hb : Gap p n (ends G p n) b)
    (hp : Line G p n) (hne : a ≠ b) : p a.1 ∉ block p b.1 b.2 := by
  intro hm
  obtain ⟨i, hi, he⟩ := mem_image.mp hm
  obtain ⟨hl, hr⟩ := mem_Icc.mp hi
  have hi' := hp.inj (hr.trans hb.lt.le) (ha.ord.trans ha.lt.le) he
  subst i
  exact hne (ha.eq_of_meet hb le_rfl ha.ord hl hr)

omit [DecidableRel G.Adj] in
theorem Gap.off_block (h : Gap p n (ends G p n) b) :
    Disjoint (block p b.1 b.2) (ends G p n) := by
  apply Finset.disjoint_left.mpr
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact h.off j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2

omit [DecidableRel G.Adj] in
theorem Gap.contact_pair (h : Gap p n (ends G p n) b) (hp : Line G p n)
    (hne : b.1 ≠ b.2) (hx : x ∈ ends G p n) (hy : y ∈ block p b.1 b.2)
    (e : G.Adj x y) :
    (y = p b.1 ∧ ¬ G.Adj (p b.2) x) ∨ (y = p b.2 ∧ ¬ G.Adj (p b.1) x) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hil,hir⟩ := mem_Icc.mp hi
  rcases h.portal hp hx hil hir e with rfl | rfl
  · exact Or.inl ⟨rfl, fun e' => hne
      (h.unique_contact hp hx le_rfl h.ord h.ord le_rfl e e'.symm)⟩
  · exact Or.inr ⟨rfl, fun e' => hne
      (h.unique_contact hp hx le_rfl h.ord h.ord le_rfl e'.symm e)⟩

end Wow199

end

/- Boundary -/
section
/- A gap attaining the extra unit has only one vertex. That vertex and
   the endpoints are enclosed by the portals of the remaining gaps. -/
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {b : ℕ × ℕ} {x y w : V}

omit [Fintype V] [DecidableEq V] in
theorem mem_short {X : Finset V} (hb : b.1 = b.2) :
    x ∈ contacts G p X b ↔ x ∈ X ∧ G.Adj x (p b.1) := by
  rw [mem_contacts, hb, or_self]

omit [Fintype V] in
theorem mem_short_port (hb : b.1 = b.2) : x ∈ portals p b ↔ x = p b.1 := by
  rw [mem_portals, hb, or_self]

end Wow199

end

/- Incidence -/
section
namespace Wow199

open Finset

/- Give every row the same total weight. Taking the product of row sizes as
the common total keeps the calculation in the natural numbers. -/
private theorem gap_weighted_count {I : Type} [DecidableEq I]
    (H B : Finset I) (r : I → I → Prop) [∀ i j, Decidable (r i j)] (u : I → ℕ)
    (hrow : ∀ i ∈ H, 0 < (B.filter (r i)).card)
    (hbound : ∀ i ∈ H, ∀ j ∈ B, r i j →
      (H.filter fun a => r a j).card ≤ u j * (B.filter (r i)).card) :
    H.card ≤ ∑ j ∈ B, u j := by
  let M := fun i => B.filter (r i)
  let C := fun j => H.filter (fun i => r i j)
  let P := ∏ i ∈ H, (M i).card
  let w := fun i => ∏ a ∈ H.erase i, (M a).card
  have hP : 0 < P := prod_pos hrow
  have hweight (i : I) (hi : i ∈ H) : (M i).card * w i = P :=
    mul_prod_erase H (fun a => (M a).card) hi
  have hcolumn (j : I) (hj : j ∈ B) : (∑ i ∈ C j, w i) ≤ u j * P := by
    by_cases hC : (C j).Nonempty
    · apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hC)
      rw [mul_sum, ← Nat.nsmul_eq_mul (C j).card (u j * P), ← sum_const]
      apply sum_le_sum
      intro i hi
      obtain ⟨hiH, hij⟩ := mem_filter.mp hi
      calc
        (C j).card * w i ≤ u j * (M i).card * w i :=
          Nat.mul_le_mul_right _ (hbound i hiH j hj hij)
        _ = u j * P := by rw [Nat.mul_assoc, hweight i hiH]
    · rw [not_nonempty_iff_eq_empty.mp hC, sum_empty]
      exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ hP
  calc
    H.card * P = ∑ _i ∈ H, P := by rw [sum_const, Nat.nsmul_eq_mul]
    _ = ∑ i ∈ H, ∑ _j ∈ M i, w i := by
      apply sum_congr rfl
      intro i hi
      rw [sum_const, Nat.nsmul_eq_mul, hweight i hi]
    _ = ∑ j ∈ B, ∑ i ∈ C j, w i :=
      sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow r
        (s := H) (t := B) (fun i _j => w i)
    _ ≤ ∑ j ∈ B, u j * P := sum_le_sum hcolumn
    _ = (∑ j ∈ B, u j) * P := (sum_mul B u P).symm

private theorem gap_degree_count {V I : Type} [DecidableEq V]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (Y : Finset V) (hY : Y ⊆ X) :
    Y.card * k ≤ ∑ i ∈ B, (Y ∩ L i).card := by
  calc
    Y.card * k = ∑ _x ∈ Y, k := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ x ∈ Y, (B.filter fun i => x ∈ L i).card :=
      sum_le_sum fun x hx => hdeg x (hY hx)
    _ = ∑ i ∈ B, (Y.filter fun x => x ∈ L i).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => x ∈ L i)
        (s := Y) (t := B)
    _ = ∑ i ∈ B, (Y ∩ L i).card := by simp only [filter_mem_eq_inter]

private theorem gap_mark_sum {I : Type} [DecidableEq I] {S B : Finset I}
    (hs : S ⊆ B) (k : ℕ) :
    (∑ i ∈ B, if i ∈ S then k else 0) = S.card * k := by
  rw [← sum_filter, filter_mem_eq_of_subset hs, sum_const, Nat.nsmul_eq_mul]


private theorem gap_miss_small {V : Type} [DecidableEq V] (A T : Finset V) (k : ℕ)
    (hov : k ≤ T.card ∨ (A ∩ T).Nonempty → T.card + 1 ≤ 2 * (A ∩ T).card)
    (hmiss : A ∩ T = ∅) : T.card < k := by
  by_contra! h
  have hbad := hov (.inl h)
  rw [hmiss, card_empty] at hbad
  omega

/- Bound the contacts with an arbitrary subset of the complement of a saturated
row. Every saturated row in S contributes zero. Any ordinary row gives strictness. -/
private theorem gap_outside_count {V I : Type} [DecidableEq V] [DecidableEq I]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1)
    (hpos : ∃ i ∈ B, (L i).card ≤ k)
    (A : Finset V)
    (hov : ∀ j ∈ B, k ≤ (L j).card ∨ (A ∩ L j).Nonempty →
      (L j).card + 1 ≤ 2 * (A ∩ L j).card)
    (Y : Finset V) (hY : Y ⊆ X) (hdis : Disjoint A Y)
    (S : Finset I) (hS : S ⊆ B)
    (hsat : ∀ i ∈ S, (L i).card = k + 1)
    (hzero : ∀ i ∈ S, Disjoint (L i) Y) :
    2 * Y.card + S.card < B.card + (B.filter fun j => A ∩ L j = ∅).card := by
  let M := B.filter fun j => A ∩ L j = ∅
  let f := fun j => 2 * (Y ∩ L j).card + (if j ∈ S then k else 0)
  let g := fun j => k + (if j ∈ M then k else 0)
  have hpoint (j : I) (hj : j ∈ B) : f j + (if (L j).card ≤ k then 1 else 0) ≤ g j := by
    dsimp only [f, g]
    by_cases hs : j ∈ S
    · rw [if_pos hs, disjoint_iff_inter_eq_empty.mp (hzero j hs).symm, card_empty,
        hsat j hs]
      split <;> split <;> omega
    rw [if_neg hs]
    by_cases hm : j ∈ M
    · rw [if_pos hm]
      have hlt := gap_miss_small A (L j) k (hov j hj) (mem_filter.mp hm).2
      have hle : (Y ∩ L j).card ≤ (L j).card := card_le_card inter_subset_right
      split <;> omega
    rw [if_neg hm]
    have hne : (A ∩ L j).Nonempty := by
      by_contra hn
      exact hm (mem_filter.mpr ⟨hj, not_nonempty_iff_eq_empty.mp hn⟩)
    have hyj : Y ∩ L j ⊆ L j \ A := by
      intro x hx
      obtain ⟨hxy, hxj⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxj, disjoint_left.mp hdis.symm hxy⟩
    have hle := card_le_card hyj
    rw [card_sdiff] at hle
    have hover := hov j hj (.inr hne)
    have hhi := hcap j hj
    have hsub : (A ∩ L j).card ≤ (L j).card := card_le_card inter_subset_right
    split <;> omega
  have hsum : ∑ j ∈ B, f j < ∑ j ∈ B, g j := by
    apply sum_lt_sum
    · intro j hj
      exact le_trans (Nat.le_add_right _ _) (hpoint j hj)
    · obtain ⟨j, hj, hsmall⟩ := hpos
      refine ⟨j, hj, ?_⟩
      have hp := hpoint j hj
      rw [if_pos hsmall] at hp
      exact hp
  have hmB : M ⊆ B := filter_subset _ _
  dsimp only [f, g] at hsum
  rw [sum_add_distrib, ← mul_sum, gap_mark_sum hS, sum_add_distrib, sum_const,
    Nat.nsmul_eq_mul, gap_mark_sum hmB] at hsum
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  exact lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (gap_degree_count X B L k hdeg Y hY)) _)
    hsum


theorem gap_deficit_count {V I : Type} [DecidableEq V] [DecidableEq I]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ)
    (hsize : X.card = B.card + 1)
    (hsub : ∀ i ∈ B, L i ⊆ X)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1) :
    k + (∑ i ∈ B, (k - (L i).card)) ≤ (B.filter fun i => (L i).card = k + 1).card := by
  let H := B.filter fun i => (L i).card = k + 1
  have hH : H ⊆ B := filter_subset _ _
  have hrow (i : I) (hi : i ∈ B) :
      (X ∩ L i).card + (k - (L i).card) = k + (if i ∈ H then 1 else 0) := by
    rw [inter_eq_right.mpr (hsub i hi)]
    by_cases hs : i ∈ H
    · rw [if_pos hs, (mem_filter.mp hs).2]
      omega
    · rw [if_neg hs]
      have hne : (L i).card ≠ k + 1 := fun heq => hs (mem_filter.mpr ⟨hi, heq⟩)
      have hhi := hcap i hi
      omega
  have hsum := sum_congr (s₁ := B) (s₂ := B) rfl hrow
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.nsmul_eq_mul,
    gap_mark_sum hH, Nat.mul_one] at hsum
  have h := gap_degree_count X B L k hdeg X (fun _x hx => hx)
  rw [hsize, Nat.add_mul, Nat.one_mul] at h
  change k + _ ≤ H.card
  omega


private theorem gap_pair_arithmetic {k q m a c t : ℕ}
    (hsize : q = m + 1) (hcompl : q < 2 * k + a) (hwide : 2 * k ≤ q)
    (hlocal : 2 * t + c < m + a) (hsmall : t < k) :
    c ≤ 2 * (k - t) * a := by
  have hmul := Nat.mul_le_mul_right (a - 1) (show 1 ≤ k - t by omega)
  rw [Nat.one_mul, Nat.mul_sub, Nat.mul_one] at hmul
  have hma := Nat.mul_le_mul_left (k - t) (show 1 ≤ a by omega)
  rw [Nat.mul_one] at hma
  rw [Nat.mul_assoc]
  omega


/- Incidence bound for gaps between independent rotation endpoints. -/
theorem gap_count {V I : Type} [DecidableEq V] [DecidableEq I]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (k : ℕ) (hk : 0 < k)
    (hsize : X.card = B.card + 1)
    (hsub : ∀ i ∈ B, L i ⊆ X)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1)
    (hov : ∀ i ∈ B, (L i).card = k + 1 → ∀ j ∈ B,
      k ≤ (L j).card ∨ (L i ∩ L j).Nonempty → (L j).card + 1 ≤ 2 * (L i ∩ L j).card)
    (hpos : ∃ i ∈ B, (L i).card ≤ k) : X.card < 2 * k := by
  let H := B.filter fun i => (L i).card = k + 1
  let r := fun i j => L i ∩ L j = ∅
  let M := fun i => B.filter (r i)
  let C := fun j => H.filter (fun i => r i j)
  have hH : H ⊆ B := filter_subset _ _
  have hsat (i : I) (hi : i ∈ H) : (L i).card = k + 1 := (mem_filter.mp hi).2
  have hdef : k + (∑ i ∈ B, (k - (L i).card)) ≤ H.card :=
    gap_deficit_count X B L k hsize hsub hdeg hcap
  have hsmall (i : I) (hi : i ∈ H) (j : I) (hj : j ∈ B) (hr : r i j) :
      (L j).card < k :=
    gap_miss_small _ _ _ (hov i (hH hi) (hsat i hi) j hj) hr
  -- Count all contacts outside the row i, exempting i itself.
  have hcompl (i : I) (hi : i ∈ H) : X.card < 2 * k + (M i).card := by
    have hinc : {i} ⊆ H := singleton_subset_iff.mpr hi
    have hdis : Disjoint (L i) (X \ L i) :=
      disjoint_left.mpr fun _x hx hy => (mem_sdiff.mp hy).2 hx
    have hzero : ∀ j ∈ ({i} : Finset I), Disjoint (L j) (X \ L i) := by
      intro j hj
      rw [mem_singleton.mp hj]
      exact hdis
    have hcount : 2 * (X \ L i).card + ({i} : Finset I).card < B.card + (M i).card :=
      gap_outside_count X B L k hdeg hcap hpos (L i)
        (hov i (hH hi) (hsat i hi)) (X \ L i) sdiff_subset hdis {i}
        (Subset.trans hinc hH) (fun j hj => hsat j (hinc hj)) hzero
    rw [card_singleton] at hcount
    have hs := card_sdiff_add_card_eq_card (hsub i (hH hi))
    rw [hsat i hi] at hs
    omega
  have hh : H.card < 2 * k := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < H.card by omega)
    have hmi : M i ⊆ B \ H := by
      intro j hj
      obtain ⟨hjB, hr⟩ := mem_filter.mp hj
      refine mem_sdiff.mpr ⟨hjB, fun hjH => ?_⟩
      have ht := hsmall i hi j hjB hr
      rw [hsat j hjH] at ht
      omega
    have hm := card_le_card hmi
    have hs := card_sdiff_add_card_eq_card hH
    have hc := hcompl i hi
    omega
  by_contra! hwide
  have hrow (i : I) (hi : i ∈ H) : 0 < (M i).card := by
    have hc := hcompl i hi
    omega
  -- Restrict to the missed row j and exempt every saturated row missing j.
  have hpair (i : I) (hi : i ∈ H) (j : I) (hj : j ∈ B) (hr : r i j) :
      (C j).card ≤ 2 * (k - (L j).card) * (M i).card := by
    have hcH : C j ⊆ H := filter_subset _ _
    have hzero (a : I) (ha : a ∈ C j) : Disjoint (L a) (L j) :=
      disjoint_iff_inter_eq_empty.mpr (mem_filter.mp ha).2
    have hlocal : 2 * (L j).card + (C j).card < B.card + (M i).card :=
      gap_outside_count X B L k hdeg hcap hpos (L i)
        (hov i (hH hi) (hsat i hi)) (L j) (hsub j hj)
        (disjoint_iff_inter_eq_empty.mpr hr) (C j)
        (Subset.trans hcH hH) (fun a ha => hsat a (hcH ha)) hzero
    exact gap_pair_arithmetic hsize (hcompl i hi) hwide hlocal (hsmall i hi j hj hr)
  have hw := gap_weighted_count H B r (fun j => 2 * (k - (L j).card)) hrow hpair
  rw [← mul_sum] at hw
  omega

end Wow199

end

/- EndCount -/
section
namespace Wow199

open Finset

/- The ordinary gaps must have enough ends to separate the endpoints from
the exterior, but a second end always costs at least one incidence. -/
theorem portal_count {V I W : Type} [DecidableEq V] [DecidableEq I] [DecidableEq W]
    (X : Finset V) (B : Finset I) (L : I → Finset V) (P : I → Finset W) (k : ℕ)
    (hk : 0 < k) (hsize : X.card = B.card + 1)
    (hsub : ∀ i ∈ B, L i ⊆ X)
    (hdeg : ∀ x ∈ X, k ≤ (B.filter fun i => x ∈ L i).card)
    (hcap : ∀ i ∈ B, (L i).card ≤ k + 1)
    (hov : ∀ i ∈ B, (L i).card = k + 1 → ∀ j ∈ B,
      k ≤ (L j).card ∨ (L i ∩ L j).Nonempty → (L j).card + 1 ≤ 2 * (L i ∩ L j).card)
    (hcut : k ≤ ((B.filter fun i => (L i).card ≤ k).biUnion P).card)
    (hports : ∀ i ∈ B, (P i).card ≤ 2)
    (hlong : X.card < 2 * k → ∀ i ∈ B, 2 ≤ (P i).card → (L i).card < k) : False := by
  let Q := B.filter fun i => (L i).card ≤ k
  have hpos : ∃ i ∈ B, (L i).card ≤ k := by
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le hk hcut)
    obtain ⟨i, hi, _⟩ := mem_biUnion.mp hx
    exact ⟨i, mem_filter.mp hi⟩
  have hshort := gap_count X B L k hk hsize hsub hdeg hcap hov hpos
  have hdef := gap_deficit_count X B L k hsize hsub hdeg hcap
  -- Charge one unit for a saturated gap and its number of ends for an ordinary gap.
  -- Each gap pays at most one plus its deficit.
  have htotal : k + (B.filter fun i => (L i).card = k + 1).card ≤
      B.card + ∑ i ∈ B, (k - (L i).card) := by
    have hportsum : k ≤ ∑ i ∈ Q, (P i).card := le_trans hcut card_biUnion_le
    apply le_trans (Nat.add_le_add_right hportsum _)
    unfold Q
    rw [sum_filter, card_eq_sum_ones (B.filter _), sum_filter, ← sum_add_distrib,
      card_eq_sum_ones B, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hp := hports i hi
    have hc := hcap i hi
    have hl := hlong hshort i hi
    split <;> split <;> omega
  omega

end Wow199

end

/- LongOverlap -/
section
namespace Wow199

open SimpleGraph Finset WowRadius84

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/- Two induced trees joined by a single edge again form an induced tree.
Induction on the last insertion allows either endpoint to be the root. -/
theorem join_sprouts {T Z : Finset V} (hT : Sprout G T) (hZ : Sprout G Z)
    (hd : Disjoint T Z) {a b : V} (ha : a ∈ T) (hb : b ∈ Z) (e : G.Adj a b)
    (hu : ∀ v ∈ T, ∀ w ∈ Z, G.Adj v w → v = a ∧ w = b) : Sprout G (Z ∪ T) := by
  induction hT generalizing a b Z with
  | start x =>
    obtain rfl := mem_singleton.mp ha
    rw [union_singleton]
    exact .grow hZ _ b (disjoint_left.mp hd (mem_singleton_self _)) hb e
      (fun c hc ec => (hu _ (mem_singleton_self _) c hc ec).2)
  | @grow T _ x y hx hy ex only ih =>
    have ht : Disjoint T Z := hd.mono_left (subset_insert x T)
    have hxZ := disjoint_left.mp hd (mem_insert_self _ _)
    rcases mem_insert.mp ha with rfl | ha'
    · have hZ' := Sprout.grow hZ a b hxZ hb e
        (fun c hc ec => (hu _ (mem_insert_self _ _) c hc ec).2)
      rw [union_insert, ← insert_union]
      refine ih hZ' (disjoint_insert_right.mpr ⟨hx, ht⟩) hy (mem_insert_self _ _) ex.symm ?_
      intro v hv w hw ew
      rcases mem_insert.mp hw with rfl | h
      · exact ⟨only v hv ew.symm, rfl⟩
      · exact (hx ((hu v (mem_insert_of_mem hv) w h ew).1 ▸ hv)).elim
    · have hT' := ih hZ ht ha' hb e (fun v hv => hu v (mem_insert_of_mem hv))
      rw [union_insert]
      refine .grow hT' x y (fun h => (mem_union.mp h).elim hxZ hx) (mem_union_right _ hy) ex ?_
      intro v hv ev
      rcases mem_union.mp hv with h | h
      · exact (hx ((hu x (mem_insert_self _ _) v h ev).1.symm ▸ ha')).elim
      · exact only v h ev

/- Split a tree into two classes, each of which can be attached to Z.
An inserted vertex which touches Z takes the opposite class of its parent.
Other inserted vertices take the same class. -/
theorem split_sprout {T Z : Finset V} (hT : Sprout G T) (hZ : Sprout G Z)
    (hd : Disjoint T Z)
    (hu : ∀ a ∈ T, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ T, ∃ b ∈ Z, G.Adj a b) :
    ∃ R S : Finset V, R ∪ S = T ∧ Disjoint R S ∧ Sprout G (Z ∪ R) ∧ Sprout G (Z ∪ S) := by
  induction hT with
  | start x =>
    obtain ⟨a, ha, b, hb, e⟩ := hsee
    have hT := join_sprouts (Sprout.start x) hZ hd ha hb e (by
      intro v hv w hw ew
      obtain rfl := (mem_singleton.mp hv).trans (mem_singleton.mp ha).symm
      exact ⟨rfl, hu _ ha w hw b hb ew e⟩)
    exact ⟨{x}, ∅, union_empty _, disjoint_empty_right _, hT, by rwa [union_empty]⟩
  | @grow T hT x y hx hy ex only ih =>
    have ht : Disjoint T Z := hd.mono_left (subset_insert x T)
    have hxZ := disjoint_left.mp hd (mem_insert_self _ _)
    by_cases h : ∃ a ∈ T, ∃ b ∈ Z, G.Adj a b
    · obtain ⟨R, S, heq, hdis, hR, hS⟩ := ih ht (fun a h => hu a (mem_insert_of_mem h)) h
      have extend : ∀ L ⊆ T, Sprout G (Z ∪ L) →
          ((∃ w ∈ Z, G.Adj x w) ↔ y ∉ L) → Sprout G (Z ∪ insert x L) := by
        intro L hL hspr hiff
        rw [union_insert]
        have hx' : x ∉ Z ∪ L := fun h' => (mem_union.mp h').elim hxZ (fun h'' => hx (hL h''))
        by_cases hyL : y ∈ L
        · refine .grow hspr x y hx' (mem_union_right _ hyL) ex ?_
          intro v hv ev
          rcases mem_union.mp hv with h | h
          · exact (hiff.mp ⟨v, h, ev⟩ hyL).elim
          · exact only v (hL h) ev
        · obtain ⟨w, hw, ew⟩ := hiff.mpr hyL
          refine .grow hspr x w hx' (mem_union_left _ hw) ew ?_
          intro v hv ev
          rcases mem_union.mp hv with h | h
          · exact hu x (mem_insert_self _ _) v h w hw ev ew
          · exact (hyL (only v (hL h) ev ▸ h)).elim
      have hr : R ⊆ T := heq ▸ (show R ⊆ R ∪ S from subset_union_left)
      have hs : S ⊆ T := heq ▸ (show S ⊆ R ∪ S from subset_union_right)
      have hiff : ((∃ w ∈ Z, G.Adj x w) ↔ y ∉ R) ∨ ((∃ w ∈ Z, G.Adj x w) ↔ y ∉ S) := by
        have hy' : y ∈ R ∪ S := heq.symm ▸ hy
        rcases mem_union.mp hy' with hyr | hys
        · have hys := disjoint_left.mp hdis hyr
          by_cases e : ∃ w ∈ Z, G.Adj x w
          · exact .inr (iff_of_true e hys)
          · exact .inl (iff_of_false e (not_not.mpr hyr))
        · have hyr := disjoint_right.mp hdis hys
          by_cases e : ∃ w ∈ Z, G.Adj x w
          · exact .inl (iff_of_true e hyr)
          · exact .inr (iff_of_false e (not_not.mpr hys))
      rcases hiff with h | h
      · exact ⟨insert x R, S, by rw [insert_union, heq],
          disjoint_insert_left.mpr ⟨fun h' => hx (hs h'), hdis⟩, extend R hr hR h, hS⟩
      · exact ⟨R, insert x S, by rw [union_insert, heq],
          disjoint_insert_right.mpr ⟨fun h' => hx (hr h'), hdis⟩, hR, extend S hs hS h⟩
    · obtain ⟨a, ha, b, hb, e⟩ := hsee
      have hax : a = x := (mem_insert.mp ha).resolve_right (fun h' => h ⟨a, h', b, hb, e⟩)
      subst a
      have ht' := join_sprouts (Sprout.grow hT x y hx hy ex only) hZ hd ha hb e (by
        intro v hv w hw ew
        have hvx : v = x := (mem_insert.mp hv).resolve_right (fun h' => h ⟨v, h', w, hw, ew⟩)
        subst v
        exact ⟨rfl, hu x ha w hw b hb ew e⟩)
      exact ⟨_, ∅, union_empty _, disjoint_empty_right _, ht', by rwa [union_empty]⟩

theorem keep_half {T Z : Finset V} (hT : Sprout G T) (hZ : Sprout G Z)
    (hd : Disjoint T Z)
    (hu : ∀ a ∈ T, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ T, ∃ b ∈ Z, G.Adj a b) :
    ∃ R ⊆ T, T.card ≤ 2 * R.card ∧ Sprout G (Z ∪ R) := by
  obtain ⟨R, S, heq, hdis, hR, hS⟩ := split_sprout hT hZ hd hu hsee
  subst T
  rw [card_union_of_disjoint hdis]
  by_cases h : R.card ≤ S.card
  · exact ⟨S, subset_union_right, by omega, hS⟩
  · exact ⟨R, subset_union_left, by omega, hR⟩

/- The orders of disjoint anticomplete induced trees have sum at most
twice the induced tree bound minus two. -/
theorem separated_sprouts_bound {k : ℕ} (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    {U W : Finset V} (hU : Sprout G U) (hW : Sprout G W) (hd : Disjoint U W)
    (hanti : ∀ a ∈ U, ∀ b ∈ W, ¬ G.Adj a b) :
    U.card + W.card ≤ 2 * k + 2 := by
  obtain ⟨u, hu⟩ := hU.inhabited
  obtain ⟨w, hw⟩ := hW.inhabited
  obtain ⟨p⟩ := hc.preconnected u w
  obtain ⟨Z, hZ, hdZ, hnZ, hvU, hvW⟩ := star_bridge p U W hu hw hd hanti
  have hUZ : Disjoint U Z := hdZ.mono_left subset_union_left
  have hWZ : Disjoint W Z := hdZ.mono_left subset_union_right
  obtain ⟨R, hr, hR, htR⟩ := keep_half hU hZ hUZ (fun a h => hnZ a (mem_union_left _ h)) hvU
  have hWR : Disjoint W (Z ∪ R) := disjoint_union_right.mpr ⟨hWZ, hd.symm.mono_right hr⟩
  have hz : ∀ a ∈ W, ∀ b ∈ Z ∪ R, G.Adj a b → b ∈ Z :=
    fun a ha b hb e => (mem_union.mp hb).resolve_right (fun h => hanti b (hr h) a ha e.symm)
  obtain ⟨a, ha, b, hb, e⟩ := hvW
  obtain ⟨S, hs, hS, htS⟩ := keep_half hW htR hWR
    (fun v hv i hi j hj ei ej => hnZ v (mem_union_right _ hv)
      i (hz v hv i hi ei) j (hz v hv j hj ej) ei ej)
    ⟨a, ha, b, mem_union_left _ hb, e⟩
  have hsize := ht _ htS.tree
  rw [card_union_of_disjoint (hWR.symm.mono_right hs),
    card_union_of_disjoint (hUZ.symm.mono_right hr)] at hsize
  have hp := card_pos.mpr hZ.inhabited
  omega

/- A contact with Q suffices to reach any chosen port through some
subset of Q, even if the center has several neighbors there. -/
private theorem port_piece {Q : Finset V} {x y : V} (hQ : Sprout G Q)
    (hx : x ∉ Q) (hy : y ∈ Q) (hcontact : ∃ v ∈ Q, G.Adj x v) :
    ∃ R ⊆ Q, y ∈ R ∧ Sprout G (insert x R) := by
  obtain ⟨v, hv, e⟩ := hcontact
  let U := insert x Q
  have hcon : (G.induce (U : Set V)).Connected := by
    have hpair := (Sprout.start (G := G) x).connected
    have hc := connected_induce_union hpair.preconnected hQ.connected.preconnected
      (show x ∈ (({x} : Finset V) : Set V) from mem_singleton_self _)
      (show v ∈ (Q : Set V) from hv) e
    rw [← Finset.coe_union, singleton_union] at hc
    exact hc
  let a : (U : Set V) := ⟨x, mem_insert_self _ _⟩
  let b : (U : Set V) := ⟨y, mem_insert_of_mem hy⟩
  obtain ⟨p, hp⟩ := hcon.exists_walk_length_eq_dist a b
  obtain ⟨T, hT, ha, hb, _, _⟩ := WowRadius84.shortest hcon p hp
  let S := T.image Subtype.val
  have hxS : x ∈ S := mem_image_of_mem _ ha
  have hyS : y ∈ S := mem_image_of_mem _ hb
  refine ⟨S.erase x, ?_, mem_erase.mpr ⟨fun h => hx (h ▸ hy), hyS⟩, ?_⟩
  · intro z hz
    obtain ⟨hne, h⟩ := mem_erase.mp hz
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact (mem_insert.mp w.property).resolve_left hne
  · rw [insert_erase hxS]
    exact hT.lift

/- The center and a piece of the gap are joined, possibly by a common
leaf. Attach all leaves belonging to just one of the two sides. -/
private theorem piece_bound {A B Q T : Finset V} {x : V} {k : ℕ}
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxQ : x ∉ Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (∃ v ∈ Q, G.Adj w v) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ u ∈ Q, ∀ v ∈ Q, G.Adj w u → G.Adj w v → u = v)
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w) (hs : A.card = k + 1)
    (hT : Sprout G T) (hxt : x ∈ T) (hqt : Q ⊆ T)
    (hsub : T ⊆ insert x (Q ∪ (A ∩ B))) :
    B.card + Q.card ≤ 2 * (A ∩ B).card := by
  let L := (A ∪ B) \ (A ∩ B)
  have hl : L ⊆ A ∪ B := sdiff_subset
  have hdis : Disjoint T L := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    rcases mem_insert.mp (hsub hw) with h | h
    · exact hx (h ▸ hl hw')
    · exact (mem_union.mp h).elim (fun h' => disjoint_left.mp hd h' (hl hw'))
        (mem_sdiff.mp hw').2
  have huL : ∀ w ∈ L, ∃! v, v ∈ T ∧ G.Adj w v := by
    intro w hw
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hw
    have only : ∀ v ∈ T, G.Adj w v → v = x ∨ v ∈ Q := by
      intro v hv e
      rcases mem_insert.mp (hsub hv) with h | h
      · exact .inl h
      exact .inr ((mem_union.mp h).resolve_right
        (fun h' => hi _ hm _ (mem_union_left _ (mem_inter.mp h').1) e))
    rcases mem_union.mp hm with h | h
    · refine ⟨x, ⟨hxt, ((ha w hm).mpr h).symm⟩, ?_⟩
      rintro v ⟨hv, e⟩
      exact (only v hv e).resolve_right (fun h' => hn
        (mem_inter.mpr ⟨h, (hb w hm).mp ⟨v, h', e⟩⟩))
    · obtain ⟨u, hu', eu⟩ := (hb w hm).mpr h
      refine ⟨u, ⟨hqt hu', eu⟩, ?_⟩
      rintro v ⟨hv, e⟩
      have hv' := (only v hv e).resolve_left
        (fun he => hn (mem_inter.mpr ⟨(ha w hm).mp (he ▸ e.symm), h⟩))
      exact hu w hm v hv' u hu' e eu
  have hsize := ht _ (add_leaves hT L hdis (fun v hv w hw => hi v (hl hv) w (hl hw)) huL).tree
  rw [card_union_of_disjoint hdis] at hsize
  have htn := card_le_card (insert_subset hxt hqt)
  rw [card_insert_of_notMem hxQ] at htn
  have hdiff : (A ∪ B).card ≤ L.card + (A ∩ B).card := card_le_card_sdiff_add_card
  have heq := card_union_add_card_inter A B
  omega

/- Without direct contact, use a common leaf as the bridge. If even that
is impossible, the two complete trees violate the separation bound. -/
private theorem missed_piece {A B Q : Finset V} {x : V} {k : ℕ} (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (hxQ : x ∉ Q) (hQ : Sprout G Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (∃ v ∈ Q, G.Adj w v) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ u ∈ Q, ∀ v ∈ Q, G.Adj w u → G.Adj w v → u = v)
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w) (hs : A.card = k + 1)
    (hh : k ≤ B.card ∨ (A ∩ B).Nonempty)
    (hmiss : ¬ ∃ v ∈ Q, G.Adj x v) :
    B.card + Q.card ≤ 2 * (A ∩ B).card := by
  by_cases h : (A ∩ B).Nonempty
  · obtain ⟨w, hw⟩ := h
    obtain ⟨hwA, hwB⟩ := mem_inter.mp hw
    have hm : w ∈ A ∪ B := mem_union_left _ hwA
    obtain ⟨v, hv, e⟩ := (hb w hm).mpr hwB
    have h₁ := Sprout.grow hQ w v (disjoint_right.mp hd hm) hv e
      (fun u h e' => hu w hm u h v hv e' e)
    have h₂ := Sprout.grow h₁ x w
      (fun h => (mem_insert.mp h).elim (fun h' => hx (h'.symm ▸ hm)) hxQ)
      (mem_insert_self _ _) ((ha w hm).mpr hwA)
      (fun u h e' => (mem_insert.mp h).resolve_right (fun h' => hmiss ⟨u, h', e'⟩))
    exact piece_bound ht hxQ hx hd ha hb hu hi hs h₂ (mem_insert_self _ _)
      ((subset_insert _ _).trans (subset_insert _ _))
      (insert_subset_insert _ (insert_subset (mem_union_right _ hw) subset_union_left))
  have hk := hh.resolve_right h
  have hAB : Disjoint A B := Finset.disjoint_left.mpr
    (fun w hA hB => h ⟨w, mem_inter.mpr ⟨hA, hB⟩⟩)
  have hxA : x ∉ A := fun h => hx (mem_union_left _ h)
  have hxB : x ∉ B := fun h => hx (mem_union_right _ h)
  have hQB : Disjoint Q B := hd.mono_right subset_union_right
  have hU : Sprout G (insert x A) := by
    rw [← singleton_union]
    refine add_leaves (.start x) A (disjoint_singleton_left.mpr hxA)
      (fun a ha b hb => hi a (mem_union_left _ ha) b (mem_union_left _ hb)) ?_
    intro a hA
    exact ⟨x, ⟨mem_singleton_self _, ((ha a (mem_union_left _ hA)).mpr hA).symm⟩,
      fun _ h' => mem_singleton.mp h'.1⟩
  have hW : Sprout G (Q ∪ B) := by
    refine add_leaves hQ B hQB
      (fun a ha b hb => hi a (mem_union_right _ ha) b (mem_union_right _ hb)) ?_
    intro b hB
    have hm : b ∈ A ∪ B := mem_union_right _ hB
    obtain ⟨u, hq, e⟩ := (hb b hm).mpr hB
    exact ⟨u, ⟨hq, e⟩, fun v h => hu b hm v h.1 u hq h.2 e⟩
  have hd' : Disjoint (insert x A) (Q ∪ B) := disjoint_insert_left.mpr
    ⟨fun h => (mem_union.mp h).elim hxQ hxB,
      disjoint_union_right.mpr ⟨(hd.mono_right subset_union_left).symm, hAB⟩⟩
  have hanti : ∀ a ∈ insert x A, ∀ b ∈ Q ∪ B, ¬ G.Adj a b := by
    intro a hA b hB e
    rcases mem_insert.mp hA with rfl | hA <;> rcases mem_union.mp hB with hB | hB
    · exact hmiss ⟨b, hB, e⟩
    · exact disjoint_left.mp hAB ((ha b (mem_union_right _ hB)).mp e) hB
    · exact disjoint_left.mp hAB hA ((hb a (mem_union_left _ hA)).mp ⟨b, hB, e⟩)
    · exact hi _ (mem_union_left _ hA) _ (mem_union_right _ hB) e
  have hsize := separated_sprouts_bound hc ht hU hW hd' hanti
  rw [card_insert_of_notMem hxA, card_union_of_disjoint hQB] at hsize
  have hp := card_pos.mpr hQ.inhabited
  omega

end

/- With two distinct ports the stronger bound with an extra two holds.
If one connecting piece includes both ports, it carries every leaf. If not,
the two pieces carry disjoint sets of leaves covering B. -/
theorem long_overlap_two {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (A B Q : Finset V) (x y z : V) (hxQ : x ∉ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hyz : y ≠ z) (hQ : Sprout G Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (G.Adj y w ∨ G.Adj z w) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ v ∈ Q, G.Adj w v →
      (v = y ∧ ¬ G.Adj z w) ∨ (v = z ∧ ¬ G.Adj y w))
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w)
    (hs : A.card = k + 1) (hh : k ≤ B.card ∨ (A ∩ B).Nonempty) :
    B.card + 2 ≤ 2 * (A ∩ B).card := by
  classical
  have hcard : ∀ R : Finset V, y ∈ R → z ∈ R → 2 ≤ R.card := by
    intro R h₁ h₂
    have h := card_le_card (insert_subset h₁ (singleton_subset_iff.mpr h₂))
    rwa [card_insert_of_notMem (fun h' => hyz (mem_singleton.mp h')), card_singleton] at h
  have hb' : ∀ w ∈ A ∪ B, (∃ v ∈ Q, G.Adj w v) ↔ w ∈ B := by
    intro w hw
    rw [← hb w hw]
    constructor
    · rintro ⟨v, hv, e⟩
      rcases hu w hw v hv e with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl e.symm
      · exact .inr e.symm
    · rintro (e | e)
      · exact ⟨y, hy, e.symm⟩
      · exact ⟨z, hz, e.symm⟩
  have hu' : ∀ w ∈ A ∪ B, ∀ u ∈ Q, ∀ v ∈ Q, G.Adj w u → G.Adj w v → u = v := by
    intro w hw u hU v hV eu ev
    rcases hu w hw u hU eu with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;>
      rcases hu w hw v hV ev with ⟨h₂, _⟩ | ⟨h₂, _⟩
    · exact h₁.trans h₂.symm
    · exact (h (h₂ ▸ ev.symm)).elim
    · exact (h (h₂ ▸ ev.symm)).elim
    · exact h₁.trans h₂.symm
  by_cases he : ∃ v ∈ Q, G.Adj x v
  case neg =>
    have hsize := missed_piece hc ht hxQ hQ hx hd ha hb' hu' hi hs hh he
    have := hcard Q hy hz
    omega
  let leaves := fun R : Finset V => B.filter (fun w => ∃ v ∈ R, G.Adj w v)
  have hbound : ∀ R ⊆ Q, Sprout G (insert x R) →
      (leaves R).card + R.card ≤ 2 * (A ∩ leaves R).card := by
    intro R hr hR
    have sub : A ∪ leaves R ⊆ A ∪ B := union_subset_union (Subset.refl _) (filter_subset _ _)
    have hl : ∀ w ∈ A ∪ leaves R, (∃ v ∈ R, G.Adj w v) ↔ w ∈ leaves R := by
      intro w hw
      constructor
      · rintro ⟨v, hv, e⟩
        exact mem_filter.mpr ⟨(hb' w (sub hw)).mp ⟨v, hr hv, e⟩, v, hv, e⟩
      · exact fun h => (mem_filter.mp h).2
    exact piece_bound ht (fun h => hxQ (hr h)) (fun h => hx (sub h))
      ((hd.mono_left hr).mono_right sub) (fun w h => ha w (sub h)) hl
      (fun w h u h' v h'' => hu' w (sub h) u (hr h') v (hr h''))
      (fun v h w h' => hi v (sub h) w (sub h')) hs hR (mem_insert_self _ _)
      (subset_insert _ _) (insert_subset_insert _ subset_union_left)
  have full : ∀ R ⊆ Q, Sprout G (insert x R) → y ∈ R → z ∈ R →
      B.card + 2 ≤ 2 * (A ∩ B).card := by
    intro R hr hR hy' hz'
    have hfull : leaves R = B := by
      apply filter_eq_self.mpr
      intro w hw
      rcases (hb w (mem_union_right _ hw)).mpr hw with e | e
      · exact ⟨y, hy', e.symm⟩
      · exact ⟨z, hz', e.symm⟩
    have hn := hbound R hr hR
    rw [hfull] at hn
    have := hcard R hy' hz'
    omega
  obtain ⟨R, hr, hyr, hR⟩ := port_piece hQ hxQ hy he
  obtain ⟨S, hsq, hzs, hS⟩ := port_piece hQ hxQ hz he
  by_cases hzr : z ∈ R
  · exact full R hr hR hyr hzr
  by_cases hys : y ∈ S
  · exact full S hsq hS hys hzs
  have hcover : leaves R ∪ leaves S = B := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro w hw
    rcases (hb w (mem_union_right _ hw)).mpr hw with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, y, hyr, e.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, z, hzs, e.symm⟩)
  have hdis : Disjoint (leaves R) (leaves S) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hB, u, huR, eu⟩ := mem_filter.mp hw
    obtain ⟨_, v, hvS, ev⟩ := mem_filter.mp hw'
    have hm : w ∈ A ∪ B := mem_union_right _ hB
    have huv := hu' w hm u (hr huR) v (hsq hvS) eu ev
    subst v
    rcases hu w hm u (hr huR) eu with ⟨h, _⟩ | ⟨h, _⟩
    · exact hys (h ▸ hvS)
    · exact hzr (h ▸ huR)
  have hsum := card_union_of_disjoint hdis
  rw [hcover] at hsum
  have hint : (A ∩ B).card = (A ∩ leaves R).card + (A ∩ leaves S).card := by
    rw [← card_union_of_disjoint ((hdis.mono_left inter_subset_right).mono_right inter_subset_right),
      ← Finset.inter_union_distrib_left, hcover]
  have hnR := hbound R hr hR
  have hnS := hbound S hsq hS
  have hpR := card_pos.mpr (show R.Nonempty from ⟨y, hyr⟩)
  have hpS := card_pos.mpr (show S.Nonempty from ⟨z, hzs⟩)
  omega

theorem long_overlap {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Connected)
    (ht : ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ k + 2)
    (A B Q : Finset V) (x y z : V) (hxQ : x ∉ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hyz : y ≠ z) (hQ : Sprout G Q) (hx : x ∉ A ∪ B) (hd : Disjoint Q (A ∪ B))
    (ha : ∀ w ∈ A ∪ B, G.Adj x w ↔ w ∈ A)
    (hb : ∀ w ∈ A ∪ B, (G.Adj y w ∨ G.Adj z w) ↔ w ∈ B)
    (hu : ∀ w ∈ A ∪ B, ∀ v ∈ Q, G.Adj w v →
      (v = y ∧ ¬ G.Adj z w) ∨ (v = z ∧ ¬ G.Adj y w))
    (hi : ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, ¬ G.Adj v w)
    (hs : A.card = k + 1) (hh : k ≤ B.card ∨ (A ∩ B).Nonempty) :
    B.card + 1 ≤ 2 * (A ∩ B).card := by
  have h := long_overlap_two hc ht A B Q x y z hxQ hy hz hyz hQ hx hd ha hb hu hi hs hh
  omega

end Wow199

end

/- Independent -/
section
/- Rotation proof for Written on the Wall II, problem 199.
   Follow Jakob Schw's gap count for split graphs and the overlap
   approach of n1ghtr1der365. The count of disjoint pairs and the
   orientation argument apply at arbitrary connectivity.
   https://github.com/jakobschw17/wowii-199-split/blob/main/ROTATIONS.md
   https://github.com/n1ghtr1der365/wowii-199/blob/main/PROOFS.md -/

open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {a b : ℕ × ℕ} {w u : V}

end Wow199

end

/- Obstruction -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {w x y z u : V} {n k : ℕ} {p q : ℕ → V}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Sealed.end_avoids (hp : Sealed G p n) (ho : ¬ On p n u) (hx : x ∈ ends G p n) :
    ¬ G.Adj u x := by
  obtain ⟨r,hr,rfl⟩ := mem_ends.mp hx
  exact fun e => ho (hr.stays hp e.symm)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem end_avoids (hp : Long G w p n) (ho : ¬ On p n u) (hx : x ∈ ends G p n) :
    ¬ G.Adj u x := (Sealed.ofLong hp).end_avoids ho hx

end Wow199

end

/- Small -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
  {x y z u w : V} {p : ℕ → V} {n : ℕ}

end Wow199

end

/- Reduction -/
section
/- An equivalence with the remaining structural obstruction.  The
   statement below uses the frozen quantifiers, including the cut
   convention for complete graphs. -/
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k n : ℕ} {w u : V} {p : ℕ → V}

end Wow199

end

end

-- Source module Conjectures.WrittenOnTheWall.InducedTreeTraceability.Residual
section
section
/- A labelling of X gives a partition into mutually nonadjacent cliques.
   No assumption is imposed on vertices outside X. -/
open SimpleGraph Finset Wow190

namespace Wow199

def Classes {V I : Type} (G : SimpleGraph V) (X : Finset V) (f : V → I) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (f x = f y ↔ x = y ∨ G.Adj x y)

def Part {V I : Type} (X : Finset V) (f : V → I) (c : I) (v : V) : Prop :=
  v ∈ X ∧ f v = c

def Run {V I : Type} (X : Finset V) (f : V → I) (c : I) (q : ℕ → V) (n : ℕ) : Prop :=
  ∀ i j m, i ≤ j → j ≤ m → m ≤ n →
    Part X f c (q i) → Part X f c (q m) → Part X f c (q j)

def Runs {V I : Type} (G : SimpleGraph V) [Fintype V] (p : ℕ → V) (n : ℕ)
    (f : V → I) : Prop :=
  ∀ q, Reach G p n q → ∀ c, Run (ends G p n) f c q n

def labels {V I : Type} [DecidableEq I] (X : Finset V) (f : V → I) : Finset I :=
  X.image f

def marks {V I : Type} [DecidableEq I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ → V) (X : Finset V) (f : V → I) (b : ℕ × ℕ) : Finset I :=
  (contacts G p X b).image f

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k n i j : ℕ} {p q : ℕ → V}
  {f : V → I} {c : I} {X : Finset V} {x y w u : V} {b : ℕ × ℕ}

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Classes.equal (h : Classes G X f) (hx : x ∈ X) (hy : y ∈ X)
    (e : G.Adj x y) : f x = f y :=
  (h x hx y hy).mpr (.inr e)

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Classes.edge (h : Classes G X f) (hx : Part X f c x) (hy : Part X f c y)
    (hne : x ≠ y) : G.Adj x y :=
  ((h x hx.1 y hy.1).mp (hx.2.trans hy.2.symm)).resolve_left hne

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Classes.across (h : Classes G X f) (hx : Part X f c x) (hy : y ∈ X)
    (e : G.Adj x y) : Part X f c y :=
  ⟨hy, (h.equal hx.1 hy e).symm.trans hx.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_labels : c ∈ labels X f ↔ ∃ x, Part X f c x := by
  unfold labels Part
  exact mem_image

omit [DecidableEq V] [Fintype V] in
theorem mem_marks : c ∈ marks G p X f b ↔
    ∃ x, Part X f c x ∧ (G.Adj x (p b.1) ∨ G.Adj x (p b.2)) := by
  unfold marks
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x, ⟨(mem_contacts.mp hx).1,he⟩, (mem_contacts.mp hx).2⟩
  · rintro ⟨x,⟨hx,he⟩,e⟩
    exact ⟨x, mem_contacts.mpr ⟨hx,e⟩, he⟩

omit [DecidableEq V] [Fintype V] in
theorem marks_sub : marks G p X f b ⊆ labels X f :=
  image_subset_image contacts_sub

end Wow199

end

/- Runs -/
section
open Finset SimpleGraph Wow190

namespace Wow199

variable {V I : Type} {X : Finset V} {G : SimpleGraph V}
  {p q : ℕ → V} {n t : ℕ} {f : V → I} {c : I}

private theorem run_flip_iff :
    Run X f c (rev q n) n ↔ Run X f c q n := by
  constructor
  · intro hr i j m hij hjm hmn hi hm
    have hin : i ≤ n := by omega
    have hjn : j ≤ n := by omega
    have hh := hr (n - m) (n - j) (n - i) (by omega) (by omega) (by omega)
      (by simpa only [rev, Nat.sub_sub_self hmn] using hm)
      (by simpa only [rev, Nat.sub_sub_self hin] using hi)
    simpa only [rev, Nat.sub_sub_self hjn] using hh
  · intro hr i j m hij hjm hmn hi hm
    exact hr (n - m) (n - j) (n - i) (by omega) (by omega) (by omega) hm hi

/- An absent pivot separates the reversed part from the unchanged part. -/
private theorem run_turn_out (ht : t ≤ n) (hout : ¬ Part X f c (q t))
    (hr : Run X f c q n) : Run X f c (turn q t) n := by
  intro i j m hij hjm hmn hi hm
  by_cases hmt : m < t
  · rw [turn, if_pos hmt] at hm
    rw [turn, if_pos (by omega)] at hi
    rw [turn, if_pos (by omega)]
    exact hr (t - 1 - m) (t - 1 - j) (t - 1 - i) (by omega) (by omega) (by omega) hm hi
  rw [turn, if_neg hmt] at hm
  by_cases hit : i < t
  · rw [turn, if_pos hit] at hi
    exact (hout (hr (t - 1 - i) t m (by omega) (by omega) hmn hi hm)).elim
  rw [turn, if_neg hit] at hi
  rw [turn, if_neg (by omega)]
  exact hr i j m hij hjm hmn hi hm

private theorem turn_twice : turn (turn q t) t = q := by
  funext j
  by_cases hj : j < t
  · simp only [turn, if_pos hj, if_pos (show t - 1 - j < t by omega),
      show t - 1 - (t - 1 - j) = j by omega]
  · simp only [turn, if_neg hj]

variable [Fintype V]

/- When the first vertex belongs to the class, each later member has its
predecessor in the same class, by a rotation at that later member. -/
private theorem run_at_first (hf : Classes G (ends G p n) f) (hp : Line G p n)
    (hq : Reach G p n q) (h0 : Part (ends G p n) f c (q 0)) :
    Run (ends G p n) f c q n := by
  intro i j m _ hjm hmn _ hm
  have hl := hq.line hp
  induction m, hjm using Nat.le_induction with
  | base => exact hm
  | succ m _ ih =>
    have e := hf.edge h0 hm (line_ne hl (Nat.zero_le n) hmn (Nat.succ_ne_zero m).symm)
    have prev : q m ∈ ends G p n := hq.prev_mem hmn e
    exact ih (by omega) (hf.across hm prev (hl.adj m hmn).symm)

/- Reversal and each legal turn preserve the run predicate in both directions.
If the pivot belongs to the class, both paths start in the class. -/
private theorem run_base_iff (hf : Classes G (ends G p n) f) (hp : Line G p n)
    (hq : Reach G p n q) :
    Run (ends G p n) f c q n ↔ Run (ends G p n) f c p n := by
  induction hq with
  | base => exact Iff.rfl
  | flip _ ih => exact run_flip_iff.trans ih
  | @rotate q h t ht e ih =>
    refine Iff.trans ?_ ih
    by_cases hc : Part (ends G p n) f c (q t)
    · have h0 := hf.across hc h.first e.symm
      have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact e.ne rfl)
      have he : G.Adj (q t) (q (t - 1)) := by
        have a := (h.line hp).adj (t - 1) (by omega)
        rw [show t - 1 + 1 = t by omega] at a
        exact a.symm
      have h1 : Part (ends G p n) f c (turn q t 0) := by
        simpa only [turn, if_pos ht0, Nat.sub_zero] using hf.across hc (h.prev_mem ht e) he
      exact iff_of_true (run_at_first hf hp (h.rotate ht e) h1) (run_at_first hf hp h h0)
    · have ho : ¬ Part (ends G p n) f c (turn q t t) := by simpa [turn] using hc
      refine ⟨fun hr => ?_, run_turn_out ht hc⟩
      simpa only [turn_twice] using run_turn_out ht ho hr

/- Every endpoint clique occupies a single consecutive run in every
reachable ordering. -/
theorem Classes.runs {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {p : ℕ → V} {f : V → I}
    (hf : Classes G (ends G p n) f) (hp : Wow190.Line G p n) : Runs G p n f := by
  intro q hq c i j m hij hjm hmn hi hm
  obtain ⟨r, hr, he⟩ := mem_ends.mp hi.1
  have hs : Part (ends G p n) f c (r 0) := he.symm ▸ hi
  have hb := (run_base_iff hf hp hr).mp (run_at_first hf hp hr hs)
  exact (run_base_iff hf hp hq).mpr hb i j m hij hjm hmn hi hm

end Wow199

end

/- Moving -/
section
open SimpleGraph Finset Wow190

namespace Wow199

section
variable {V : Type} {p q r : ℕ → V} {n i s t m : ℕ} {b : ℕ × ℕ} {X : Finset V}

theorem GapView.flipped (hv : GapView p q n X b s t) (ht : t ≤ m) (hm : m ≤ n)
    (hr : ∀ j, j ≤ m → r j = q (m - j)) : GapView p r n X b (m - t) (m - s) := by
  have hs := hv.ord
  have hl := hv.len
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro i hi hi'
    rw [hr i (by omega)]
    exact hv.off _ (by omega) (by omega)
  rcases hv.order with h | h
  · right
    intro i hi hi'
    rw [hr i (by omega), h _ (by omega) (by omega)]
    congr 1
    omega
  left
  intro i hi hi'
  rw [hr i (by omega), h _ (by omega) (by omega)]
  congr 1
  omega

end

variable {V : Type} {G : SimpleGraph V} {p q r : ℕ → V} {n : ℕ}

inductive LeftReach (G : SimpleGraph V) (q : ℕ → V) (n : ℕ) : (ℕ → V) → Prop
  | base : LeftReach G q n q
  | rotate {r : ℕ → V} (h : LeftReach G q n r) {i : ℕ}
      (hi : i ≤ n) (e : G.Adj (r 0) (r i)) : LeftReach G q n (turn r i)

noncomputable def moving [Fintype V] (G : SimpleGraph V) (q : ℕ → V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ r, LeftReach G q n r ∧ r 0 = v)

theorem mem_moving [Fintype V] {v : V} :
    v ∈ moving G q n ↔ ∃ r, LeftReach G q n r ∧ r 0 = v := by
  classical
  simp [moving]

theorem LeftReach.first [Fintype V] (h : LeftReach G q n r) : r 0 ∈ moving G q n :=
  mem_moving.mpr ⟨r,h,rfl⟩

theorem LeftReach.reach (h : LeftReach G q n r) (hq : Reach G p n q) : Reach G p n r := by
  induction h with
  | base => exact hq
  | rotate _ h e ih => exact ih.rotate h e

theorem LeftReach.last (h : LeftReach G q n r) : r n = q n := by
  induction h with
  | base => rfl
  | rotate _ h e ih => rwa [turn,if_neg (Nat.not_lt.mpr h)]

theorem moving_sub [Fintype V] (hq : Reach G p n q) : moving G q n ⊆ ends G p n := by
  intro v hv
  obtain ⟨r, hr, rfl⟩ := mem_moving.mp hv
  exact (hr.reach hq).first

end Wow199

end

/- LabelCount -/
section
open Wow190 SimpleGraph Finset

namespace Wow199

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {p : ℕ → V} {f : V → I}

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem Runs.distinct_before (hr : Runs G p n f) {q : ℕ → V} (hq : Reach G p n q)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) (hi : q i ∈ ends G p n)
    (hj' : q j ∈ ends G p n) (ho : q (i+1) ∉ ends G p n) : f (q i) ≠ f (q j) := by
  intro heq
  exact ho (hr q hq (f (q i)) i (i+1) j (Nat.le_succ i) hij hj
    ⟨hi, rfl⟩ ⟨hj', heq.symm⟩).1

omit [DecidableRel G.Adj] in
/- Each label other than the last has exactly one gap immediately after its run. -/
theorem label_gap_size (hf : Classes G (ends G p n) f) (hr : Runs G p n f)
    (hp : Line G p n) :
    (labels (ends G p n) f).card = (gaps p n (ends G p n)).card + 1 := by
  have hbase : Reach G p n p := .base
  have hlast : f (p n) ∈ labels (ends G p n) f := mem_labels.mpr ⟨p n, hbase.last, rfl⟩
  have hsep {b : ℕ × ℕ} (h : Gap p n (ends G p n) b) {j : ℕ}
      (hlt : b.1 - 1 < j) (hle : j ≤ n) (hj : p j ∈ ends G p n) :
      f (p (b.1 - 1)) ≠ f (p j) := by
    apply hr.distinct_before hbase hlt hle h.prev hj
    rw [Nat.sub_add_cancel h.pos]
    exact h.off _ le_rfl h.ord
  have he : (gaps p n (ends G p n)).card =
      ((labels (ends G p n) f).erase (f (p n))).card := by
    refine card_bij (fun b _ => f (p (b.1 - 1))) ?_ ?_ ?_
    · intro b hb
      have h := mem_gaps.mp hb
      have hl := lt_of_le_of_lt h.ord h.lt
      exact mem_erase.mpr ⟨hsep h (by omega) le_rfl hbase.last,
        mem_labels.mpr ⟨_, h.prev, rfl⟩⟩
    · intro b hb c hc heq
      have u := mem_gaps.mp hb
      have v := mem_gaps.mp hc
      have eb := lt_of_le_of_lt u.ord u.lt
      have ec := lt_of_le_of_lt v.ord v.lt
      have pb := u.pos
      have pc := v.pos
      rcases lt_trichotomy b.1 c.1 with h | h | h
      · exact (hsep u (j := c.1 - 1) (by omega) (by omega) v.prev heq).elim
      · exact u.eq_of_meet v le_rfl u.ord h.ge (h.le.trans v.ord)
      · exact (hsep v (j := b.1 - 1) (by omega) (by omega) u.prev heq.symm).elim
    · intro c hc
      obtain ⟨hne, hmem⟩ := mem_erase.mp hc
      obtain ⟨x, hx, hxc⟩ := mem_labels.mp hmem
      obtain ⟨i, hi, rfl⟩ := end_on hx
      let T := (range (n+1)).filter fun j => p j ∈ ends G p n ∧ f (p j) = c
      obtain ⟨j, hj, hmax⟩ := T.exists_max_image id
        ⟨i, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hx, hxc⟩⟩
      obtain ⟨hjn, hX, hlabel⟩ := mem_filter.mp hj
      have hjlt : j < n := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hjn))
        (fun h => hne (hlabel.symm.trans (congrArg (fun z => f (p z)) h)))
      have ho : p (j+1) ∉ ends G p n := by
        intro hw
        have hnew := hf.across (c := c) ⟨hX, hlabel⟩ hw (hp.adj j hjlt)
        have : j+1 ≤ j := hmax (j+1) (mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hjlt), hnew.1, hnew.2⟩)
        omega
      obtain ⟨b, hb, hl, hu⟩ := index_gap hbase.first hbase.last hjlt ho
      have heq : b.1 = j+1 := by
        by_contra h
        exact (mem_gaps.mp hb).off j (by omega) (by omega) hX
      refine ⟨b, hb, ?_⟩
      rw [show b.1 - 1 = j by omega]
      exact hlabel
  rw [he, card_erase_add_one hlast]

end Wow199

end

/- Pivot -/
section
/- Active pivots for an endpoint clique.  At most its final vertex can
   fail to be exposed while the rest of the path is held fixed. -/
open SimpleGraph Finset Wow190

namespace Wow199
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k n i j : ℕ} {p q : ℕ → V}
  {f : V → I} {u x y : V}

structure HeadRun (G : SimpleGraph V) (p q : ℕ → V) (n : ℕ) (f : V → I)
    (j : ℕ) : Prop where
  lt : j < n
  cover : ∀ i, i ≤ n → (Part (ends G p n) f (f (q 0)) (q i) ↔ i ≤ j)
  off : q (j+1) ∉ ends G p n

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem first_run (hc : G.Connected) (hp : Sealed G p n) (ho : ¬On p n u)
    (hf : Classes G (ends G p n) f) (hr : Runs G p n f) (hq : Reach G p n q) :
    ∃ j, HeadRun G p q n f j := by
  classical
  have hfirst : Part (ends G p n) f (f (q 0)) (q 0) := ⟨hq.first,rfl⟩
  let S := (range (n+1)).filter (fun i => Part (ends G p n) f (f (q 0)) (q i))
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image id
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hfirst⟩⟩
  obtain ⟨hjn,hpart⟩ := mem_filter.mp hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hjn)
  have hlt : j < n := by
    apply lt_of_le_of_ne hle
    rintro rfl
    exact hq.separate hc hp ho (hf.edge hfirst hpart
      (line_ne (hq.line hp.toLine) (Nat.zero_le _) le_rfl (hp.pos hc ho).ne))
  have cover : ∀ i, i ≤ n → (Part (ends G p n) f (f (q 0)) (q i) ↔ i ≤ j) := by
    intro i hi
    exact ⟨fun h => hmax i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩),
      fun h => hr q hq _ 0 i j (Nat.zero_le _) h hle hfirst hpart⟩
  refine ⟨j,hlt,cover,fun h => ?_⟩
  have := (cover _ hlt).mp (hf.across hpart h ((hq.line hp.toLine).adj _ hlt))
  omega

/- Index i is the first vertex of a gap touched by the initial clique.
    The label to its left can be reached while the right end stays fixed. -/
structure Pivot (G : SimpleGraph V) (p q : ℕ → V) (n : ℕ) (f : V → I) (i : ℕ) : Prop where
  pos : 0 < i
  le : i ≤ n
  off : q i ∉ ends G p n
  left : q (i-1) ∈ ends G p n
  active : f (q (i-1)) ∈ labels (moving G q n) f
  hit : ∃ x, Part (ends G p n) f (f (q 0)) x ∧ G.Adj x (q i)

noncomputable def pivots (G : SimpleGraph V) (p q : ℕ → V) (n : ℕ) (f : V → I) :
    Finset ℕ := by
  classical
  exact (range (n+1)).filter (Pivot G p q n f)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_pivots : i ∈ pivots G p q n f ↔ Pivot G p q n f i := by
  classical
  rw [pivots,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le h.le),h⟩⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem HeadRun.near (h : HeadRun G p q n f j)
    (hp : Line G p n) (hq : Reach G p n q) :
    Pivot G p q n f (j+1) := by
  have hj := (h.cover j h.lt.le).mpr le_rfl
  have hm : q 0 ∈ moving G q n := LeftReach.first .base
  exact ⟨by omega,h.lt,h.off,hj.1,
    mem_labels.mpr ⟨q 0,hm,hj.2.symm⟩,q j,hj,(hq.line hp).adj j h.lt⟩

def Expose (G : SimpleGraph V) (q : ℕ → V) (n j : ℕ) (x : V) : Prop :=
  ∃ r, LeftReach G q n r ∧ r 0 = x ∧ ∀ t, j < t → r t = q t

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem HeadRun.open_before (h : HeadRun G p q n f j) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (hq : Reach G p n q) (hi : i < j) :
    ∃ r, LeftReach G q n r ∧ r 0 = q i ∧ ∀ t, j ≤ t → r t = q t := by
  have hs : i+1 ≤ n := Nat.le_trans hi h.lt.le
  have e := hf.edge (show Part (ends G p n) f (f (q 0)) (q 0) from ⟨hq.first,rfl⟩)
    ((h.cover _ hs).mpr hi) (line_ne (hq.line hp) (Nat.zero_le n) hs (by omega))
  refine ⟨turn q (i+1), .rotate .base hs e, ?_, ?_⟩
  · simp [turn]
  · intro t ht
    rw [turn,if_neg (by omega)]

omit [DecidableEq V] [DecidableEq I] [DecidableRel G.Adj] in
theorem HeadRun.open_last (h : HeadRun G p q n f j) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (hq : Reach G p n q)
    (hi : i < j) (e : G.Adj (q i) (q (j+1))) : Expose G q n j (q j) := by
  obtain ⟨r,hr,h0,he⟩ := h.open_before hp hf hq hi
  have e' : G.Adj (r 0) (r (j+1)) := by rwa [h0, he _ (by omega)]
  refine ⟨turn r (j+1), .rotate hr h.lt e', ?_, ?_⟩
  · simp only [turn, if_pos (Nat.zero_lt_succ _), Nat.add_sub_cancel, Nat.sub_zero]
    exact he _ le_rfl
  intro t ht
  rw [turn, if_neg (by omega), he _ ht.le]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem HeadRun.pivot (_h : HeadRun G p q n f j) (hq : Reach G p n q)
    (hpart : Part (ends G p n) f (f (q 0)) x) (hx : Expose G q n j x)
    (hi : j+1 < i) (hin : i ≤ n) (ho : q i ∉ ends G p n)
    (e : G.Adj x (q i)) : Pivot G p q n f i := by
  obtain ⟨r,hr,h0,he⟩ := hx
  have e' : G.Adj (r 0) (r i) := by rwa [h0,he _ (by omega)]
  have hm := (hr.rotate hin e').first
  rw [turn, if_pos (by omega), Nat.sub_zero, he _ (by omega)] at hm
  exact ⟨by omega, hin, ho, moving_sub hq hm, mem_labels.mpr ⟨_,hm,rfl⟩,x,hpart,e⟩


omit [DecidableRel G.Adj] in
theorem HeadRun.many_pivots (h : HeadRun G p q n f j) (hp : Sealed G p n)
    (ho : ¬ On p n u) (hf : Classes G (ends G p n) f)
    (hq : Reach G p n q) (hs : CutBound G k) :
    k ≤ (pivots G p q n f).card := by
  classical
  let J := (ends G p n).filter (fun x => f x = f (q 0) ∧ Expose G q n j x)
  let P := pivots G p q n f
  let target := fun i => if i = j+1 ∧ q j ∉ J then q j else q i
  let C := P.image target
  have sub : ∀ v ∈ J, Part (ends G p n) f (f (q 0)) v :=
    fun _ hv => ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
  have qmem : q 0 ∈ J := mem_filter.mpr ⟨hq.first,rfl,q,.base,rfl,fun _ _ => rfl⟩
  have early : ∀ i, i < j → q i ∈ J := by
    intro i hi
    have ht := (h.cover i (Nat.le_trans hi.le h.lt.le)).mpr hi.le
    obtain ⟨r,hr,hr0,hr'⟩ := h.open_before hp.toLine hf hq hi
    exact mem_filter.mpr ⟨ht.1,ht.2,r,hr,hr0,fun _ he => hr' _ he.le⟩
  have near : j+1 ∈ P := mem_pivots.mpr (h.near hp.toLine hq)
  have outside : ∀ i ∈ P, target i ∉ J ∧ On p n (target i) := by
    intro i hi
    have g := mem_pivots.mp hi
    unfold target
    split
    next hl => exact ⟨hl.2, hq.same.mp ⟨_,h.lt.le,rfl⟩⟩
    next => exact ⟨fun ht => g.off (sub _ ht).1, hq.same.mp ⟨_,g.le,rfl⟩⟩
  have hu : u ∉ J := fun h' => ho (end_on (sub _ h').1)
  have huc : u ∉ C := by
    intro h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact ho (outside i hi).2
  have h0c : q 0 ∉ C := by
    intro heq
    obtain ⟨i,hi,eq⟩ := mem_image.mp heq
    exact (outside i hi).1 (eq.symm ▸ qmem)
  apply le_trans (hs C (closed_cut qmem hu h0c huc ?_)) card_image_le
  intro x hx y e
  have hx' := sub x hx
  have ex := (mem_filter.mp hx).2.2
  have hxy : On p n y := by
    obtain ⟨r,hr,rfl⟩ := mem_ends.mp hx'.1
    exact hr.stays hp e
  obtain ⟨i,hi,rfl⟩ := hq.same.mpr hxy
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl (early _ hij)
  · by_cases hj : q i ∈ J
    · exact Or.inl hj
    · exact Or.inr (mem_image.mpr ⟨_,near, by simp [target,hj]⟩)
  have hne : q i ∉ ends G p n := fun he =>
    hji.not_ge ((h.cover i hi).mp (hf.across hx' he e))
  by_cases hstep : i = j+1
  · subst i
    have hlast : q j ∈ J := by
      obtain ⟨t,ht,et⟩ := hq.same.mpr (end_on hx'.1)
      have hpart : Part (ends G p n) f (f (q 0)) (q t) := et.symm ▸ hx'
      have htj := (h.cover t ht).mp hpart
      rcases lt_or_eq_of_le htj with hlt | heq
      · have ej : G.Adj (q t) (q (j+1)) := et.symm ▸ e
        have hqj := (h.cover j h.lt.le).mpr le_rfl
        exact mem_filter.mpr ⟨hqj.1,hqj.2,h.open_last hp.toLine hf hq hlt ej⟩
      · exact heq ▸ (et.symm ▸ hx : q t ∈ J)
    exact Or.inr (mem_image.mpr ⟨_,near, by simp [target,hlast]⟩)
  refine Or.inr (mem_image.mpr ⟨i,mem_pivots.mpr (h.pivot hq hx' ex (by omega) hi hne e),?_⟩)
  simp [target,hstep]

end Wow199

end

/- Fan -/
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k n i j s t : ℕ} {p q : ℕ → V}
  {f : V → I} {u : V} {b : ℕ × ℕ} {c : I}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Pivot.distinct (hi : Pivot G p q n f i) (hj : Pivot G p q n f j)
    (hr : Runs G p n f) (hq : Reach G p n q) (hij : i < j) :
    f (q (i-1)) ≠ f (q (j-1)) := by
  have := hi.pos
  have := hj.le
  exact hr.distinct_before hq (by omega : i-1 < j-1) (by omega) hi.left hj.left
    (by rw [Nat.sub_add_cancel hi.pos]; exact hi.off)

omit [DecidableRel G.Adj] in
theorem moving_many (hc : G.Connected) (hp : Sealed G p n) (ho : ¬On p n u)
    (hf : Classes G (ends G p n) f) (hr : Runs G p n f) (hs : CutBound G k)
    (hq : Reach G p n q) : k ≤ (labels (moving G q n) f).card := by
  obtain ⟨j,hj⟩ := first_run hc hp ho hf hr hq
  apply (hj.many_pivots hp ho hf hq hs).trans
  refine card_le_card_of_injOn (fun i => f (q (i-1))) (fun i hi => (mem_pivots.mp hi).active) ?_
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact ((mem_pivots.mp hi).distinct (mem_pivots.mp hj) hr hq h he).elim
  · exact h
  · exact ((mem_pivots.mp hj).distinct (mem_pivots.mp hi) hr hq h he.symm).elim

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Pivot.starts (hi : Pivot G p q n f i)
    (hp : Line G p n) (hq : Reach G p n q)
    (hv : GapView p q n (ends G p n) b s t)
    (h : q i = p b.1 ∨ q i = p b.2) : s = i := by
  have hst := hv.ord
  have htn := hv.le
  have hpos := hi.pos
  have hin := hi.le
  have eq : i = s ∨ i = t := by
    have l := hq.line hp
    rcases hv.endpoints with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases h with h | h
    · exact .inl (l.inj hin (hst.trans htn) (h.trans h1.symm))
    · exact .inr (l.inj hin htn (h.trans h2.symm))
    · exact .inr (l.inj hin htn (h.trans h2.symm))
    · exact .inl (l.inj hin (hst.trans htn) (h.trans h1.symm))
  by_contra hn
  exact hv.off (i-1) (by omega) (by omega) hi.left

theorem label_degree (hc : G.Connected) (hp : Sealed G p n) (ho : ¬On p n u)
    (hf : Classes G (ends G p n) f) (hr : Runs G p n f) (hs : CutBound G k)
    (hc' : c ∈ labels (ends G p n) f) :
    k ≤ ((gaps p n (ends G p n)).filter
      (fun b => c ∈ marks G p (ends G p n) f b)).card := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_labels.mp hc'
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hx
  obtain ⟨j,hj⟩ := first_run hc hp ho hf hr hq
  apply (hj.many_pivots hp ho hf hq hs).trans
  have findView : ∀ b ∈ gaps p n (ends G p n),
      ∃ s t, GapView p q n (ends G p n) b s t :=
    fun b hb => (mem_gaps.mp hb).orientation hq
  choose! first last hview using findView
  apply card_le_card_of_surjOn first
  intro i hi
  have hpiv := mem_pivots.mp hi
  obtain ⟨x, hx, e⟩ := hpiv.hit
  obtain ⟨b,hb,hbi⟩ := at_port hp hx.1 e hpiv.off
  have h := mem_portals.mp hbi
  refine ⟨b, mem_filter.mpr ⟨hb, mem_marks.mpr ⟨x, hx,?_⟩⟩,
    hpiv.starts hp.toLine hq (hview b hb) h⟩
  rcases h with he | he
  · exact Or.inl (he ▸ e)
  · exact Or.inr (he ▸ e)

end Wow199

end

/- LabelOrientation -/
section
open Wow190 SimpleGraph Finset

namespace Wow199

section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V}
  {p q r : ℕ → V} {n s t : ℕ} {b : ℕ × ℕ}

/- When the fixed last vertex sees the far end of a nonsingleton gap,
every rotation from the left leaves the whole gap and its suffix in place. -/
theorem LeftReach.fixed_suffix (hl : LeftReach G q n r) (hq : Reach G p n q)
    (hv : GapView p q n (ends G p n) b s t) (hst : s < t) (e : G.Adj (q n) (q t)) :
    ∀ j, s ≤ j → r j = q j := by
  induction hl with
  | base => exact fun _ _ => rfl
  | @rotate r h i hi ei ih =>
    have hr := h.reach hq
    have hoff : ∀ j, s ≤ j → j ≤ t → r j ∉ ends G p n := by
      intro j hj hj'
      rw [ih _ hj]
      exact hv.off j hj hj'
    have et : G.Adj (r n) (r t) := by rwa [h.last, ih t hst.le]
    have hit : i ≤ t :=
      hr.pivot_le (by omega) et (hoff _ (by omega) (by omega)) hi ei
    have his : i ≤ s := by
      by_contra! hsi
      exact hoff _ (by omega) (by omega) (hr.prev_mem hi ei)
    intro j hj
    rw [turn, if_neg (by omega), ih _ hj]

/- A contact of the fixed last vertex can only be the far end of the gap. -/
theorem GapView.last_sees (hv : GapView p q n (ends G p n) b s t) (hq : Reach G p n q)
    (e : G.Adj (q n) (p b.1) ∨ G.Adj (q n) (p b.2)) : G.Adj (q n) (q t) := by
  have h : ∀ i, b.1 ≤ i → i ≤ b.2 → G.Adj (q n) (p i) → G.Adj (q n) (q t) := by
    intro i hi hi' ei
    obtain ⟨j, hj, hj', he⟩ := hv.covers hi hi'
    rw [← he] at ei
    have hjt : j = t := by
      by_contra hne
      exact hv.off (j + 1) (by omega) (by omega) (hq.next_mem (hj'.trans hv.le) ei)
    exact hjt ▸ ei
  have hord : b.1 ≤ b.2 := by
    have := hv.ord
    have := hv.len
    omega
  exact e.elim (h _ le_rfl hord) (h _ hord le_rfl)

/- Every possible first vertex of a left rotation sequence lies strictly
before a nonsingleton gap touched by the fixed last vertex. -/
theorem GapView.moving_before (hv : GapView p q n (ends G p n) b s t)
    (hq : Reach G p n q) (hp : Line G p n) (hst : s < t)
    (e : G.Adj (q n) (p b.1) ∨ G.Adj (q n) (p b.2)) (hx : x ∈ moving G q n) :
    ∃ j, j < s ∧ q j = x := by
  obtain ⟨r, hl, rfl⟩ := mem_moving.mp hx
  have hr := hl.reach hq
  obtain ⟨j, hj, he⟩ := hq.same.mpr (end_on hr.first)
  refine ⟨j, ?_, he⟩
  by_contra! hsj
  have hfix := hl.fixed_suffix hq hv hst (hv.last_sees hq e) j hsj
  have hj0 := (hr.line hp).inj hj (Nat.zero_le _) (hfix.trans he)
  exact hv.off 0 (by omega) (by omega) hq.first

end

section

variable {V I : Type} [Fintype V] [DecidableEq I] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {p q : ℕ → V} {f : V → I} {b : ℕ × ℕ}

/- If both ends touch a nonsingleton gap, the labels attainable by moving
either one while fixing the other lie on opposite sides of that gap. -/
theorem Gap.disjoint_moving_labels (hg : Gap p n (ends G p n) b)
    (hp : Line G p n) (hr : Runs G p n f) (hne : b.1 < b.2) (hq : Reach G p n q)
    (h0 : q 0 ∈ contacts G p (ends G p n) b) (hn : q n ∈ contacts G p (ends G p n) b) :
    Disjoint (labels (moving G q n) f) (labels (moving G (rev q n) n) f) := by
  obtain ⟨s, t, hv⟩ := hg.orientation hq
  have ht := hv.le
  have hst : s < t := by have := hv.len; omega
  have hv' : GapView p (rev q n) n (ends G p n) b (n - t) (n - s) :=
    hv.flipped ht le_rfl (fun _ _ => rfl)
  have hn' : rev q n n ∈ contacts G p (ends G p n) b := by simpa [rev] using h0
  refine Finset.disjoint_left.mpr ?_
  intro c hc hc'
  obtain ⟨x, hx, hfx⟩ := mem_labels.mp hc
  obtain ⟨y, hy, hfy⟩ := mem_labels.mp hc'
  obtain ⟨i, hi, rfl⟩ := hv.moving_before hq hp hst (mem_contacts.mp hn).2 hx
  obtain ⟨j, hj, rfl⟩ := hv'.moving_before hq.flip hp (by omega) (mem_contacts.mp hn').2 hy
  have hs := hr q hq c i s (n - j) hi.le (by omega) (Nat.sub_le n j)
    ⟨moving_sub hq hx, hfx⟩ ⟨moving_sub hq.flip hy, hfy⟩
  exact hv.off s le_rfl hst.le hs.1

omit [DecidableRel G.Adj] in
private theorem moving_labels_sub (hq : Reach G p n q) :
    labels (moving G q n) f ⊆ labels (ends G p n) f :=
  image_subset_image (moving_sub hq)

/- With fewer than twice the guaranteed fan size in labels, the two ends
of a reachable ordering cannot both touch the same nonsingleton gap. -/
theorem Gap.no_marked_pair (hg : Gap p n (ends G p n) b)
    (hp : Line G p n) (hr : Runs G p n f) (hne : b.1 < b.2)
    (hfan : ∀ q, Reach G p n q → k ≤ (labels (moving G q n) f).card)
    (hm : (labels (ends G p n) f).card < 2 * k) (hq : Reach G p n q)
    (h0 : q 0 ∈ contacts G p (ends G p n) b) (hn : q n ∈ contacts G p (ends G p n) b) :
    False := by
  have hbound := Wow190.pair_count (moving_labels_sub hq) (moving_labels_sub hq.flip)
    (hg.disjoint_moving_labels hp hr hne hq h0 hn)
  have := hfan _ hq
  have := hfan _ hq.flip
  omega

end

/- A nonsingleton gap touched by whole classes can mark fewer than k classes. -/
theorem Gap.mark_few {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ} {p : ℕ → V}
    {f : V → I} {b : ℕ × ℕ} (hg : Gap p n (ends G p n) b) (hp : Line G p n)
    (hr : Runs G p n f) (hne : b.1 < b.2)
    (hfan : ∀ q, Reach G p n q → k ≤ (labels (moving G q n) f).card)
    (hm : (labels (ends G p n) f).card < 2 * k)
    (hfull : ∀ x ∈ ends G p n, f x ∈ marks G p (ends G p n) f b →
      x ∈ contacts G p (ends G p n) b) :
    (marks G p (ends G p n) f b).card < k := by
  by_contra! hbig
  obtain ⟨c, hc⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) hbig)
  obtain ⟨x, ⟨hx, _⟩, ex⟩ := mem_marks.mp hc
  obtain ⟨q, hq, rfl⟩ := mem_ends.mp hx
  have hd : Disjoint (marks G p (ends G p n) f b) (labels (moving G (rev q n) n) f) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hm' hd'
    obtain ⟨y, hy, hfy⟩ := mem_labels.mp hd'
    obtain ⟨r, hl, rfl⟩ := mem_moving.mp hy
    have hr' := hl.reach hq.flip
    have h0 := hfull _ hr'.first (hfy.symm ▸ hm')
    have hn : r n ∈ contacts G p (ends G p n) b := by
      rw [hl.last, rev, Nat.sub_self]
      exact mem_contacts.mpr ⟨hq.first, ex⟩
    exact hg.no_marked_pair hp hr hne hfan hm hr' h0 hn
  have hbound := Wow190.pair_count marks_sub (moving_labels_sub hq.flip) hd
  have := hfan _ hq.flip
  omega

end Wow199

end

/- LabelsTrees -/
section
open Wow190 SimpleGraph Finset WowRadius84

namespace Wow199

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ} {p : ℕ → V}
    {f : V → I} {a b : ℕ × ℕ}

omit [Fintype V] in
/- One representative from each class gives a stable set. Prefer a
representative that contacts b whenever its class marks b. -/
private theorem pick_labels {X : Finset V} (hf : Classes G X f) (p : ℕ → V) (b : ℕ × ℕ) :
    ∃ Y ⊆ X, Stable G Y ∧ Set.InjOn f (Y : Set V) ∧
      (∀ c ∈ labels X f, ∃ v ∈ Y, f v = c) ∧
      (contacts G p Y b).image f = marks G p X f b := by
  have pick : ∀ c : I, ∃ v : V, (c ∈ labels X f → Part X f c v) ∧
      (c ∈ marks G p X f b → v ∈ contacts G p X b) := by
    intro c
    by_cases hm : c ∈ marks G p X f b
    · obtain ⟨v, hv, e⟩ := mem_marks.mp hm
      exact ⟨v, fun _ => hv, fun _ => mem_contacts.mpr ⟨hv.1, e⟩⟩
    by_cases hl : c ∈ labels X f
    · obtain ⟨v, hv⟩ := mem_labels.mp hl
      exact ⟨v, fun _ => hv, fun h => (hm h).elim⟩
    · exact ⟨p 0, fun h => (hl h).elim, fun h => (hm h).elim⟩
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice pick
  let Y := (labels X f).image r
  have sub : Y ⊆ X := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    exact ((hr c).1 hc).1
  have inj : Set.InjOn f (Y : Set V) := by
    intro u hu v hv e
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hu
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hv
    exact congrArg r ((((hr c).1 hc).2.symm.trans e).trans ((hr d).1 hd).2)
  have hi : Stable G Y := fun u hu v hv e =>
    e.ne (inj hu hv (hf.equal (sub hu) (sub hv) e))
  refine ⟨Y, sub, hi, inj, fun c hc => ⟨r c, mem_image_of_mem _ hc, ((hr c).1 hc).2⟩, ?_⟩
  apply Subset.antisymm
  · intro c hc
    obtain ⟨v, hv, h⟩ := mem_image.mp hc
    obtain ⟨hY, e⟩ := mem_contacts.mp hv
    exact mem_marks.mpr ⟨v, ⟨sub hY, h⟩, e⟩
  · intro c hc
    have hl := marks_sub hc
    exact mem_image.mpr ⟨r c, mem_contacts.mpr
      ⟨mem_image_of_mem _ hl, (mem_contacts.mp ((hr c).2 hc)).2⟩, ((hr c).1 hl).2⟩

/- A gap supports an induced tree with one independent leaf per mark.
A gap with two distinct ports needs at least two additional vertices. -/
private theorem Gap.mark_sprout (hb : Gap p n (ends G p n) b) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) :
    ∃ Q L : Finset V, Sprout G (Q ∪ L) ∧ Q ⊆ block p b.1 b.2 ∧ Disjoint Q L ∧
      0 < Q.card ∧ (b.1 ≠ b.2 → 2 ≤ Q.card) ∧
      L ⊆ contacts G p (ends G p n) b ∧ Stable G L ∧
      L.image f = marks G p (ends G p n) f b ∧ L.card = (marks G p (ends G p n) f b).card := by
  obtain ⟨Y, hY, hi, inj, _, hmarks⟩ := pick_labels hf p b
  obtain ⟨Q, hQ, hsub, hu, hv⟩ := hb.spine hp
  let L := contacts G p Y b
  have hl : L ⊆ Y := contacts_sub
  have hL : L ⊆ contacts G p (ends G p n) b :=
    fun _ h => mem_contacts.mpr ⟨hY (hl h), (mem_contacts.mp h).2⟩
  have hdis : Disjoint Q L := (hb.off_block.mono_left hsub).mono_right (hl.trans hY)
  have hstable : Stable G L := fun u h v h' => hi u (hl h) v (hl h')
  have hcard : L.card = (marks G p (ends G p n) f b).card := by
    rw [← hmarks]
    exact (card_image_of_injOn (s := L) (inj.mono hl)).symm
  have htwo : b.1 ≠ b.2 → 2 ≤ Q.card := by
    intro hn
    have hne := line_ne hp (hb.ord.trans hb.lt.le) hb.lt.le hn
    have h := card_le_card (insert_subset hu (singleton_subset_iff.mpr hv))
    rwa [card_pair hne] at h
  refine ⟨Q, L, ?_, hsub, hdis, card_pos.mpr hQ.inhabited, htwo, hL, hstable, hmarks, hcard⟩
  apply add_leaves hQ L hdis hstable
  intro z hz
  obtain ⟨u, hu', e⟩ : ∃ u ∈ Q, G.Adj z u := by
    rcases (mem_contacts.mp hz).2 with e | e
    · exact ⟨_, hu, e⟩
    · exact ⟨_, hv, e⟩
  refine ⟨u, ⟨hu', e⟩, ?_⟩
  rintro v ⟨hv', e'⟩
  obtain ⟨i, si, rfl⟩ := mem_image.mp (hsub hv')
  obtain ⟨j, sj, rfl⟩ := mem_image.mp (hsub hu')
  exact congrArg p (hb.unique_contact hp (hY (hl hz)) (mem_Icc.mp si).1 (mem_Icc.mp si).2
    (mem_Icc.mp sj).1 (mem_Icc.mp sj).2 e' e)

theorem Gap.mark_bound (hb : Gap p n (ends G p n) b) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (ht : TreeBound G k) :
    (marks G p (ends G p n) f b).card ≤ k + 1 ∧
    ((marks G p (ends G p n) f b).card = k + 1 → b.1 = b.2) := by
  obtain ⟨Q, L, hT, _, hd, hpQ, htwo, _, _, _, hcard⟩ := hb.mark_sprout hp hf
  have hsize := ht _ hT.tree
  rw [card_union_of_disjoint hd, hcard] at hsize
  refine ⟨by omega, fun hs => ?_⟩
  by_contra hne
  have := htwo hne
  omega

/- At equality all vertices of a marked class see a port. A missing
vertex would be a new pendant neighbor of its class representative. -/
theorem Gap.mark_full (hb : Gap p n (ends G p n) b) (hp : Line G p n)
    (hf : Classes G (ends G p n) f) (ht : TreeBound G k)
    (hfull : (marks G p (ends G p n) f b).card = k + 1 ∨
      (b.1 < b.2 ∧ (marks G p (ends G p n) f b).card = k))
    {x : V} (hx : x ∈ ends G p n) (h : f x ∈ marks G p (ends G p n) f b) :
    x ∈ contacts G p (ends G p n) b := by
  by_contra hmiss
  obtain ⟨Q, L, hT, hsub, hd, hpQ, htwo, hL, hi, hmarks, hcard⟩ := hb.mark_sprout hp hf
  have hxL : x ∉ L := fun h' => hmiss (hL h')
  have hxQ : x ∉ Q := fun h' => disjoint_left.mp hb.off_block (hsub h') hx
  have hxT : x ∉ Q ∪ L := fun h' => (mem_union.mp h').elim hxQ hxL
  rw [← hmarks] at h
  obtain ⟨u, hu, heq⟩ := mem_image.mp h
  have huX := contacts_sub (hL hu)
  have hxu : G.Adj x u := ((hf x hx u huX).mp heq.symm).resolve_left
    (fun h' => hxL (h'.symm ▸ hu))
  have only : ∀ v ∈ Q ∪ L, G.Adj x v → v = u := by
    intro v hv e
    rcases mem_union.mp hv with hq | hl
    · obtain ⟨i, hi', rfl⟩ := mem_image.mp (hsub hq)
      rcases hb.portal hp hx (mem_Icc.mp hi').1 (mem_Icc.mp hi').2 e with h' | h'
      · exact (hmiss (mem_contacts.mpr ⟨hx, .inl (h' ▸ e)⟩)).elim
      · exact (hmiss (mem_contacts.mpr ⟨hx, .inr (h' ▸ e)⟩)).elim
    · have hvX := contacts_sub (hL hl)
      exact ((hf v hvX u huX).mp ((hf.equal hx hvX e).symm.trans heq.symm)).resolve_right
        (hi v hl u hu)
  have hsize := ht _ (Sprout.grow hT x u hxT (mem_union_right _ hu) hxu only).tree
  rw [card_insert_of_notMem hxT, card_union_of_disjoint hd, hcard] at hsize
  rcases hfull with hs | ⟨hne, hs⟩
  · omega
  · have := htwo hne.ne
    omega

theorem Gap.mark_neighbour (ha : Gap p n (ends G p n) a) (hp : Line G p n)
    (ht : TreeBound G k) (hf : Classes G (ends G p n) f)
    (hs : k < (marks G p (ends G p n) f a).card)
    {x y : V} (hx : x ∈ portals p a) (e : G.Adj x y) (hy : y ∉ ends G p n) :
    ∃ v ∈ ends G p n, G.Adj v y := by
  obtain ⟨_, L, _, _, _, _, _, hL, hi, _, hcard⟩ := ha.mark_sprout hp hf
  have hb := ha.mark_bound hp hf ht
  have hsz := le_antisymm hb.1 hs
  have he := hb.2 hsz
  have ex := (mem_short_port he).mp hx
  have sub : L ⊆ ends G p n := hL.trans contacts_sub
  obtain ⟨v, hv, ev⟩ := saturated_neighbour (S := L) ht
    (fun h => (ha.port_info hx).1 (sub h)) hi
    (fun v h => ex.symm ▸ ((mem_short he).mp (hL h)).2) (hcard.trans hsz) e
    (fun h => hy (sub h))
  exact ⟨v, sub hv, ev⟩

/- Choose the representatives in favor of b. Fullness at a guarantees
that this same choice sees every mark at a, including every common mark. -/
theorem Gap.mark_overlap (ha : Gap p n (ends G p n) a) (hb : Gap p n (ends G p n) b)
    (hc : G.Connected) (hp : Line G p n) (ht : TreeBound G k)
    (hf : Classes G (ends G p n) f)
    (hs : (marks G p (ends G p n) f a).card = k + 1)
    (hh : k ≤ (marks G p (ends G p n) f b).card ∨
      (marks G p (ends G p n) f a ∩ marks G p (ends G p n) f b).Nonempty) :
    (marks G p (ends G p n) f b).card + 1 ≤
      2 * (marks G p (ends G p n) f a ∩ marks G p (ends G p n) f b).card := by
  by_cases heq : a = b
  · subst b
    rw [inter_self, hs]
    omega
  let X := ends G p n
  let M := marks G p X f
  obtain ⟨Y, hY, hi, inj, hrep, hB⟩ := pick_labels hf p b
  let A := contacts G p Y a
  let B := contacts G p Y b
  have sub : A ∪ B ⊆ Y := union_subset contacts_sub contacts_sub
  have subX := sub.trans hY
  have hstable : Stable G (A ∪ B) := fun u h v h' => hi u (sub h) v (sub h')
  have hA : A.image f = M a := by
    apply Subset.antisymm
    · intro c h
      obtain ⟨u, hu, e⟩ := mem_image.mp h
      obtain ⟨huY, e'⟩ := mem_contacts.mp hu
      exact mem_marks.mpr ⟨u, ⟨hY huY, e⟩, e'⟩
    · intro c h
      obtain ⟨u, hu, e⟩ := hrep _ (marks_sub h)
      have huc := ha.mark_full hp hf ht (.inl hs) (hY hu) (e.symm ▸ h)
      exact mem_image.mpr ⟨u, mem_contacts.mpr ⟨hu, (mem_contacts.mp huc).2⟩, e⟩
  have hI : (A ∩ B).image f = M a ∩ M b := by
    rw [image_inter_of_injOn A B (inj.mono (by rw [← Finset.coe_union]; exact sub)), hA]
    exact congrArg (fun S => M a ∩ S) hB
  have hnA : A.card = k + 1 :=
    (card_image_of_injOn (s := A) (inj.mono contacts_sub)).symm.trans
      ((congrArg Finset.card hA).trans hs)
  have hnB : B.card = (M b).card :=
    (card_image_of_injOn (s := B) (inj.mono contacts_sub)).symm.trans (congrArg Finset.card hB)
  have hnI : (A ∩ B).card = (M a ∩ M b).card :=
    (card_image_of_injOn (s := A ∩ B) (inj.mono (inter_subset_left.trans
      (show A ⊆ Y from contacts_sub)))).symm.trans (congrArg Finset.card hI)
  have hh' : k ≤ B.card ∨ (A ∩ B).Nonempty := hh.imp (fun h => h.trans hnB.ge)
    (fun h => card_pos.mp ((card_pos.mpr h).trans_le hnI.ge))
  change (M b).card + 1 ≤ 2 * (M a ∩ M b).card
  rw [← hnB, ← hnI]
  have ax := (ha.mark_bound hp hf ht).2 hs
  have hout : p a.1 ∉ A ∪ B := fun hm => ha.off _ le_rfl ha.ord (subX hm)
  have mask : ∀ z ∈ A ∪ B, G.Adj (p a.1) z ↔ z ∈ A := by
    intro z hz
    rw [adj_comm, show A = contacts G p Y a from rfl, mem_short ax, and_iff_right (sub hz)]
  have non := ha.outside_other hb hp heq
  by_cases hsingle : b.1 = b.2
  · have hne : p a.1 ≠ p b.1 := fun h => non (h.symm ▸ block_mem le_rfl hb.ord)
    have hbo : p b.1 ∉ A ∪ B := fun hm => hb.off _ le_rfl hb.ord (subX hm)
    refine star_overlap hc ht A B (p a.1) (p b.1) hne hout hbo mask ?_ hstable hnA hh'
    intro z hz
    rw [adj_comm, show B = contacts G p Y b from rfl, mem_short hsingle, and_iff_right (sub hz)]
  obtain ⟨Q, hQ, hsub, hy, hz⟩ := hb.spine hp
  have hne := line_ne hp (hb.ord.trans hb.lt.le) hb.lt.le hsingle
  have hd := (hb.off_block.mono_left hsub).mono_right subX
  refine long_overlap hc ht A B Q (p a.1) (p b.1) (p b.2)
    (fun hm => non (hsub hm)) hy hz hne hQ hout hd mask ?_ ?_ hstable hnA hh'
  · intro z h
    rw [adj_comm (u := p b.1), adj_comm (u := p b.2),
      show B = contacts G p Y b from rfl, mem_contacts, and_iff_right (sub h)]
  · exact fun z h v hv e => hb.contact_pair hp hsingle (subX h) (hsub hv) e

end Wow199

end

/- LabelCut -/
section
open SimpleGraph Finset Wow190

namespace Wow199
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {y : V} {f : V → I}

theorem label_cut (hp : Sealed G p n) (hf : Classes G (ends G p n) f)
    (ht : TreeBound G k) (hcut : CutBound G k) (ho : ¬On p n y) :
    k ≤ (((gaps p n (ends G p n)).filter
      (fun b => (marks G p (ends G p n) f b).card ≤ k)).biUnion (portals p)).card := by
  let X := ends G p n
  let B := gaps p n X
  let L := marks G p X f
  let U := B.filter (fun b => k < (L b).card)
  let D := B.filter (fun b => (L b).card ≤ k)
  let S := X ∪ U.biUnion (portals p)
  let C := D.biUnion (portals p)
  have hr : Reach G p n p := .base
  have hcover : ∀ z ∈ X, ∀ v, G.Adj z v → v ∈ S ∨ v ∈ C := by
    intro z hz v e
    by_cases hv : v ∈ X
    · exact Or.inl (mem_union_left _ hv)
    obtain ⟨b,hb,hm⟩ := at_port hp hz e hv
    rcases lt_or_ge k (L b).card with h | h
    · exact Or.inl (mem_union_right _ (mem_biUnion.mpr
        ⟨b, mem_filter.mpr ⟨hb,h⟩, hm⟩))
    exact Or.inr (mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hb,h⟩, hm⟩)
  have miss : ∀ T : Finset (ℕ × ℕ), T ⊆ B → y ∉ T.biUnion (portals p) := by
    intro T hT hy
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp hy
    exact ho (((mem_gaps.mp (hT hb)).port_info h).2)
  have hyS : y ∉ S := fun h => (mem_union.mp h).elim (fun h' => ho (end_on h'))
    (miss U (filter_subset _ _))
  have hyC : y ∉ C := miss D (filter_subset _ _)
  have ha : p 0 ∈ S := mem_union_left _ hr.first
  have haC : p 0 ∉ C := by
    intro h
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
    exact ((mem_gaps.mp (mem_filter.mp hb).1).port_info h).1 hr.first
  refine hcut C (closed_cut ha hyS haC hyC ?_)
  intro x hx v e
  rcases mem_union.mp hx with h | h
  · exact hcover x h v e
  by_cases hv : v ∈ X
  · exact Or.inl (mem_union_left _ hv)
  obtain ⟨b,hb,hx'⟩ := mem_biUnion.mp h
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  obtain ⟨z,hz,ez⟩ := (mem_gaps.mp hb).mark_neighbour hp.toLine ht hf hs hx' e hv
  exact hcover z hz v ez

end Wow199

end

/- ClusterFree -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  [DecidableRel G.Adj] {n k : ℕ} {p : ℕ → V} {w u : V} {f : V → I}

set_option maxHeartbeats 900000 in
/- Even allowing distinct adjacent endpoints inside any number of
    mutually nonadjacent cliques does not permit a missed vertex. -/
theorem Sealed.no_classes (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) (hp : Sealed G p n)
    (ho : ¬On p n u) (hf : Classes G (ends G p n) f) : False := by
  have hl := hp.toLine
  have hr := hf.runs hl
  refine portal_count (labels (ends G p n) f) (gaps p n (ends G p n))
    (marks G p (ends G p n) f) (portals p) k hk (label_gap_size hf hr hl)
    (fun _ _ => marks_sub) (fun _ => label_degree hc hp ho hf hr hs)
    (fun _ hb => ((mem_gaps.mp hb).mark_bound hl hf ht).1)
    (fun a ha ha' b hb hb' => (mem_gaps.mp ha).mark_overlap
      (mem_gaps.mp hb) hc hl ht hf ha' hb')
    (label_cut hp hf ht hs ho) (fun _ _ => Finset.card_le_two) ?_
  intro hm b hb hp2
  have g := mem_gaps.mp hb
  have hne : b.1 < b.2 := lt_of_le_of_ne g.ord (by
    intro he
    simp [portals, he] at hp2)
  have hbound := g.mark_bound hl hf ht
  by_contra! hge
  have hsmall := lt_of_le_of_ne hbound.1
    (fun h => hne.ne (hbound.2 h))
  have heq := le_antisymm (Nat.le_of_lt_succ hsmall) hge
  exact (g.mark_few hl hr hne (fun _ => moving_many hc hp ho hf hr hs) hm
    (fun _ hx h => g.mark_full hl hf ht (.inr ⟨hne,heq⟩) hx h)).not_ge hge

def HasThree (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ ¬G.Adj x z

omit [Fintype V] in
theorem classes_of_no_three {X : Finset V} (h : ¬HasThree G X) :
    Classes G X (fun x => X.filter (fun z => x = z ∨ G.Adj x z)) := by
  let r := fun a b => a = b ∨ G.Adj a b
  have tr : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, r a b → r b c → r a c := by
    intro a ha b hb c hc e e'
    rcases e with rfl | e
    · exact e'
    rcases e' with rfl | e'
    · exact Or.inr e
    by_cases eq : a = c
    · exact Or.inl eq
    exact Or.inr (by_contra fun hh => h ⟨a,ha,b,hb,c,hc,e,e',eq,hh⟩)
  intro a ha b hb
  constructor
  · intro eq
    have m : b ∈ X.filter (fun z => a = z ∨ G.Adj a z) := by
      change (X.filter (fun z => a = z ∨ G.Adj a z)) =
        (X.filter (fun z => b = z ∨ G.Adj b z)) at eq
      rw [eq]
      exact mem_filter.mpr ⟨hb, .inl rfl⟩
    exact (mem_filter.mp m).2
  intro e
  have e' : r b a := e.imp Eq.symm Adj.symm
  ext c
  simp only [mem_filter]
  exact ⟨fun t => ⟨t.1,tr b hb a ha c t.1 e' t.2⟩,
    fun t => ⟨t.1,tr a ha b hb c t.1 e t.2⟩⟩

/- For every sealed path missing a vertex, its reachable endpoints
    contain three vertices inducing a path. -/
theorem sealed_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Sealed G p n) (ho : ¬On p n u) :
    HasThree G (ends G p n) := by
  by_contra hn
  exact Sealed.no_classes hc hk hs ht hp ho (classes_of_no_three hn)

theorem end_three (hc : G.Connected) (hk : 0 < k) (hs : CutBound G k)
    (ht : TreeBound G k) (hp : Long G w p n) (ho : ¬On p n u) :
    HasThree G (ends G p n) :=
  sealed_three hc hk hs ht (.ofLong hp) ho

end Wow199

end

/- Residual -/
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k : ℕ} {p : ℕ → V} {w u : V}

end Wow199

end

end

-- Source module Conjectures.WrittenOnTheWall.InducedTreeTraceability.MaxLine
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} {G : SimpleGraph V} {p q : ℕ → V} {n i j m k b : ℕ}
  {u v w : V} {s : Finset V}

structure MaxLine (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ) : Prop extends Line G p n where
  root : On p n w
  limit : ∀ {q m}, Line G q m → (∀ x, On p n x → On q m x) → m ≤ n

theorem MaxLine.ofLong (l : Long G w p n) : MaxLine G w p n :=
  ⟨l.toLine,l.root,fun {_ _} h sub => l.longest h (sub _ l.root)⟩

theorem MaxLine.mem (_l : MaxLine G w p n) (h : i ≤ n) : On p n (p i) :=
  ⟨_,h,rfl⟩

theorem MaxLine.again (l : MaxLine G w p n) (a : Line G q n)
    (same : ∀ v, On q n v ↔ On p n v) : MaxLine G w q n :=
  ⟨a,(same w).mpr l.root,fun {_ _} h sub => l.limit h fun x hx => sub x ((same x).mpr hx)⟩

theorem Reach.maxLine (h : Reach G p n q) (l : MaxLine G w p n) : MaxLine G w q n :=
  l.again (h.line l.toLine) (fun _ => h.same)

theorem MaxLine.flip (l : MaxLine G w p n) : MaxLine G w (rev p n) n :=
  (Reach.flip .base).maxLine l

theorem MaxLine.head (l : MaxLine G w p n) (o : ¬On p n v) : ¬G.Adj v (p 0) := by
  intro e
  let q := fun k => if k=0 then v else p (k-1)
  have a : Line G q (n+1) := by
    constructor
    · intro i j hi hj eq
      simp only [q] at eq
      split_ifs at eq
      · omega
      · exact (o ⟨_,by omega,eq.symm⟩).elim
      · exact (o ⟨_,by omega,eq⟩).elim
      · have := l.inj (by omega) (by omega) eq
        omega
    intro i hi
    by_cases h : i=0
    · simpa [q,h] using e
    simp only [q,if_neg h,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using l.adj (i-1) (by omega)
  have over_bound : n+1 ≤ n := by
    apply l.limit a
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i+1,by omega,by simp [q]⟩
  omega

theorem MaxLine.tail (l : MaxLine G w p n) (o : ¬On p n v) : ¬G.Adj v (p n) := by
  simpa [rev] using l.flip.head (mt rev_on.mp o)

theorem MaxLine.prev (l : MaxLine G w p n) (o : ¬On p n u)
    (h : i < n) (e : G.Adj u (p i)) : ¬G.Adj (p 0) (p (i+1)) := by
  intro adj
  apply ((Reach.rotate .base h adj).maxLine l).head (mt (turn_on h).mp o)
  simpa [turn] using e

lemma MaxLine.splice (l : MaxLine G w p n) (a : Line G q m)
    (o : ∀ k, k ≤ m → ¬ On p n (q k))
    (rj : i < j) (jn : j < n)
    (left : G.Adj (q 0) (p i)) (right : G.Adj (q m) (p j))
    (link : G.Adj (p (i+1)) (p (j+1))) : False := by
  let z := i+m+1
  let f := fun k => if k ≤ i then p k else if k ≤ z then q (k-i-1)
    else if k ≤ z+(j-i) then p (j+z+1-k) else p (k-z+i)
  have line : Line G f (z+(n-i)) := by
    constructor
    · intro k t hk ht eq
      simp only [f] at eq
      split_ifs at eq <;> first
        | (have := l.inj (by omega) (by omega) eq; omega)
        | (have := a.inj (by omega) (by omega) eq; omega)
        | exact (o _ (by omega) ⟨_,by omega,eq⟩).elim
        | exact (o _ (by omega) ⟨_,by omega,eq.symm⟩).elim
    intro k hk
    simp only [f]
    split_ifs <;> try omega
    · exact l.adj _ (by omega)
    · rw [show k+1-i-1=0 by omega,show k=i by omega]
      exact left.symm
    · rw [show k+1-i-1=k-i-1+1 by omega]
      exact a.adj _ (by omega)
    · rw [show k-i-1=m by omega,show j+z+1-(k+1)=j by omega]
      exact right
    · rw [show j+z+1-k=j+z+1-(k+1)+1 by omega]
      exact (l.adj _ (by omega)).symm
    · rw [show j+z+1-k=i+1 by omega,show k+1-z+i=j+1 by omega]
      exact link
    rw [show k+1-z+i=k-z+i+1 by omega]
    exact l.adj _ (by omega)
  have rt : ∀ v, On p n v → On f (z+(n-i)) v := by
    rintro v ⟨k,hk,e⟩
    by_cases ki : k ≤ i
    · exact ⟨k,by omega,by simp [f,ki,e]⟩
    have kr : i < k := by omega
    by_cases kj : k ≤ j
    · refine ⟨j+z+1-k,by omega,?_⟩
      simp only [f]
      split_ifs <;> try omega
      rw [show j+z+1-(j+z+1-k)=k by omega,e]
    refine ⟨z+(k-i),by omega,?_⟩
    simp only [f]
    split_ifs <;> try omega
    rw [show z+(k-i)-z+i=k by omega,e]
  have := l.limit line rt
  omega

variable [DecidableEq V]

lemma MaxLine.ahead_size (l : MaxLine G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Ahead p n s).card = s.card := by
  let I := (range n).filter fun k => p k ∈ s
  have eq : I.image p = s := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,m,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp m).2
    intro hz
    obtain ⟨k,hk,rfl⟩ := on z hz
    have lt := lt_of_le_of_ne hk (by rintro rfl; contradiction)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr lt,hz⟩,rfl⟩
  have h : ∀ k ∈ I, k < n := fun k m => mem_range.mp (mem_filter.mp m).1
  have a : (I.image p).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact l.inj (h i hi).le (h j hj).le e)
  have b : (Ahead p n s).card = I.card := card_image_iff.mpr (by
    intro i hi j hj e
    exact Nat.succ.inj (l.inj (h i hi) (h j hj) e))
  rw [eq] at a
  exact b.trans a.symm

lemma MaxLine.plus_size (l : MaxLine G w p n) (on : ∀ x ∈ s, On p n x) (nx : p n ∉ s) :
    (Plus p n s).card = s.card + 1 := by
  rw [Plus,card_insert_of_notMem,l.ahead_size on nx]
  intro m
  obtain ⟨i,h,_,e⟩ := ahead.mp m
  have := l.inj h (by omega) e
  omega

end Wow199

end

-- Source module Conjectures.WrittenOnTheWall.InducedTreeTraceability.Length
section
section
open Wow190 Finset SimpleGraph

namespace Wow199

/- The component of u outside the longest path has at least k distinct
attachment vertices on the path. -/
theorem exterior_data_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R S : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ S.card ∧ (∀ y ∈ S, On p n y) ∧
      (∀ y, y ∈ S ↔ ∃ z ∈ R, G.Adj z y ∧ On p n y) := by
  classical
  let F := univ.filter fun T : Finset V =>
    u ∈ T ∧ (G.induce (T : Set V)).Connected ∧ ∀ z ∈ T, ¬On p n z
  have hstart : {u} ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, one_con G u, ?_⟩
    intro z hz
    rwa [mem_singleton.mp hz]
  obtain ⟨R, hR, hmax⟩ := F.exists_max_image Finset.card ⟨{u}, hstart⟩
  obtain ⟨_, hu, hc, hoff⟩ := mem_filter.mp hR
  -- Every exterior neighbour could be added to R, contradicting maximality.
  have hon (y : V) (hy : y ∈ fringe G R) : On p n y := by
    by_contra h
    have hnew : insert y R ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem hu, add_point hc hy, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hR'
      · exact h
      · exact hoff z hR'
    have hle := hmax _ hnew
    rw [card_insert_of_notMem (mem_fringe.mp hy).1] at hle
    exact Nat.not_succ_le_self _ hle
  -- The initial endpoint has no exterior neighbour, so it survives deletion.
  have h0 : p 0 ∉ R := fun h => hoff _ h ⟨0, Nat.zero_le _, rfl⟩
  have h0' : p 0 ∉ fringe G R := by
    intro h
    obtain ⟨_, z, hz, e⟩ := mem_fringe.mp h
    exact hp.head (hoff z hz) e
  have hcut : IsSeparator G (fringe G R) := by
    refine closed_cut hu h0 (fun h => (mem_fringe.mp h).1 hu) h0' ?_
    intro z hz y e
    by_cases hy : y ∈ R
    · exact .inl hy
    · exact .inr (mem_fringe.mpr ⟨hy, z, hz, e⟩)
  refine ⟨R, fringe G R, hu, hc, hoff, hs _ hcut, hon, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, z, hz, e⟩ := mem_fringe.mp hy
    exact ⟨z, hz, e, hon y hy⟩
  · rintro ⟨z, hz, e, hy⟩
    exact mem_fringe.mpr ⟨fun h => hoff _ h hy, z, hz, e⟩

end Wow199

end

/- Separation -/
section
/- A connected deletion must leave a short bridge between sufficiently
   large anticomplete trees. In the sharp case a common neighbour
   remains after each small deletion. -/
open SimpleGraph Finset WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k : ℕ} {A B C T : Finset V} {u v : V}

theorem bridge_avoiding (hc : (G.induce ((C : Set V)ᶜ)).Connected)
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (ho : Disjoint (A ∪ B) C) (hm : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    ∃ Z : Finset V, Sprout G Z ∧ Disjoint (A ∪ B) Z ∧ Disjoint Z C ∧
      (∀ a ∈ A ∪ B, ∀ b ∈ Z, ∀ c ∈ Z, G.Adj a b → G.Adj a c → b = c) ∧
      (∃ a ∈ A, ∃ b ∈ Z, G.Adj a b) ∧ (∃ a ∈ B, ∃ b ∈ Z, G.Adj a b) := by
  classical
  let U := ((C : Set V)ᶜ)
  let S := (univ : Finset U).filter (fun x => x.val ∈ A)
  let R := (univ : Finset U).filter (fun x => x.val ∈ B)
  have hS (x : U) : x ∈ S ↔ x.val ∈ A := by simp [S]
  have hR (x : U) : x ∈ R ↔ x.val ∈ B := by simp [R]
  have both (x : U) : x ∈ S ∪ R ↔ x.val ∈ A ∪ B := by
    rw [mem_union,mem_union,hS,hR]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  let a' : U := ⟨a, Finset.disjoint_left.mp ho (mem_union_left _ ha)⟩
  let b' : U := ⟨b, Finset.disjoint_left.mp ho (mem_union_right _ hb)⟩
  have ha' : a' ∈ S := (hS _).mpr ha
  have hb' : b' ∈ R := (hR _).mpr hb
  obtain ⟨p⟩ := hc.preconnected a' b'
  have hsep : Disjoint S R := Finset.disjoint_left.mpr
    (fun _ h t => Finset.disjoint_left.mp hd ((hS _).mp h) ((hR _).mp t))
  obtain ⟨Z,hZ,hdis,huniq,⟨x,hx,y,hy,e⟩,⟨z,hz,d,hd',e'⟩⟩ :=
    star_bridge p S R ha' hb' hsep (fun a h b g => hm a.val ((hS _).mp h) b.val ((hR _).mp g))
  refine ⟨_,hZ.lift, ?_, ?_, ?_,
    ⟨x.val,(hS _).mp hx,y.val,mem_image_of_mem _ hy,e⟩,
    ⟨z.val,(hR _).mp hz,d.val,mem_image_of_mem _ hd',e'⟩⟩
  · apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw'
    exact Finset.disjoint_left.mp hdis ((both t).mpr hw) ht
  · apply Finset.disjoint_left.mpr
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    exact t.property
  · intro w hw i hi j hj ei ej
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
    let w' : U := ⟨w,Finset.disjoint_left.mp ho hw⟩
    exact congrArg Subtype.val (huniq w' ((both w').mpr hw) r hr s hs ei ej)

end Wow199

end

/- Springs -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} {G : SimpleGraph V} {n m i j : ℕ} {p q : ℕ → V} {w u : V}

/- Closing the initial segment through j-1 into a cycle lets us break it just after i,
insert the exterior path between i and j, and keep every original vertex. -/
theorem bridge_forbids_predecessor_max (hp : MaxLine G w p n) (hq : Line G q m)
    (ho : ∀ k, k ≤ m → ¬On p n (q k)) (hij : i + 2 ≤ j) (hj : j < n)
    (ei : G.Adj (q 0) (p i)) (ej : G.Adj (q m) (p j)) :
    ¬G.Adj (p 0) (p (j - 1)) := by
  intro e
  let d := j - (i + 1)
  have hd : 0 < d := by unfold d; omega
  have hdi : d + i + 1 = j := by unfold d; omega
  let r := fun k => if k < d then p (i + 1 + k) else if k < j then p (k - d)
    else if k ≤ j + m then q (k - j) else p (k - m - 1)
  have hl : Line G r (n + m + 1) := by
    constructor
    · intro a b ha hb eq
      simp only [r] at eq
      split_ifs at eq <;> first
        | (have := hp.inj (by omega) (by omega) eq; omega)
        | (have := hq.inj (by omega) (by omega) eq; omega)
        | exact (ho _ (by omega) ⟨_, by omega, eq⟩).elim
        | exact (ho _ (by omega) ⟨_, by omega, eq.symm⟩).elim
    intro a ha
    simp only [r]
    split_ifs <;> try omega
    · rw [← Nat.add_assoc]
      exact hp.adj _ (by omega)
    · rw [show i + 1 + a = j - 1 by omega, show a + 1 - d = 0 by omega]
      exact e.symm
    · rw [show a + 1 - d = a - d + 1 by omega]
      exact hp.adj _ (by omega)
    · rw [show a - d = i by omega, show a + 1 - j = 0 by omega]
      exact ei.symm
    · rw [show a + 1 - j = a - j + 1 by omega]
      exact hq.adj _ (by omega)
    · rw [show a - j = m by omega, show a + 1 - m - 1 = j by omega]
      exact ej
    rw [show a + 1 - m - 1 = a - m - 1 + 1 by omega]
    exact hp.adj _ (by omega)
  have hw : ∀ v, On p n v → On r (n + m + 1) v := by
    rintro v ⟨a, ha, he⟩
    by_cases hai : a ≤ i
    · refine ⟨d + a, by omega, ?_⟩
      rw [show r (d + a) = p a by
        simp only [r, if_neg (show ¬d + a < d by omega),
          if_pos (show d + a < j by omega), Nat.add_sub_cancel_left], he]
    by_cases haj : a < j
    · refine ⟨a - (i + 1), by omega, ?_⟩
      simp only [r, if_pos (show a - (i + 1) < d by omega)]
      rw [show i + 1 + (a - (i + 1)) = a by omega, he]
    refine ⟨a + m + 1, by omega, ?_⟩
    simp only [r, if_neg (show ¬a + m + 1 < d by omega),
      if_neg (show ¬a + m + 1 < j by omega),
      if_neg (show ¬a + m + 1 ≤ j + m by omega)]
    rw [show a + m + 1 - m - 1 = a by omega, he]
  have := hp.limit hl hw
  omega

end Wow199

end

/- Two -/
section
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {w u v x : V} {T X : Finset V} {p : ℕ → V}

end Wow199

end

/- Packing -/
section
open SimpleGraph Finset Wow190

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n k : ℕ} {w u v : V} {S A R : Finset V}

end Wow199

end

/- Exterior -/
section
open Wow190 SimpleGraph Finset

namespace Wow199

/- Lift a simple path between two vertices of a connected induced subgraph
to an indexed line in the ambient graph, with every vertex still in R. -/
theorem exterior_line {V : Type} {G : SimpleGraph V} {R : Finset V} {a b : V}
    (hR : (G.induce (R : Set V)).Connected) (ha : a ∈ R) (hb : b ∈ R) :
    ∃ q m, Line G q m ∧ (∀ k, k ≤ m → q k ∈ R) ∧ q 0 = a ∧ q m = b := by
  let x : (R : Set V) := ⟨a, ha⟩
  let y : (R : Set V) := ⟨b, hb⟩
  obtain ⟨r, hr⟩ := hR.exists_isPath x y
  refine ⟨fun k => (r.getVert k).val, r.length, ⟨?_, ?_⟩,
    fun k _ => (r.getVert k).property, ?_, ?_⟩
  · intro i j hi hj e
    exact hr.getVert_injOn hi hj (Subtype.ext e)
  · intro i hi
    exact r.adj_getVert_succ hi
  · exact congrArg Subtype.val r.getVert_zero
  exact congrArg Subtype.val r.getVert_length

/- Two attachments of a connected exterior set cannot be consecutive.
The first endpoint misses the later predecessor, and their successors
are nonadjacent. -/
theorem exterior_pair_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n i j : ℕ} {w : V} {R : Finset V}
    (hp : MaxLine G w p n) (hR : (G.induce (R : Set V)).Connected)
    (hout : ∀ u ∈ R, ¬ On p n u) (hij : i < j) (hj : j ≤ n)
    (hiS : ∃ u ∈ R, G.Adj u (p i)) (hjS : ∃ u ∈ R, G.Adj u (p j)) :
    i + 2 ≤ j ∧ ¬ G.Adj (p 0) (p (j - 1)) ∧ ¬ G.Adj (p (i + 1)) (p (j + 1)) := by
  obtain ⟨a, ha, ea⟩ := hiS
  obtain ⟨b, hb, eb⟩ := hjS
  obtain ⟨q, m, hq, hmem, h0, hm⟩ := exterior_line hR ha hb
  have ho : ∀ k, k ≤ m → ¬ On p n (q k) := fun k hk => hout _ (hmem k hk)
  have ej : G.Adj (q m) (p j) := hm.symm ▸ eb
  have ei : G.Adj (q 0) (p i) := h0.symm ▸ ea
  have hlt : j < n := lt_of_le_of_ne hj (by rintro rfl; exact hp.tail (hout b hb) eb)
  have hnext : ¬ G.Adj (p (i + 1)) (p (j + 1)) := by
    intro link
    exact hp.splice hq ho hij hlt ei ej link
  have hsep : i + 2 ≤ j := by
    by_contra! h
    exact hnext (by rw [show i + 1 = j by omega]; exact hp.adj j hlt)
  exact ⟨hsep, bridge_forbids_predecessor_max hp hq ho hsep hlt ei ej, hnext⟩

theorem exterior_pair {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n i j : ℕ} {w : V} {R : Finset V}
    (hp : Long G w p n) (hR : (G.induce (R : Set V)).Connected)
    (hout : ∀ u ∈ R, ¬ On p n u) (hij : i < j) (hj : j ≤ n)
    (hiS : ∃ u ∈ R, G.Adj u (p i)) (hjS : ∃ u ∈ R, G.Adj u (p j)) :
    i + 2 ≤ j ∧ ¬ G.Adj (p 0) (p (j - 1)) ∧ ¬ G.Adj (p (i + 1)) (p (j + 1)) :=
  exterior_pair_max (MaxLine.ofLong hp) hR hout hij hj hiS hjS

end Wow199

end

/- Length -/
section
open SimpleGraph Finset Wow190

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : ℕ → V} {w u x : V} {n k : ℕ} {A : Finset V}

end Wow199

end

end

-- Source module Conjectures.WrittenOnTheWall.InducedTreeTraceability.Thin
section
section
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} {G : SimpleGraph V} {A B H R S Y : Finset V} {s : V}

def Apart (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

def Hits (G : SimpleGraph V) (s : V) (H : Finset V) : Prop :=
  ∃ v ∈ H, G.Adj s v

structure Piece (G : SimpleGraph V) (Y H : Finset V) : Prop where
  sub : H ⊆ Y
  connected : (G.induce (H : Set V)).Connected
  closed : ∀ x ∈ H, ∀ y ∈ Y, G.Adj x y → y ∈ H

noncomputable def pieces [DecidableEq V] (G : SimpleGraph V) (Y : Finset V) :
    Finset (Finset V) := by
  classical
  exact Y.powerset.filter (Piece G Y)

theorem mem_pieces [DecidableEq V] :
    H ∈ pieces G Y ↔ Piece G Y H := by
  classical
  rw [pieces, mem_filter, mem_powerset]
  exact ⟨And.right,fun h => ⟨h.sub,h⟩⟩

theorem Piece.nonempty (h : Piece G Y H) : H.Nonempty := by
  obtain ⟨v⟩ := h.connected.nonempty
  exact ⟨v.val,v.property⟩

noncomputable def piecesAt (G : SimpleGraph V) (H S : Finset V) : Finset V := by
  classical
  exact S.filter (fun s => Hits G s H)

theorem mem_piecesAt : s ∈ piecesAt G H S ↔ s ∈ S ∧ Hits G s H := by
  classical
  exact mem_filter

noncomputable def capacity [DecidableEq V] (G : SimpleGraph V) (s : V)
    (H : Finset V) : ℕ := by
  classical
  exact (H.powerset.filter (fun U => Sprout G (insert s U))).sup Finset.card

theorem capacity_witness [DecidableEq V] (G : SimpleGraph V) (s : V) (H : Finset V) :
    ∃ A ⊆ H, Sprout G (insert s A) ∧ A.card = capacity G s H := by
  classical
  let F := H.powerset.filter (fun U => Sprout G (insert s U))
  have h0 : F.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), Sprout.start s⟩⟩
  obtain ⟨A,ha,hb⟩ := F.exists_max_image Finset.card h0
  exact ⟨A,mem_powerset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,
    le_antisymm (Finset.le_sup (f := Finset.card) ha) (Finset.sup_le hb)⟩

theorem capacity_ge [DecidableEq V] (hsub : A ⊆ H) (ht : Sprout G (insert s A)) :
    A.card ≤ capacity G s H := by
  classical
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hsub,ht⟩)

end Wow199

end

/- Attach -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {k : ℕ} {Y X S A B T U H : Finset V} {s : V}

theorem glue (hT : Sprout G T) (hU : Sprout G U)
    (ht : s ∈ T) (hu : s ∈ U)
    (hd : ∀ x ∈ T, x ≠ s → x ∉ U)
    (ha : ∀ x ∈ T, x ≠ s → ∀ y ∈ U, y ≠ s → ¬G.Adj x y) :
    Sprout G (U ∪ T) := by
  induction hT with
  | start x =>
    obtain rfl := mem_singleton.mp ht
    rwa [union_singleton,insert_eq_of_mem hu]
  | @grow T _ x y hx hy e only ih =>
    rcases mem_insert.mp ht with rfl | ht
    · have hdis : Disjoint T U :=
        Finset.disjoint_left.mpr (fun v hv => hd v (mem_insert_of_mem hv) (by
          rintro rfl; exact hx hv))
      rw [union_insert, insert_eq_of_mem (mem_union_left T hu)]
      apply join_sprouts ‹Sprout G T› hU hdis hy hu e.symm
      intro v hv w hw ev
      have vs : v ≠ s := by rintro rfl; contradiction
      have ws : w = s := by
        by_contra hn
        exact ha _ (mem_insert_of_mem hv) vs _ hw hn ev
      subst w
      exact ⟨only v hv ev.symm,rfl⟩
    · have ne : x ≠ s := by rintro rfl; contradiction
      have notU := hd x (mem_insert_self _ _) ne
      have huT := ih ht (fun v hv => hd v (mem_insert_of_mem hv))
        (fun v hv => ha v (mem_insert_of_mem hv))
      rw [union_insert]
      refine Sprout.grow huT _ _ (notMem_union.mpr ⟨notU,hx⟩) (mem_union_right _ hy) e ?_
      intro z hz ez
      rcases mem_union.mp hz with hz | hz
      · have hzs : z = s := by
          by_contra hn
          exact ha _ (mem_insert_self _ _) ne _ hz hn ez
        exact only z (hzs.symm ▸ ht) ez
      exact only _ hz ez

theorem joint_sprout (hA : Sprout G (insert s A)) (hB : Sprout G (insert s B))
    (ha : Apart G A B) : Sprout G (insert s (A ∪ B)) := by
  have h := glue hA hB (s := s) (mem_insert_self _ _) (mem_insert_self _ _)
    (fun x hx hn hx' => Finset.disjoint_left.mp ha.1 ((mem_insert.mp hx).resolve_left hn)
      ((mem_insert.mp hx').resolve_left hn))
    (fun x hx hn y hy hn' => ha.2 _ ((mem_insert.mp hx).resolve_left hn)
      _ ((mem_insert.mp hy).resolve_left hn'))
  simpa only [insert_union, union_insert,insert_idem, union_comm B A] using h

/- Sum the actual sizes, choosing a maximizing branch separately in
    each of the pairwise anticomplete sets in F. -/
theorem attach_all (F : Finset (Finset V))
    (hsep : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → Apart G H K)
    (s : V) : ∃ T : Finset V, Sprout G (insert s T) ∧
      T.card = ∑ H ∈ F, capacity G s H ∧ ∀ x ∈ T, ∃ H ∈ F, x ∈ H := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, .start s, by simp, by simp⟩
  | @insert H F hH ih =>
    have mem : ∀ K ∈ F, K ∈ insert H F := fun _ h => mem_insert_of_mem h
    obtain ⟨U,hU,hcard,hsub⟩ := ih (fun A ha B hb => hsep _ (mem A ha) _ (mem B hb))
    obtain ⟨A,ha,hA,hs⟩ := capacity_witness G s H
    have hh : ∀ x ∈ U, ∃ K, x ∈ K ∧ Apart G H K := by
      intro x hx
      obtain ⟨K,hK,hxK⟩ := hsub x hx
      exact ⟨K,hxK,hsep H (mem_insert_self _ _) K (mem K hK)
        (fun e => hH (e.symm ▸ hK))⟩
    have apart : Apart G A U := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro x hx hx'
        obtain ⟨K,hK,h⟩ := hh x hx'
        exact Finset.disjoint_left.mp h.1 (ha hx) hK
      · intro x hx y hy
        obtain ⟨K,hK,h⟩ := hh y hy
        exact h.2 _ (ha hx) _ hK
    refine ⟨A ∪ U,joint_sprout hA hU apart,?_,?_⟩
    · rw [card_union_of_disjoint apart.1, sum_insert hH, hs, hcard]
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨H, mem_insert_self _ _, ha hx⟩
    obtain ⟨K,hK,xK⟩ := hsub x hx
    exact ⟨K, mem K hK, xK⟩

/- A real attachment has one more leaf on the exterior side. -/
theorem row_capacity (ht : TreeBound G k) (F : Finset (Finset V))
    (hsep : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → Apart G H K)
    (hsub : ∀ H ∈ F, H ⊆ Y)
    (ha : Apart G Y X) (hs : s ∉ Y) (hh : Hits G s X) :
    (∑ H ∈ F, capacity G s H) ≤ k := by
  obtain ⟨T,hT,he,hm⟩ := attach_all F hsep s
  obtain ⟨x,hx,e⟩ := hh
  have hty : T ⊆ Y := by
    intro z hz
    obtain ⟨H,hH,hz⟩ := hm z hz
    exact hsub H hH hz
  have st : s ∉ T := fun h => hs (hty h)
  have xout : x ∉ insert s T := fun h => (mem_insert.mp h).elim e.ne.symm
    (fun h' => Finset.disjoint_left.mp ha.1 (hty h') hx)
  have hZ := Sprout.grow hT x s xout (mem_insert_self _ _) e.symm
    (fun z hz ez => (mem_insert.mp hz).resolve_right (fun h => ha.2 _ (hty h) _ hx ez.symm))
  have bound := ht _ hZ.tree
  rw [card_insert_of_notMem xout, card_insert_of_notMem st, he] at bound
  omega

end Wow199

end

/- Partition -/
section
open Finset SimpleGraph WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {Y H K S R I : Finset V} {k : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem piece_subset_of_meet (hH : Piece G Y H) (hK : Piece G Y K)
    {x : V} (hx : x ∈ H) (hx' : x ∈ K) : H ⊆ K := by
  intro y hy
  exact spread hH.connected (fun a : (H : Set V) => a.val ∈ K)
    (fun a b e ha => hK.closed a.val ha b.val (hH.sub b.property) e)
    ⟨x, hx⟩ hx' ⟨y, hy⟩

omit [Fintype V] [DecidableEq V] in
theorem Piece.apart (hH : Piece G Y H) (hK : Piece G Y K) (hne : H ≠ K) :
    Apart G H K := by
  have hd : Disjoint H K := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hne (Subset.antisymm (piece_subset_of_meet hH hK hx hx')
      (piece_subset_of_meet hK hH hx' hx))
  exact ⟨hd, fun x hx y hy e =>
    Finset.disjoint_left.mp hd (hH.closed x hx y (hK.sub hy) e) hy⟩

/- A largest connected subset of Y containing x is closed under adjacency in Y. -/
theorem piece_of_mem {x : V} (hx : x ∈ Y) : ∃ H ∈ pieces G Y, x ∈ H := by
  classical
  let F := Y.powerset.filter fun T : Finset V =>
    x ∈ T ∧ (G.induce (T : Set V)).Connected
  have hstart : {x} ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), mem_singleton_self _, Wow190.one_con G x⟩
  obtain ⟨H, hH, hmax⟩ := F.exists_max_image Finset.card ⟨{x}, hstart⟩
  obtain ⟨hsub, hxH, hc⟩ := mem_filter.mp hH
  have hHY := mem_powerset.mp hsub
  refine ⟨H, mem_pieces.mpr ⟨hHY, hc, ?_⟩, hxH⟩
  intro y hy z hz e
  by_contra ho
  have hnew : insert z H ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hz hHY), mem_insert_of_mem hxH,
      Wow190.add_point hc (Wow190.mem_fringe.mpr ⟨ho, y, hy, e⟩)⟩
  have hle := hmax _ hnew
  rw [card_insert_of_notMem ho] at hle
  exact Nat.not_succ_le_self _ hle

theorem count_pieces (hI : I ⊆ Y) : ∑ H ∈ pieces G Y, (I ∩ H).card = I.card := by
  refine (sum_card_inter (s := I) (B := pieces G Y) (n := 1) ?_).trans (Nat.mul_one _)
  intro x hx
  obtain ⟨H, hH, hxH⟩ := piece_of_mem (G := G) (hI hx)
  apply card_eq_one.mpr
  refine ⟨H, ?_⟩
  ext K
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hK, hxK⟩
    by_contra hne
    exact Finset.disjoint_left.mp
      ((mem_pieces.mp hK).apart (mem_pieces.mp hH) hne).1 hxK hxH
  · rintro rfl
    exact ⟨hH, hxH⟩

omit [DecidableEq V] in
/- The vertices of S meeting H separate it from the nonempty region R. -/
theorem Piece.boundary (hH : Piece G Y H) (hr : R.Nonempty) (ha : Apart G Y R)
    (hs : Disjoint Y S) (hd : Disjoint R S)
    (hu : ∀ x : V, x ∈ Y ∨ x ∈ S ∨ x ∈ R) (hk : CutBound G k) :
    k ≤ (piecesAt G H S).card := by
  obtain ⟨x, hx⟩ := hH.nonempty
  obtain ⟨r, hrR⟩ := hr
  have hrH : r ∉ H := fun h => Finset.disjoint_left.mp ha.1 (hH.sub h) hrR
  have hxS : x ∉ piecesAt G H S := fun h =>
    Finset.disjoint_left.mp hs (hH.sub hx) (mem_piecesAt.mp h).1
  have hrS : r ∉ piecesAt G H S := fun h =>
    Finset.disjoint_left.mp hd hrR (mem_piecesAt.mp h).1
  apply hk
  refine closed_cut hx hrH hxS hrS ?_
  intro a haH b e
  rcases hu b with hb | hb | hb
  · exact .inl (hH.closed a haH b hb e)
  · exact .inr (mem_piecesAt.mpr ⟨hb, a, haH, e.symm⟩)
  · exact (ha.2 a (hH.sub haH) b hb e).elim

end Wow199

end

/- Deficit -/
section
/- Let R be an exterior component, S its neighbours and Y the rest.
   The first vertices of the runs of the path outside S are independent.
   The total branch capacity available in Y at each s is at most k. -/
open SimpleGraph Finset Wow190 WowRadius84
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k n : ℕ} {p : ℕ → V} {w u : V}
  {R S Y H I : Finset V}

structure Sides (G : SimpleGraph V) (R S Y I : Finset V) : Prop where
  exterior : R.Nonempty
  connected : (G.induce (R : Set V)).Connected
  hit : ∀ s ∈ S, Hits G s R
  split : Apart G Y R
  left : Disjoint Y S
  right : Disjoint R S
  cover : ∀ x : V, x ∈ Y ∨ x ∈ S ∨ x ∈ R
  inner : I ⊆ Y
  size : I.card = S.card + 1
  stable : Stable G I

noncomputable def loadAt (G : SimpleGraph V) (S H : Finset V) : ℕ :=
  ∑ s ∈ S, capacity G s H

omit [Fintype V] in
theorem Sides.row (d : Sides G R S Y I) (ht : TreeBound G k)
    {s : V} (hs : s ∈ S) : (∑ H ∈ pieces G Y, capacity G s H) ≤ k :=
  row_capacity ht (pieces G Y)
    (fun _ h _ h' e => (mem_pieces.mp h).apart (mem_pieces.mp h') e)
    (fun _ h => (mem_pieces.mp h).sub) d.split
    (fun h => Finset.disjoint_left.mp d.left h hs) (d.hit s hs)

omit [Fintype V] in
theorem Sides.total (d : Sides G R S Y I) (ht : TreeBound G k) :
    ∑ H ∈ pieces G Y, loadAt G S H ≤ S.card * k := by
  unfold loadAt
  rw [sum_comm]
  calc
    _ ≤ ∑ _s ∈ S, k := sum_le_sum (fun _ hs => d.row ht hs)
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

theorem Sides.deficit (d : Sides G R S Y I) (hk : 0 < k) (ht : TreeBound G k) :
    ∃ H ∈ pieces G Y, loadAt G S H < (I ∩ H).card * k := by
  by_contra! h
  have hsum := (sum_le_sum h).trans (d.total ht)
  rw [← sum_mul, count_pieces d.inner, d.size, Nat.add_mul, Nat.one_mul] at hsum
  omega

theorem Sides.small_row (d : Sides G R S Y I) (hs : CutBound G k)
    (hh : Piece G Y H) (hdef : loadAt G S H < (I ∩ H).card * k) :
    ∃ s ∈ S, Hits G s H ∧ capacity G s H < (I ∩ H).card := by
  by_contra! h
  have hlo := hh.boundary d.exterior d.split d.left d.right d.cover hs
  have hsub : piecesAt G H S ⊆ S := fun _ e => (mem_piecesAt.mp e).1
  have hlow : ∀ s ∈ piecesAt G H S, (I ∩ H).card ≤ capacity G s H := by
    intro s hs'
    exact h _ (mem_piecesAt.mp hs').1 (mem_piecesAt.mp hs').2
  apply hdef.not_ge
  calc
    _ = k * (I ∩ H).card := Nat.mul_comm _ _
    _ ≤ (piecesAt G H S).card * (I ∩ H).card := Nat.mul_le_mul_right _ hlo
    _ = ∑ _s ∈ piecesAt G H S, (I ∩ H).card := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ s ∈ piecesAt G H S, capacity G s H := sum_le_sum hlow
    _ ≤ loadAt G S H := sum_le_sum_of_subset hsub

end Wow199

end

/- Capacity -/
section
open SimpleGraph Finset WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {H T : Finset V} {s : V}

omit [Fintype V] in
/- A connector from s can retain all its vertices and at least half
the vertices of any tree with unique contacts to the connector. -/
theorem connector_capacity {Z : Finset V}
    (hsub : T ⊆ H) (ht : Sprout G T) (hz : Z ⊆ H) (hZ : Sprout G (insert s Z))
    (hd : Disjoint T (insert s Z))
    (hu : ∀ a ∈ T, ∀ b ∈ insert s Z, ∀ c ∈ insert s Z, G.Adj a b → G.Adj a c → b = c)
    (hsee : ∃ a ∈ T, ∃ b ∈ insert s Z, G.Adj a b) :
    T.card + 2 * Z.card ≤ 2 * capacity G s H := by
  obtain ⟨R, hr, hhalf, hR⟩ := keep_half ht hZ hd hu hsee
  rw [insert_union] at hR
  have hcap := capacity_ge (union_subset hz (hr.trans hsub)) hR
  have hZR : Disjoint Z R := (disjoint_insert_right.mp hd).2.symm.mono_right hr
  rw [card_union_of_disjoint hZR] at hcap
  omega

/- If s misses the tree, at least one internal bridge vertex also
contributes to the capacity. -/
theorem missed_capacity (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (hsub : T ⊆ H) (ht : Sprout G T)
    (hm : ¬ Hits G s T) :
    T.card + 2 ≤ 2 * capacity G s H := by
  let C := (insert s H)ᶜ
  have hcon : (G.induce ((C : Set V)ᶜ)).Connected := by
    obtain ⟨u, hu, e⟩ := hh
    have hc' := connected_induce_union (Sprout.start (G := G) s).connected.preconnected
      hc.preconnected (show s ∈ (({s} : Finset V) : Set V) from mem_singleton_self _)
      (show u ∈ (H : Set V) from hu) e
    rw [← Finset.coe_union, singleton_union] at hc'
    have hcSet : (C : Set V)ᶜ = ((insert s H : Finset V) : Set V) := by
      ext v
      change v ∉ ((insert s H)ᶜ : Finset V) ↔ v ∈ insert s H
      rw [mem_compl, not_not]
    rw [hcSet]
    exact hc'
  have hsT : s ∉ T := fun h => hs (hsub h)
  have hd : Disjoint T {s} := disjoint_singleton_right.mpr hsT
  have ho : Disjoint (T ∪ {s}) C := by
    apply Finset.disjoint_left.mpr
    intro a ha h
    apply mem_compl.mp h
    rcases mem_union.mp ha with h' | h'
    · exact mem_insert_of_mem (hsub h')
    · exact mem_insert.mpr (.inl (mem_singleton.mp h'))
  have hanti : ∀ a ∈ T, ∀ b ∈ ({s} : Finset V), ¬ G.Adj a b :=
    fun a ha b hb e => hm ⟨a, ha, (mem_singleton.mp hb) ▸ e.symm⟩
  obtain ⟨Z, hZ, hdZ, hdis, hn, ⟨a, ha, b, hb, e⟩, ⟨v, hv, w, hw, e'⟩⟩ :=
    bridge_avoiding hcon ht.inhabited (singleton_nonempty s) hd ho hanti
  have hsu : s ∈ T ∪ ({s} : Finset V) := mem_union_right _ (mem_singleton_self _)
  have hsZ : s ∉ Z := disjoint_left.mp hdZ hsu
  have hz : Z ⊆ H := by
    intro u hu
    have hu' : u ∈ insert s H := by
      by_contra h
      exact disjoint_left.mp hdis hu (mem_compl.mpr h)
    exact (mem_insert.mp hu').resolve_left (fun h => hsZ (h ▸ hu))
  have es : G.Adj s w := (mem_singleton.mp hv) ▸ e'
  have hbase := Sprout.grow hZ s w hsZ hw es (fun u hu eu => hn s hsu u hu w hw eu es)
  have hdt : Disjoint T (insert s Z) :=
    disjoint_insert_right.mpr ⟨hsT, hdZ.mono_left subset_union_left⟩
  have only : ∀ t ∈ T, ∀ i ∈ insert s Z, G.Adj t i → i ∈ Z :=
    fun t h i h' e => (mem_insert.mp h').resolve_left (fun he => hm ⟨t, h, he ▸ e.symm⟩)
  have hcap := connector_capacity hsub ht hz hbase hdt
    (fun t h i hi j hj ei ej => hn t (mem_union_left _ h)
      i (only t h i hi ei) j (only t h j hj ej) ei ej)
    ⟨a, ha, b, mem_insert_of_mem hb, e⟩
  have hp := card_pos.mpr hZ.inhabited
  omega

theorem half_capacity (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (hsub : T ⊆ H) (ht : Sprout G T) :
    T.card ≤ 2 * capacity G s H := by
  by_cases hm : Hits G s T
  · obtain ⟨a, ha, e⟩ := hm
    have hd : Disjoint T {s} := disjoint_singleton_right.mpr (fun h => hs (hsub h))
    have hcap := connector_capacity hsub ht (empty_subset H) (Sprout.start s) hd
      (fun _ _ _ h _ h' _ _ => (mem_singleton.mp h).trans (mem_singleton.mp h').symm)
      ⟨a, ha, s, mem_singleton_self _, e.symm⟩
    simpa using hcap
  · have := missed_capacity hc hs hh hsub ht hm
    omega

/- The intrinsic distance between vertices of a piece is bounded by the
capacity available from any exterior vertex touching that piece. -/
theorem capacity_dist (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (x y : (H : Set V)) :
    (G.induce (H : Set V)).dist x y + 1 ≤ 2 * capacity G s H := by
  obtain ⟨U, hU, hcard⟩ := WowRadius84.segment hc x y
  have hsub : U.image Subtype.val ⊆ H := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact u.property
  have h := half_capacity hc hs hh hsub hU.lift
  rwa [card_image_of_injective _ Subtype.val_injective, hcard] at h

theorem two_capacity {x y : V} (hc : (G.induce (H : Set V)).Connected)
    (hs : s ∉ H) (hh : Hits G s H) (hx : x ∈ H) (hy : y ∈ H)
    (hne : x ≠ y) (he : ¬ G.Adj x y) :
    2 ≤ capacity G s H := by
  let a : (H : Set V) := ⟨x, hx⟩
  let b : (H : Set V) := ⟨y, hy⟩
  have hn : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have hpos := hc.pos_dist_of_ne hn
  have hnot : (G.induce (H : Set V)).dist a b ≠ 1 :=
    fun h => he ((dist_eq_one_iff_adj (G := G.induce (H : Set V)) (u := a) (v := b)).mp h)
  have h := capacity_dist hc hs hh a b
  omega

/- Capacity at most one forces the whole piece into the neighborhood
of its attachment vertex. -/
end Wow199

end

/- Leaders -/
section
open SimpleGraph Finset Wow190

namespace Wow199

/- Extend a connected subset to a whole component of the ambient set. -/
theorem piece_over_connected {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C D : Finset V} (hC : (G.induce (C : Set V)).Connected) (hsub : C ⊆ D) :
    ∃ R, C ⊆ R ∧ Piece G D R := by
  classical
  let F := D.powerset.filter (fun T => C ⊆ T ∧ (G.induce (T : Set V)).Connected)
  have hmem : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hsub, Subset.rfl, hC⟩
  obtain ⟨R, hR, hmax⟩ := F.exists_max_image Finset.card ⟨C, hmem⟩
  obtain ⟨hm, hCR, hc⟩ := mem_filter.mp hR
  have hRD := mem_powerset.mp hm
  refine ⟨R, hCR, hRD, hc, ?_⟩
  intro x hx y hy e
  by_contra h
  have hnew : insert y R ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hy hRD), hCR.trans (subset_insert _ _),
      Wow190.join hc hx e.symm⟩
  have hle := hmax _ hnew
  rw [card_insert_of_notMem h] at hle
  exact Nat.not_succ_le_self _ hle

/- Completing the exterior connected set preserves all its path attachments.
Its entire boundary now lies on the path. -/
theorem exterior_fringe_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ (fringe G R).card ∧
      (∀ s ∈ fringe G R, On p n s) := by
  classical
  obtain ⟨C, T, hu, hc, hoff, hk, hon, hm⟩ := exterior_data_max hp ho hs
  let D := univ.filter (fun x => ¬On p n x)
  have hsub : C ⊆ D := fun x h => mem_filter.mpr ⟨mem_univ _, hoff x h⟩
  obtain ⟨R, hCR, hR⟩ := piece_over_connected hc hsub
  have hout : ∀ z ∈ R, ¬On p n z := fun _ h => (mem_filter.mp (hR.sub h)).2
  refine ⟨R, hCR hu, hR.connected, hout, hk.trans (card_le_card ?_), ?_⟩
  · intro y hy
    obtain ⟨x, hx, e, _⟩ := (hm y).mp hy
    exact mem_fringe.mpr ⟨fun h => hout _ h (hon y hy), x, hCR hx, e⟩
  intro y hy
  obtain ⟨h, x, hx, e⟩ := mem_fringe.mp hy
  by_contra hmiss
  exact h (hR.closed x hx y (mem_filter.mpr ⟨mem_univ _, hmiss⟩) e)

theorem exterior_fringe {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : Long G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ (fringe G R).card ∧
      (∀ s ∈ fringe G R, On p n s) :=
  exterior_fringe_max (MaxLine.ofLong hp) ho hs

/- The first vertex and all attachment successors form a stable set of
size one more than the separator, on its side opposite the exterior component. -/
theorem leaders_max {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : ℕ → V} {n k : ℕ} {w u : V} (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hs : CutBound G k) :
    ∃ R S Y I : Finset V, u ∈ R ∧ (G.induce (R : Set V)).Connected ∧
      (∀ z ∈ R, ¬On p n z) ∧ k ≤ S.card ∧ (∀ s ∈ S, On p n s) ∧
      (∀ s ∈ S, Hits G s R) ∧ Apart G Y R ∧ Disjoint Y S ∧ Disjoint R S ∧
      (∀ x : V, x ∈ Y ∨ x ∈ S ∨ x ∈ R) ∧ I ⊆ Y ∧ I.card = S.card + 1 ∧
      Stable G I ∧ I = Wow190.Plus p n S := by
  obtain ⟨R, hu, hR, hout, hk, hon⟩ := exterior_fringe_max hp ho hs
  let S := fringe G R
  let Y := univ \ (S ∪ R)
  let I := Plus p n S
  have hattach : ∀ y ∈ S, ∃ z ∈ R, G.Adj z y := fun _ h => (mem_fringe.mp h).2
  have h0 : p 0 ∉ S := by
    intro h
    obtain ⟨z, hz, e⟩ := hattach _ h
    exact hp.head (hout _ hz) e
  have hn : p n ∉ S := by
    intro h
    obtain ⟨z, hz, e⟩ := hattach _ h
    exact hp.tail (hout _ hz) e
  have hI : ∀ x ∈ I, On p n x ∧ x ∉ S ∧ ¬G.Adj (p 0) x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ⟨hp.mem (Nat.zero_le n), h0, fun e => e.ne rfl⟩
    obtain ⟨i, hi, hiS, rfl⟩ := ahead.mp h
    obtain ⟨z, hz, e⟩ := hattach _ hiS
    refine ⟨hp.mem hi, ?_, hp.prev (hout z hz) hi e⟩
    intro hnext
    have := (exterior_pair_max hp hR hout (Nat.lt_succ_self i) hi
      (hattach _ hiS) (hattach _ hnext)).1
    omega
  have hY : ∀ x, x ∈ Y ↔ x ∉ S ∧ x ∉ R := by
    intro x
    simp [Y]
  refine ⟨R, S, Y, I, hu, hR, hout, hk, hon, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_,
    hp.plus_size hon hn, ?_, rfl⟩
  · intro s h
    obtain ⟨z, hz, e⟩ := hattach s h
    exact ⟨z, hz, e.symm⟩
  · exact Finset.disjoint_left.mpr fun _ h => ((hY _).mp h).2
  · intro a ha b hb e
    obtain ⟨hS, hR'⟩ := (hY a).mp ha
    exact hS (mem_fringe.mpr ⟨hR', b, hb, e.symm⟩)
  · exact Finset.disjoint_left.mpr fun _ h => ((hY _).mp h).1
  · exact Finset.disjoint_left.mpr fun _ h h' => (mem_fringe.mp h').1 h
  · intro x
    by_cases h : x ∈ S ∨ x ∈ R
    · exact .inr h
    exact .inl ((hY x).mpr (not_or.mp h))
  · intro x hx
    exact (hY x).mpr ⟨(hI x hx).2.1, fun h => hout x h (hI x hx).1⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hx'
  · exact (hI _ hy).2.2 e
  rcases mem_insert.mp hy with rfl | hy'
  · exact (hI _ hx).2.2 e.symm
  obtain ⟨i, hi, hiS, rfl⟩ := ahead.mp hx'
  obtain ⟨j, hj, hjS, rfl⟩ := ahead.mp hy'
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (exterior_pair_max hp hR hout hij hj.le (hattach _ hiS) (hattach _ hjS)).2.2 e
  · exact e.ne rfl
  exact (exterior_pair_max hp hR hout hji hi.le (hattach _ hjS) (hattach _ hiS)).2.2 e.symm

end Wow199

end

/- SproutAll -/
section
open SimpleGraph Finset WowRadius84

namespace Wow199

/- In a tree, an outside vertex cannot have two neighbours in a connected set. -/
end Wow199

end

/- Thin -/
section
open SimpleGraph Finset Wow190 WowRadius84

namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {w u : V} {n k : ℕ} {R S Y H I : Finset V}

structure Thin (G : SimpleGraph V) (k : ℕ) (S Y I H : Finset V) : Prop where
  part : Piece G Y H
  deficit : loadAt G S H < (I ∩ H).card * k
  multiple : 3 ≤ (I ∩ H).card
  upper : ∀ T ⊆ H, Sprout G T → T.card + 2 ≤ 2 * (I ∩ H).card
  distance : ∀ x y : (H : Set V),
    (G.induce (H : Set V)).dist x y + 3 ≤ 2 * (I ∩ H).card
  boundary : k ≤ (piecesAt G H S).card
  sparse : ∃ s ∈ S, Hits G s H ∧ capacity G s H < (I ∩ H).card

theorem Sides.find_thin (d : Sides G R S Y I) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ H, Thin G k S Y I H := by
  obtain ⟨H,hH,hdef⟩ := d.deficit hk ht
  have h := mem_pieces.mp hH
  obtain ⟨s,hs',hh,hsmall⟩ := d.small_row hs h hdef
  have hout : s ∉ H := fun hm => Finset.disjoint_left.mp d.left (h.sub hm) hs'
  have two : 2 ≤ (I ∩ H).card := by
    obtain ⟨v,hv⟩ := h.nonempty
    have hu := half_capacity h.connected hout hh (singleton_subset_iff.mpr hv) (.start _)
    rw [card_singleton] at hu
    omega
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp two
  obtain ⟨xi,xh⟩ := mem_inter.mp hx
  obtain ⟨yi,yh⟩ := mem_inter.mp hy
  have ht2 := two_capacity h.connected hout hh xh yh hn (d.stable _ xi _ yi)
  refine ⟨H,h,hdef,by omega,?_,?_,h.boundary d.exterior d.split d.left d.right d.cover hs,
    s,hs',hh,hsmall⟩
  · intro T hsub hT
    have := half_capacity h.connected hout hh hsub hT
    omega
  · intro a b
    have := capacity_dist h.connected hout hh a b
    omega

/- R is a component missed by the path and S its attachment vertices.
    The set I consists of the first point and each immediate successor
    of an attachment, so its intersections count path runs. -/
structure Configuration (G : SimpleGraph V) (p : ℕ → V) (n k : ℕ) (u : V)
    (R S Y I H : Finset V) : Prop extends Sides G R S Y I where
  outside : u ∈ R
  missed : ∀ z ∈ R, ¬On p n z
  wide : k ≤ S.card
  onPath : ∀ s ∈ S, On p n s
  indices : I = Plus p n S
  thin : Thin G k S Y I H

theorem necessary_piece_max (hp : MaxLine G w p n) (ho : ¬On p n u)
    (hk : 0 < k) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ R S Y I H, Configuration G p n k u R S Y I H := by
  obtain ⟨R,S,Y,I,hu,hR,hoff,hw,hsP,hh,ha,hd,he,hcov,hI,hcard,hi,eq⟩ := leaders_max hp ho hs
  have d : Sides G R S Y I := ⟨⟨_,hu⟩,hR,hh,ha,hd,he,hcov,hI,hcard,hi⟩
  obtain ⟨H,hH⟩ := d.find_thin hk hs ht
  exact ⟨R,S,Y,I,H,d,hu,hoff,hw,hsP,eq,hH⟩

theorem necessary_piece (hp : Long G w p n) (ho : ¬On p n u)
    (hk : 0 < k) (hs : CutBound G k) (ht : TreeBound G k) :
    ∃ R S Y I H, Configuration G p n k u R S Y I H :=
  necessary_piece_max (MaxLine.ofLong hp) ho hk hs ht

end Wow199

end

/- ExtraTips -/
section
/- If the independent set of first vertices of runs is maximum on the path
   outside S, it dominates there. The same holds in every rotated ordering,
   in either direction. -/

open SimpleGraph Finset Wow190
namespace Wow199.Extra

variable {V : Type} {G : SimpleGraph V}
  {p q : ℕ → V} {n i j : ℕ} {w x : V} {R S : Finset V}

structure Frame (G : SimpleGraph V) (w : V) (p : ℕ → V) (n : ℕ)
    (R S : Finset V) : Prop where
  path : Long G w p n
  connected : (G.induce (R : Set V)).Connected
  missed : ∀ z ∈ R, ¬On p n z
  hit : ∀ s ∈ S, Hits G s R
  onPath : ∀ s ∈ S, On p n s
  bound : ∀ A : Finset V, (∀ x ∈ A, On p n x ∧ x ∉ S) → Stable G A → A.card ≤ S.card + 1

namespace Frame

theorem reorder (d : Frame G w p n R S) (h : Reach G p n q) : Frame G w q n R S :=
  ⟨h.long d.path, d.connected, fun z hz => mt h.same.mp (d.missed z hz), d.hit,
    fun s hs => h.same.mpr (d.onPath s hs),
    fun A ha => d.bound A (fun x hx => ⟨h.same.mp (ha x hx).1, (ha x hx).2⟩)⟩

theorem flip (d : Frame G w p n R S) : Frame G w (rev p n) n R S :=
  d.reorder (.flip .base)

theorem rotate (d : Frame G w p n R S) (hj : j ≤ n) (e : G.Adj (p 0) (p j)) :
    Frame G w (turn p j) n R S := d.reorder (.rotate .base hj e)

theorem attach (d : Frame G w p n R S) (hx : x ∈ S) : ∃ z ∈ R, G.Adj z x := by
  obtain ⟨z,hz,e⟩ := d.hit x hx
  exact ⟨z,hz,e.symm⟩

theorem first (d : Frame G w p n R S) : p 0 ∉ S := by
  intro h
  obtain ⟨z,hz,e⟩ := d.attach h
  exact d.path.head (d.missed _ hz) e

theorem last (d : Frame G w p n R S) : p n ∉ S := by
  simpa only [rev, Nat.sub_zero] using d.flip.first

theorem miss_next (d : Frame G w p n R S) (hi : i < n) (hs : p i ∈ S) :
    ¬G.Adj (p 0) (p (i+1)) := by
  obtain ⟨z,hz,e⟩ := d.attach hs
  exact d.path.prev (d.missed _ hz) hi e

variable [Fintype V] [DecidableEq V]

theorem pair (d : Frame G w p n R S) (hij : i < j) (hj : j ≤ n)
    (ha : p i ∈ S) (hb : p j ∈ S) :
    i + 2 ≤ j ∧ ¬G.Adj (p 0) (p (j-1)) ∧ ¬G.Adj (p (i+1)) (p (j+1)) :=
  exterior_pair d.path d.connected d.missed hij hj (d.attach ha) (d.attach hb)

theorem start_in (d : Frame G w p n R S) (h : x ∈ Plus p n S) : On p n x ∧ x ∉ S := by
  rcases mem_insert.mp h with rfl | h
  · exact ⟨d.path.mem (Nat.zero_le _), d.first⟩
  obtain ⟨i,hi,hs,rfl⟩ := ahead.mp h
  refine ⟨d.path.mem hi, fun ht => ?_⟩
  have := (d.pair (Nat.lt_succ_self i) hi hs ht).1
  omega

theorem starts (d : Frame G w p n R S) : Stable G (Plus p n S) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | h
  · rcases mem_insert.mp hy with rfl | h
    · exact e.ne rfl
    obtain ⟨i,hi,hs,rfl⟩ := ahead.mp h
    exact d.miss_next hi hs e
  obtain ⟨i,hi,ha,rfl⟩ := ahead.mp h
  rcases mem_insert.mp hy with rfl | h
  · exact d.miss_next hi ha e.symm
  obtain ⟨j,hj,hb,rfl⟩ := ahead.mp h
  rcases lt_trichotomy i j with h | rfl | h
  · exact (d.pair h hj.le ha hb).2.2 e
  · exact e.ne rfl
  exact (d.pair h hi.le hb ha).2.2 e.symm

theorem dominate (d : Frame G w p n R S) (hx : On p n x) (hs : x ∉ S) :
    ∃ y ∈ Plus p n S, x = y ∨ G.Adj x y := by
  by_contra! h
  have hnot : x ∉ Plus p n S := fun hx => (h x hx).1 rfl
  have hbound := d.bound (insert x (Plus p n S))
    (fun z hz => (mem_insert.mp hz).elim (fun e => e.symm ▸ And.intro hx hs)
      (fun h' => d.start_in h')) (by
      intro z hz v hv e
      rcases mem_insert.mp hz with rfl | hz'
      · rcases mem_insert.mp hv with rfl | hv'
        · exact e.ne rfl
        exact (h _ hv').2 e
      rcases mem_insert.mp hv with rfl | hv'
      · exact (h _ hz').2 e.symm
      exact d.starts z hz' v hv' e)
  rw [card_insert_of_notMem hnot, d.path.plus_size d.onPath d.last] at hbound
  omega

/- If the head sees a vertex outside S after an attachment, turn there.
    The new final vertices of runs are the old starts after earlier
    attachments, the old ends before later attachments, and the old tail.
    None can dominate the old head. -/
theorem before (d : Frame G w p n R S) (hj : j ≤ n)
    (hs : p j ∉ S) (e : G.Adj (p 0) (p j)) : ∀ i, i ≤ j → p i ∉ S := by
  intro i hij ha
  have hlt : i < j := lt_of_le_of_ne hij (fun h => hs (h ▸ ha))
  obtain ⟨y,hy,he⟩ := (d.rotate hj e).flip.dominate
    (rev_on.mpr ((turn_on hj).mpr (d.path.mem (Nat.zero_le _)))) d.first
  rcases minus.mp hy with rfl | ⟨k,hk,hb,rfl⟩
  · rw [turn, if_neg (Nat.not_lt.mpr hj)] at he
    obtain ⟨z,hz,ez⟩ := d.attach ha
    exact he.elim (d.path.ne (Nat.zero_le _) le_rfl (by omega))
      (d.path.ends (d.missed z hz) ⟨i, hij.trans hj, ez⟩)
  have hne : k+1 ≠ j := by
    intro h
    rw [h, turn, if_neg (lt_irrefl _)] at hb
    exact hs hb
  rcases lt_or_gt_of_ne hne with h | h
  · rw [turn, if_pos h] at hb
    rw [turn, if_pos (by omega), show j-1-k = j-1-(k+1)+1 by omega] at he
    exact he.elim (d.path.ne (Nat.zero_le _) (by omega) (by omega))
      (d.miss_next (by omega) hb)
  rw [turn, if_neg (by omega)] at hb he
  exact he.elim (d.path.ne (Nat.zero_le _) hk.le (by omega))
    (d.pair (by omega) hk ha hb).2.1

end Frame
end Wow199.Extra

end

/- Extra -/
section
open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p : ℕ → V} {n k i j : ℕ} {w u : V} {R S Y I H : Finset V}

namespace Extra.Frame

/- Turning inside the initial run exposes the predecessor of a neighbour
    of the head. It misses all the other starts, so the head must see it. -/
theorem step (d : Frame G w p n R S) (hi : 0 < i) (hn : i+1 ≤ n)
    (hf : ∀ a, a ≤ i+1 → p a ∉ S) (e : G.Adj (p 0) (p (i+1))) :
    G.Adj (p 0) (p i) := by
  obtain ⟨x,hx,he⟩ := d.dominate (d.path.mem (Nat.le_of_succ_le hn)) (hf i (Nat.le_succ i))
  rcases mem_insert.mp hx with rfl | h
  · exact (he.resolve_left (d.path.ne (by omega) (Nat.zero_le _) hi.ne')).symm
  obtain ⟨a,ha,hs,rfl⟩ := ahead.mp h
  have ht : i+1 < a := lt_of_not_ge (fun h => hf a h hs)
  have hs' : turn p (i+1) a ∈ S := by rwa [turn, if_neg (by omega)]
  have hno := (d.rotate hn e).miss_next ha hs'
  rw [turn, if_pos (Nat.zero_lt_succ i), Nat.add_sub_cancel, Nat.sub_zero,
    turn, if_neg (by omega)] at hno
  exact (he.elim (d.path.ne (by omega) ha (by omega)) hno).elim

/- The final vertices of runs dominate the head. Its contact must be
    the end of the first run, and this forces all earlier contacts. -/
theorem head_adj (d : Frame G w p n R S) (hj : 0 < j) (hn : j ≤ n)
    (hf : ∀ a, a ≤ j → p a ∉ S) : G.Adj (p 0) (p j) := by
  obtain ⟨x,hx,he⟩ := d.flip.dominate (rev_on.mpr (d.path.mem (Nat.zero_le _))) d.first
  obtain ⟨t,hjt,ht,rfl⟩ : ∃ t, j ≤ t ∧ t ≤ n ∧ p t = x := by
    rcases minus.mp hx with h | ⟨a,ha,hs,he'⟩
    · exact ⟨n,hn,le_rfl,h.symm⟩
    exact ⟨a,le_of_not_gt (fun h => hf (a+1) h hs),ha.le,he'⟩
  have et := he.resolve_left (d.path.ne (Nat.zero_le _) ht (by omega))
  have free := d.before ht (d.flip.start_in hx).2 et
  clear he hx
  induction t, hjt using Nat.le_induction with
  | base => exact et
  | succ t h ih =>
    exact ih (by omega) (d.step (by omega) ht free et)
      (fun a ha => free a (by omega))

/- Any pair in the first run can be read as a head and a later vertex
    of that same run by turning just after the first of the pair. -/
theorem first_clique (d : Frame G w p n R S) (hij : i < j) (hn : j ≤ n)
    (hf : ∀ a, a ≤ j → p a ∉ S) : G.Adj (p i) (p j) := by
  have e := d.head_adj (Nat.zero_lt_succ i) (Nat.le_trans hij hn)
    (fun a ha => hf a (ha.trans hij))
  have free : ∀ a, a ≤ j → turn p (i+1) a ∉ S := by
    intro a ha
    unfold turn
    split <;> exact hf _ (by omega)
  have e' := (d.rotate (Nat.le_trans hij hn) e).head_adj (by omega) hn free
  rwa [turn, if_pos (Nat.zero_lt_succ i), Nat.succ_sub_one, Nat.sub_zero,
    turn, if_neg (by omega)] at e'

theorem no_three (d : Frame G w p n R S) : ¬HasThree G (ends G p n) := by
  have off : ∀ x ∈ ends G p n, x ∉ S := by
    intro x hx hs
    obtain ⟨z,hz,e⟩ := d.attach hs
    exact end_avoids d.path (d.missed _ hz) hx e
  rintro ⟨x,hx,y,hy,z,hz,ex,ez,hne,hno⟩
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hy
  obtain ⟨i,hi,rfl⟩ := hq.same.mpr (end_on hx)
  obtain ⟨j,hj,rfl⟩ := hq.same.mpr (end_on hz)
  have dq := d.reorder hq
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (congrArg q h)) with h | h
  · exact hno (dq.first_clique h hj (dq.before hj (off _ hz) ez))
  exact hno (dq.first_clique h hi (dq.before hi (off _ hx) ex.symm)).symm

end Extra.Frame

/- An induced three-vertex path among reachable endpoints supplies an extra
    independent vertex beyond the usual one per run. Only the connected
    exterior set and its specified attachments are needed. -/
theorem extra_independent (hp : Long G w p n) (hR : (G.induce (R : Set V)).Connected)
    (ho : ∀ z ∈ R, ¬On p n z) (hh : ∀ s ∈ S, Hits G s R) (hon : ∀ s ∈ S, On p n s)
    (h3 : HasThree G (ends G p n)) :
    ∃ A : Finset V, A ⊆ block p 0 n \ S ∧ Stable G A ∧ S.card + 2 ≤ A.card := by
  by_contra! h
  refine Extra.Frame.no_three (R := R) (S := S) (w := w) ⟨hp,hR,ho,hh,hon,?_⟩ h3
  intro A ha hi
  have hsub : A ⊆ block p 0 n \ S := by
    intro x hx
    obtain ⟨⟨a,hb,rfl⟩,hs⟩ := ha x hx
    exact mem_sdiff.mpr ⟨block_mem (Nat.zero_le _) hb,hs⟩
  have := h A hsub hi
  omega

theorem Configuration.extra_independent (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (h3 : HasThree G (ends G p n)) :
    ∃ A : Finset V, A ⊆ block p 0 n \ S ∧ Stable G A ∧ S.card + 2 ≤ A.card :=
  Wow199.extra_independent hp d.connected d.missed d.hit d.onPath h3

theorem Configuration.extra_with (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (h3 : HasThree G (ends G p n))
    {J : Finset V} (hj : J ⊆ R) (hi : Stable G J) :
    ∃ B : Finset V, J ⊆ B ∧ Stable G B ∧ S.card + 2 + J.card ≤ B.card := by
  obtain ⟨A,ha,hA,hs⟩ := d.extra_independent hp h3
  have sub : A ⊆ Y := by
    intro x hx
    obtain ⟨hon,hout⟩ := mem_sdiff.mp (ha hx)
    rcases d.cover x with h | h | h
    · exact h
    · exact (hout h).elim
    exact (d.missed x h (block_on le_rfl hon)).elim
  have hd := (d.split.1.mono_left sub).mono_right hj
  refine ⟨A ∪ J, subset_union_right, ?_, ?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with hx' | hx' <;> rcases mem_union.mp hy with hy' | hy'
    · exact hA x hx' y hy' e
    · exact d.split.2 x (sub hx') y (hj hy') e
    · exact d.split.2 y (sub hy') x (hj hx') e.symm
    exact hi x hx' y hy' e
  rw [card_union_of_disjoint hd]
  exact Nat.add_le_add_right hs _

theorem Configuration.extra_global (d : Configuration G p n k u R S Y I H)
    (hp : Long G w p n) (h3 : HasThree G (ends G p n)) :
    ∃ B : Finset V, Stable G B ∧ k + 3 ≤ B.card := by
  have h : Stable G {u} := by
    intro x hx y hy e
    exact e.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  obtain ⟨B,_,hi,hb⟩ := d.extra_with hp h3 (singleton_subset_iff.mpr d.outside) h
  rw [card_singleton] at hb
  exact ⟨B,hi,by have := d.wide; omega⟩

end Wow199

end

/- RowDistance -/
section
/- Compare two attachment rows by extending a tree containing both centres.
   In a maximum tree rooted at x, a vertex adjacent to y changes colour
   from its parent. Other vertices inherit the colour of their parent.
   One colour attaches to y alone and the other extends the given tree. -/

open SimpleGraph Finset WowRadius84

namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {x y : V} {A B H R S Y I : Finset V} {k : ℕ}

end Wow199

end

end

-- Source module Conjectures.WrittenOnTheWall.InducedTreeTraceability.Frontier
section
section
/- A closure step across an independent set. Reversing a single interval
   handles both orders of the two cut edges and also a cut at the end. -/

open SimpleGraph Finset Wow190
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {p : ℕ → V} {n i j : ℕ} {w x y : V} {I : Finset V}

namespace Cross

variable [DecidableRel G.Adj]

/- If the last vertex does not see x, the successors of the old
    neighbours of x in I meet the old neighbourhood of y outside I. -/
end Cross

/- Adding a missing edge across an independent set above the degree
    threshold preserves traceability in the reverse direction. -/
end Wow199

end

/- CrossClose -/
section
open SimpleGraph Finset
namespace Wow199

variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
  {I : Finset V} {x y : V}

/- Every missing cross edge satisfies the final degree bound. -/
end Wow199

end

/- Frontier -/
section
open SimpleGraph Finset Wow190
namespace Wow199
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {k n : ℕ} {w u : V} {p : ℕ → V} {R S Y I H : Finset V}

theorem trace_of_stability (hc : G.Connected) (hk : 0 < k)
    (hs : CutBound G k) (ht : TreeBound G k)
    (ha : ∀ A : Finset V, Stable G A → A.card ≤ k+2) : Trace G := by
  obtain ⟨w⟩ := hc.nonempty
  obtain ⟨p,n,hp⟩ := Long.exists_path G w
  apply hp.toLine.ham
  intro u
  by_contra ho
  obtain ⟨_,_,_,_,_,d⟩ := necessary_piece hp ho hk hs ht
  obtain ⟨A,hA,hl⟩ := d.extra_global hp (end_three hc hk hs ht hp ho)
  have := ha A hA
  omega

/- Counting restrictions on two rows are valid for all components.
    The original deficit and the weighted one need not be on the same component. -/
end Wow199

end

end
open SimpleGraph Finset Wow199
open scoped Classical
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R2_H1_R1.H2 := by
  classical
  intro V _ _ _ G hc htree _ _ _ hk ha _
  have hn : ¬ Fintype.card V ≤ 1 := by
    have := Fintype.one_lt_card (α := V)
    omega
  have hs : CutBound G G.vertexConnectivity := by
    intro C hC
    unfold SimpleGraph.vertexConnectivity
    rw [if_neg hn]
    exact csInf_le' ⟨C, rfl, hC⟩
  have ht : TreeBound G G.vertexConnectivity := by
    intro T hT
    have h := SimpleGraph.card_le_largestInducedTreeSize hT
    omega
  have hind : ∀ A : Finset V, Stable G A → A.card ≤ G.vertexConnectivity + 2 := by
    intro A hA
    have hI : G.IsIndepSet (A : Set V) := by
      intro x hx y hy _
      exact hA x hx y hy
    have h := hI.card_le_indepNum
    omega
  exact Wow199.trace_of_stability hc (by omega) hs ht hind
