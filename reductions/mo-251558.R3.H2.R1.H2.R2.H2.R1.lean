import OMAReductions.R_mo_251558_R3_H2_R1_H2_R2

-- Reduction mo-251558.R3.H2.R1.H2.R2.H2.R1
-- Credit: @Dirac-sea1
-- Source: https://mathoverflow.net/questions/251558 (Joao Costalonga)

/-!
# Rooted forests of unused edges in the prescribed-edge problem

H1 is a counting question on general finite graphs. Require the
vertices in A and the edges in D. Suppose no path containing A can
release a prescription and end at one of its ends. If the edge count
is |U| + |A| - 1, count paths from s to t whose unused graph is a
forest with exactly one root in each tree. Its roots are the visited
vertices outside A. Must the count be even?

The test in the statement is that every nonempty set of unused edges
has a vertex of odd degree outside the roots. This forbids cycles and
paths between roots. The edge count then gives one root per tree.
One approach to H1 is to sum path parity over subgraphs, varying the
ordinary edges as well as any label incidences.

H2 is the remaining ordered-cover question when all such counts
restricted to paths of the original length are even. For example,
start with the spine and a forest of incidences rooted at positions
outside A, one in each tree. The spine itself counts. H2 requires
another equal-length path whose unused edges are again a rooted forest,
now with any used labels among the roots. The tests also allow graphs
omitting ordinary edges.

Here the reduction proves the link. A path through A in a test can
omit only separated positions, even on releasing a prescription.
Counting lost and added edges shows that the path is at least as
long as the spine. This lets the first premise count at exactly the
original length in the absence of success. No hypothesis is proved by
this conditional implication. We reuse the parent list lemmas.
-/

namespace OMA.R_mo_251558_R3_H2_R1_H2_R2_H2_R1

open Finset

/-- Count paths whose unused edges form a forest, with one root in the
    part of the path outside the compulsory set per component. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s t : V) (U A : Finset V)
    (G D : Finset (Sym2 V)),
    let E := fun P : List V => ((P.zip P.tail).map fun p => s(p.1,p.2)).toFinset
    let path := fun (P : List V) z =>
      P.Nodup ∧ P.head? = some s ∧ P.getLast? = some z ∧ E P ⊆ G ∧ A ⊆ P.toFinset
    s ≠ t → s ∈ U → t ∈ A → A ⊆ U → D ⊆ G →
    (∀ x y, s(x,y) ∈ G → x ∈ U ∧ x ≠ y) →
    G.card + 1 = U.card + A.card →
    (∀ P z, path P z → ∀ u, s(z,u) ∈ D → s(z,u) ∉ E P → D ⊆ insert s(z,u) (E P) → False) →
    ∃ C : Finset (List V), Even C.card ∧ ∀ Q, Q ∈ C ↔ path Q t ∧ D ⊆ E Q ∧
      ∀ Y ⊆ G \ E Q, Y.Nonempty → ∃ x ∈ U, (x ∈ A ∨ x ∉ Q) ∧ Odd (Y.filter (x ∈ ·)).card

/-- The remaining case where all the counts at the original length are even. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B : Finset V) (F : V → Finset V) (D : Finset (Sym2 V)),
    let E := fun P : List V => ((P.zip P.tail).map fun p => s(p.1,p.2)).toFinset
    let U := L.toFinset ∪ B
    let R := fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y
    let path := fun (P : List V) z =>
      P.Nodup ∧ P.head? = some s ∧ P.getLast? = some z ∧ P.IsChain R
    L.Nodup → L.head? = some s → L.getLast? = some t → D ⊆ E L →
    (∀ x ∈ L, ∃ h ∈ B, x ∈ F h) →
    (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    D.Nonempty → (∀ x, s(s,x) ∉ D) → (∀ x y z, s(x,y) ∈ D → s(x,z) ∈ D → y = z) →
    L.length ≤ 2 * (B.card * (B.card - 1)) + 1 →
    (∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3) →
    (∀ h ∈ B, ∀ x ∈ F h, ∀ y ∈ F h, s(x,y) ∉ E L) →
    (∀ h ∈ B, ∀ Q z, path Q z → D ⊆ E Q → L.length ≤ Q.length → h ∉ Q → z ∈ F h →
      ∀ x ∈ F h, ∀ y, s(x,y) ∈ D → (y,x) ∈ Q.zip Q.tail) →
    (∀ J ⊂ B, ∃ Q z, path Q z ∧ D ⊆ E Q ∧ L.length ≤ Q.length ∧ z ∈ L ∧
      (∀ h ∈ B, h ∈ Q → h ∈ J) ∧ ∀ h ∈ J, z ∉ F h) →
    (∀ h ∈ B, ∀ g ∈ B, ∀ x y u v, (x,y) ∈ L.zip L.tail → (u,v) ∈ L.zip L.tail →
      s(x,y) ∉ D → s(u,v) ∉ D → x ∈ F h → u ∈ F h → y ∈ F g → v ∈ F g → x = u) →
    (∀ A ⊆ L.toFinset, t ∈ A →
      (∀ x y, s(x,y) ∈ E L → s(x,y) ∉ D → x ∉ A → y ∉ A → x ≠ s → y ≠ s →
        (∃ u, s(x,u) ∈ D) ∧ ∃ u, s(y,u) ∈ D) →
      ∀ G : Finset (Sym2 V), D ⊆ G → (∀ x y, s(x,y) ∈ G → R x y) →
      G.card + 1 = U.card + A.card →
      ∃ C : Finset (List V), Even C.card ∧ ∀ Q, Q ∈ C ↔
        path Q t ∧ Q.length = L.length ∧ E Q ⊆ G ∧ A ⊆ Q.toFinset ∧ D ⊆ E Q ∧
        ∀ Y ⊆ G \ E Q, Y.Nonempty → ∃ x ∈ U, (x ∈ A ∨ x ∉ Q) ∧ Odd (Y.filter (x ∈ ·)).card) →
    ∃ Q z, path Q z ∧ L.length ≤ Q.length ∧
      ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q))

open OMA.R_mo_251558_R3_H2_R1_H2_R2

/-! ## Counting missing and new edges -/

section
variable {V : Type} [DecidableEq V]
variable {E : List V → Finset (Sym2 V)}
variable (edge : ∀ (L : List V) x y, s(x,y) ∈ E L ↔ (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail)
include edge

lemma edge_number {P : List V} (n : P.Nodup) (ne : P ≠ []) :
    (E P).card + 1 = P.length := by
  induction P with
  | nil => contradiction
  | cons x P ih =>
    cases P with
    | nil => rw [no_edge edge]; simp
    | cons y R =>
      have k : s(x,y) ∉ E (y :: R) := fun h => n.notMem (endpoints edge h).1
      rw [e_left edge x (y:=y) (L:=y::R) rfl,card_insert_of_notMem k,List.length_cons]
      exact congrArg (· + 1) (ih n.of_cons (by simp))

lemma sides {L : List V} (nd : L.Nodup) {a b x : V}
    (sh : L.head? = some a) (lt : L.getLast? = some b)
    (m : x ∈ L) (xa : x ≠ a) (xb : x ≠ b) :
    ((E L).filter (x ∈ ·)).card = 2 := by
  obtain ⟨u,r⟩ := predecessor sh m xa
  obtain ⟨v,l⟩ := successor lt m xb
  have n : u ≠ v := by rintro rfl; exact not_both nd r l
  have ne : s(x,u) ≠ s(x,v) := by simp; grind
  have eq : (E L).filter (x ∈ ·) = {s(x,u),s(x,v)} := by
    apply Subset.antisymm
    · intro z mz
      obtain ⟨j,k⟩ := mem_filter.mp mz
      rw [← Sym2.other_spec k] at j ⊢
      rcases (edge L x _).mp j with h|h
      · rw [outgoing nd h l]; simp
      · rw [incoming nd h r]; simp
    · intro z mz
      simp only [mem_insert,mem_singleton] at mz
      rcases mz with rfl|rfl
      · exact mem_filter.mpr ⟨(edge L _ _).mpr (Or.inr r),Sym2.mem_mk_left ..⟩
      · exact mem_filter.mpr ⟨(edge L _ _).mpr (Or.inl l),Sym2.mem_mk_left ..⟩
  rw [eq]
  exact card_pair ne

lemma lost {L Q : List V} {s t : V} (nd : L.Nodup)
    (sh : L.head? = some s) (lt : L.getLast? = some t) (s0 : s ∈ Q) (t0 : t ∈ Q)
    (ind : ∀ x y, s(x,y) ∈ E L → x ∉ Q → y ∉ Q → False) :
    2 * (L.toFinset \ Q.toFinset).card ≤ (E L \ E Q).card := by
  let T := L.toFinset \ Q.toFinset
  let f (x : V) := (E L).filter (x ∈ ·)
  have mem {x : V} : x ∈ T ↔ x ∈ L ∧ x ∉ Q := by simp [T]
  have two : ∀ x ∈ T, (f x).card = 2 := by
    intro x m
    obtain ⟨u,v⟩ := mem.mp m
    exact sides edge nd sh lt u (fun e => v (e ▸ s0)) (fun e => v (e ▸ t0))
  have dis : (T : Set V).PairwiseDisjoint f := by
    intro x mx y my ne
    apply disjoint_left.mpr
    intro z ix iy
    obtain ⟨j,k⟩ := mem_filter.mp ix
    have l := (mem_filter.mp iy).2
    rw [← Sym2.other_spec k] at l
    obtain eq := (Sym2.mem_iff.mp l).resolve_left ne.symm
    exact ind x y (by rw [eq, Sym2.other_spec k]; exact j) (mem.mp mx).2 (mem.mp my).2
  have sub : T.biUnion f ⊆ E L \ E Q := by
    intro z h
    obtain ⟨x,i,j⟩ := mem_biUnion.mp h
    obtain ⟨m,k⟩ := mem_filter.mp j
    refine mem_sdiff.mpr ⟨m,fun a => (mem.mp i).2 ?_⟩
    rw [← Sym2.other_spec k] at a
    exact (endpoints edge a).1
  have b := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl two,sum_const,smul_eq_mul,mul_comm] at b
  exact b

end

section
variable {V : Type} [DecidableEq V]
variable {E : List V → Finset (Sym2 V)}
variable (edge : ∀ (L : List V) x y, s(x,y) ∈ E L ↔ (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail)
include edge

lemma added {L Q : List V} {s z : V} (nd : Q.Nodup)
    (sh : Q.head? = some s) (lt : Q.getLast? = some z) (s0 : s ∈ L) (z0 : z ∈ L)
    (ad : ∀ x y, s(x,y) ∈ E Q → s(x,y) ∉ E L → x ∉ L ∨ y ∉ L) :
    (E Q \ E L).card ≤ 2 * (Q.toFinset \ L.toFinset).card := by
  let H := Q.toFinset \ L.toFinset
  let f (x : V) := (E Q).filter (x ∈ ·)
  have mem {x : V} : x ∈ H ↔ x ∈ Q ∧ x ∉ L := by simp [H]
  have two : ∀ x ∈ H, (f x).card = 2 := by
    intro x m
    obtain ⟨u,v⟩ := mem.mp m
    exact sides edge nd sh lt u (fun e => v (e ▸ s0)) (fun e => v (e ▸ z0))
  have sub : E Q \ E L ⊆ H.biUnion f := by
    intro a h
    induction a using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨m,n⟩ := mem_sdiff.mp h
      obtain ⟨i,j⟩ := endpoints edge m
      rcases ad x y m n with k|k
      · exact mem_biUnion.mpr ⟨x,mem.mpr ⟨i,k⟩,mem_filter.mpr ⟨m,Sym2.mem_mk_left ..⟩⟩
      exact mem_biUnion.mpr ⟨y,mem.mpr ⟨j,k⟩,mem_filter.mpr ⟨m,Sym2.mem_mk_right ..⟩⟩
  have b := (card_le_card sub).trans card_biUnion_le
  rw [sum_congr rfl two,sum_const,smul_eq_mul,mul_comm] at b
  exact b

lemma separated {L Q : List V} {s z : V} {A : Finset V} {D : Finset (Sym2 V)}
    (nd : L.Nodup) (sh : Q.head? = some s) (lt : Q.getLast? = some z)
    (a : A ⊆ Q.toFinset)
    (f : ∀ x y, s(x,y) ∈ E L → s(x,y) ∉ D → x ∉ A → y ∉ A → x ≠ s → y ≠ s →
        (∃ u, s(x,u) ∈ D) ∧ ∃ u, s(y,u) ∈ D)
    (req : ∃ u, D ⊆ insert s(z,u) (E Q)) :
    ∀ x y, s(x,y) ∈ E L → x ∉ Q → y ∉ Q → False := by
  intro x y e xm ym
  have zn := List.mem_of_getLast? lt
  have sn := List.mem_of_head? sh
  obtain ⟨u,m⟩ := req
  have one (w v : V) (n : w ∉ Q) (i : s(w,v) ∈ D) : w = u ∧ v = z := by
    rcases mem_insert.mp (m i) with k|k
    · rcases Sym2.eq_iff.mp k with ⟨rfl,_⟩|p
      · exact False.elim (n zn)
      exact p
    exact False.elim (n (endpoints edge k).1)
  have free : s(x,y) ∉ D := fun i => ym ((one x y xm i).2.symm ▸ zn)
  have na (w : V) (n : w ∉ Q) : w ∉ A := fun i => n (List.mem_toFinset.mp (a i))
  obtain ⟨⟨p,px⟩,q,qy⟩ := f x y e free (na x xm) (na y ym)
    (fun t => xm (t ▸ sn)) (fun t => ym (t ▸ sn))
  have eq := (one x p xm px).1.trans (one y q ym qy).1.symm
  subst y
  obtain ⟨M,N,rfl⟩ := unzip.mp (or_self_iff.mp ((edge L x x).mp e))
  exact nd.of_append_right.notMem List.mem_cons_self

lemma long_enough {L Q : List V} {s t z : V} {A : Finset V} {D : Finset (Sym2 V)}
    (nd : L.Nodup) (sh : L.head? = some s) (lt : L.getLast? = some t)
    (ta : t ∈ A)
    (f : ∀ x y, s(x,y) ∈ E L → s(x,y) ∉ D → x ∉ A → y ∉ A → x ≠ s → y ≠ s →
        (∃ u, s(x,u) ∈ D) ∧ ∃ u, s(y,u) ∈ D)
    (qn : Q.Nodup) (qs : Q.head? = some s) (qz : Q.getLast? = some z)
    (a : A ⊆ Q.toFinset) (zl : z ∈ L)
    (ad : ∀ x y, s(x,y) ∈ E Q → s(x,y) ∉ E L → x ∉ L ∨ y ∉ L)
    (req : ∃ u, D ⊆ insert s(z,u) (E Q)) :
    L.length ≤ Q.length := by
  have sn := List.mem_of_head? sh
  have sq := List.mem_of_head? qs
  have tq := List.mem_toFinset.mp (a ta)
  have c₁ := added edge qn qs qz sn zl ad
  have c₂ := lost edge nd sh lt sq tq (separated edge nd qs qz a f req)
  have c₃ := edge_number edge nd (List.ne_nil_of_mem sn)
  have c₄ := edge_number edge qn (List.ne_nil_of_mem sq)
  have d₁ := card_sdiff_add_card_inter (E L) (E Q)
  have d₂ := card_sdiff_add_card_inter (E Q) (E L)
  rw [inter_comm] at d₂
  have d₃ := card_sdiff_add_card_inter L.toFinset Q.toFinset
  have d₄ := card_sdiff_add_card_inter Q.toFinset L.toFinset
  rw [List.toFinset_card_of_nodup nd] at d₃
  rw [inter_comm,List.toFinset_card_of_nodup qn] at d₄
  omega

end

/-! ## Reduction -/

theorem main : H1 → H2 → OMA.R_mo_251558_R3_H2_R1_H2_R2.H2 := by
  intro parity residual V _ _ L s t B F D E free path serves nd sh lt ds cover rows
    dn ds0 hm bound share _private avoid inward proper unique _escape
  classical
  by_contra no
  let U := L.toFinset ∪ B
  have el : ∀ (P : List V) x y, s(x,y) ∈ E P ↔
      (x,y) ∈ P.zip P.tail ∨ (y,x) ∈ P.zip P.tail := listed
  have sm := List.mem_of_head? sh
  have tm := List.mem_of_getLast? lt
  have ne : s ≠ t := by
    intro eq
    have h := List.ne_nil_of_mem sm
    have he : L.head h = L.getLast h := Option.some.inj
      ((List.head?_eq_some_head h).symm.trans
        (sh.trans ((congrArg some eq).trans (lt.symm.trans (List.getLast?_eq_some_getLast h)))))
    obtain ⟨x,e⟩ := (nd.head_eq_getLast_iff h).mp he
    obtain ⟨p,m⟩ := dn
    have a := ds m
    rw [e,no_edge el] at a
    exact notMem_empty p a
  apply no
  refine residual V L s t B F D nd sh lt ds cover rows dn ds0 hm bound share avoid
    inward proper unique ?_
  intro A al ta iso G dG good count
  have au : A ⊆ U := al.trans subset_union_left
  have su : s ∈ U := mem_union_left _ (List.mem_toFinset.mpr sm)
  have gr : ∀ x y, s(x,y) ∈ G → x ∈ U ∧ x ≠ y := by
    intro x y h
    rcases good x y h with e|⟨i,j⟩|⟨i,j⟩
    · refine ⟨mem_union_left _ (List.mem_toFinset.mpr (endpoints el e).1),?_⟩
      rintro rfl
      obtain ⟨M,N,rfl⟩ := unzip.mp (or_self_iff.mp ((el L x x).mp e))
      exact nd.of_append_right.notMem List.mem_cons_self
    · exact ⟨mem_union_right _ i,fun eq => (rows x i).1
        (eq.symm ▸ List.mem_toFinset.mp ((rows x i).2.2 j))⟩
    exact ⟨mem_union_left _ ((rows y i).2.2 j),fun eq => (rows y i).1
      (eq ▸ List.mem_toFinset.mp ((rows y i).2.2 j))⟩
  have lift {Q : List V} {z : V} (a : Q.Nodup) (b : Q.head? = some s)
      (c : Q.getLast? = some z) (e : E Q ⊆ G) : path Q z :=
    ⟨a,b,c,sub_edges el (fun x y k => good x y (e k))⟩
  have big {Q : List V} {z : V} (a : Q.Nodup) (b : Q.head? = some s)
      (c : Q.getLast? = some z) (e : E Q ⊆ G) (f : A ⊆ Q.toFinset)
      (zl : z ∈ L) (req : ∃ u, D ⊆ insert s(z,u) (E Q)) : L.length ≤ Q.length := by
    apply long_enough el nd sh lt ta iso a b c f zl _ req
    intro x y p q
    rcases good x y (e p) with i|⟨i,_⟩|⟨i,_⟩
    · contradiction
    · exact Or.inl (rows x i).1
    exact Or.inr (rows y i).1
  obtain ⟨C,ev,mem⟩ := parity V s t U A G D ne su ta au dG gr count (by
    rintro Q z ⟨a,b,c,e,f⟩ u k l r
    have zl := (endpoints el (ds k)).1
    exact no ⟨Q,z,lift a b c e,big a b c e f zl ⟨u,r⟩,Or.inr ⟨u,k,l,r⟩⟩)
  refine ⟨C,ev,fun Q => (mem Q).trans ?_⟩
  constructor
  · rintro ⟨⟨a,b,c,e,f⟩,p,q⟩
    have ge := big a b c e f tm ⟨s,p.trans (subset_insert ..)⟩
    have le : Q.length ≤ L.length := le_of_not_gt fun z =>
      no ⟨Q,t,lift a b c e,ge,Or.inl ⟨rfl,z,p⟩⟩
    exact ⟨lift a b c e,le.antisymm ge,e,f,p,q⟩
  rintro ⟨⟨a,b,c,_⟩,_,e,f,p,q⟩
  exact ⟨⟨a,b,c,e,f⟩,p,q⟩

end OMA.R_mo_251558_R3_H2_R1_H2_R2_H2_R1
