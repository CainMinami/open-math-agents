import OMAReductions.R_mo_251558_R3_H2_R1_H2_R2_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

-- Reduction mo-251558.R3.H2.R1.H2.R2.H2.R1.H2.R1
-- Source: https://mathoverflow.net/questions/251558 (Joao Costalonga)

/-!
# Saturating the prescriptions and separating free contact regions

A region is a nonempty set of positions closed under moving along a row.
Free regions avoid the start and all marked ends other than the last vertex.
Thus two disjoint free regions exist exactly when there are at least two
connected components of the contact graph avoiding those fixed roots.

Saturate the prescribed set D before separating the cases. For each
spine edge outside the resulting set M there is a path at least as long
as the spine that avoids that edge, ends on it and preserves all of M.

H1 treats at most one free component and allows arbitrary nonempty M.
H2 keeps the parity and order assumptions on D. Its two disjoint regions
are free for the same M, which need not be a matching. For any row from
each region, at most two cross pairs of their nonterminal contacts are
consecutive on the spine. At least four nonconsecutive pairs remain, or
at least seven if neither row contains the terminal.
-/

namespace OMA.R_mo_251558_R3_H2_R1_H2_R2_H2_R1_H2_R1
open Finset

/-- At most one free component, allowing arbitrary nonempty marked edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B : Finset V) (F : V → Finset V) (D : Finset (Sym2 V)),
    let E := fun P : List V => ((P.zip P.tail).map fun p => s(p.1,p.2)).toFinset
    let R := fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y
    let path := fun (P : List V) z =>
      P.Nodup ∧ P.head? = some s ∧ P.getLast? = some z ∧ P.IsChain R
    let free := fun I : Set V => I.Nonempty ∧
      (∀ x ∈ I, x ∈ L ∧ x ≠ s ∧ (x ≠ t → ∀ y, s(x,y) ∉ D)) ∧
      ∀ h ∈ B, ∀ x ∈ F h, x ∈ I → ∀ y ∈ F h, y ∈ I
    L.Nodup → L.head? = some s → L.getLast? = some t → D ⊆ E L →
    (∀ x ∈ L, ∃ h ∈ B, x ∈ F h) →
    (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    D.Nonempty →
    (∀ h ∈ B, ∀ x ∈ F h, ∀ y ∈ F h, s(x,y) ∉ E L) →
    (∀ e ∈ E L, e ∉ D → ∃ Q z, path Q z ∧ L.length ≤ Q.length ∧
      D ⊆ E Q ∧ z ∈ e ∧ e ∉ E Q) →
    (∀ I J, free I → free J → ¬ Disjoint I J) →
    ∃ Q z, path Q z ∧ L.length ≤ Q.length ∧
      ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q))

/-- Two separated regions with simultaneous local information on every row pair. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B : Finset V) (F : V → Finset V) (D : Finset (Sym2 V)),
  let E (P : List V) := ((P.zip P.tail).map fun p => s(p.1,p.2)).toFinset
  let U := L.toFinset ∪ B
  let R x y := s(x,y)∈E L ∨ x∈B∧y∈F x ∨ y∈B∧x∈F y
  let p (P : List V) z := P.Nodup∧P.head? = some s∧P.getLast? = some z∧P.IsChain R
  let n := L.length
  let Z := L.zip L.tail
  let free (M : Finset (Sym2 V)) (I : Set V) := I.Nonempty ∧
    (∀x∈I, x∈L∧x≠s ∧ (x≠t → ∀ y, s(x,y)∉M)) ∧
    ∀h∈B, ∀x∈F h, x∈I → ∀y∈F h, y∈I
  L.Nodup → L.head? = some s → L.getLast? = some t → D⊆E L →
  (∀x∈L, ∃h∈B, x∈F h) →
  (∀h∈B, h∉L∧3≤(F h).card∧F h⊆L.toFinset) →
  D.Nonempty → (∀ x, s(s,x)∉D) → (∀ x y z, s(x,y)∈D→s(x,z)∈D→y=z) →
  n≤2*(B.card*(B.card-1))+1 →
  (∀h∈B, ∀g∈B, h≠g → ∀x∈F h, x∈F g → (F h).card=3) →
  (∀h∈B, ∀x∈F h, ∀y∈F h, s(x,y)∉E L) →
  (∀h∈B, ∀ Q z, p Q z→D⊆E Q→n≤Q.length→h∉Q→z∈F h →
    ∀x∈F h, ∀ y, s(x,y)∈D → (y,x)∈Q.zip Q.tail) →
  (∀J⊂B, ∃ Q z, p Q z∧D⊆E Q∧n≤Q.length∧z∈L ∧
    (∀h∈B, h∈Q→h∈J) ∧ ∀h∈J, z∉F h) →
  (∀h∈B, ∀g∈B, ∀ x y u v, (x,y)∈Z → (u,v)∈Z→s(x,y)∉D→s(u,v)∉D →
    x∈F h→u∈F h→y∈F g→v∈F g→x=u) →
  (∀A⊆L.toFinset, t∈A →
    (∀ x y, s(x,y)∈E L→s(x,y)∉D→x∉A→y∉A→x≠s→y≠s →
      (∃ u, s(x,u)∈D) ∧ ∃ u, s(y,u)∈D) →
    ∀ G : Finset (Sym2 V), D⊆G → (∀ x y, s(x,y)∈G→R x y) →
    G.card+1=U.card+A.card →
    ∃ C : Finset (List V), Even C.card ∧ ∀ Q, Q∈C ↔
      p Q t∧Q.length=n∧E Q⊆G∧A⊆Q.toFinset∧D⊆E Q ∧
      ∀Y⊆G \ E Q, Y.Nonempty→∃x∈U, (x∈A ∨ x∉Q)∧Odd (Y.filter (x ∈ ·)).card) →
  (∃ M : Finset (Sym2 V), D⊆M∧M⊆E L ∧
    (∀e∈E L, e∉M→∃ Q z, p Q z∧n≤Q.length∧M⊆E Q∧z∈e∧e∉E Q) ∧
    ∃ I J, free M I∧free M J∧Disjoint I J ∧
    ∀h∈B, ∀g∈B, (∀x∈F h, x∈I) → (∀y∈F g, y∈J) →
      let P := (F h).erase t ×ˢ (F g).erase t
      let K := P.filter fun q => s(q.1,q.2)∉E L
      P.card≤K.card+2∧4≤K.card ∧ (t∉F h→t∉F g→7≤K.card)) →
  ∃ Q z, p Q z∧n≤Q.length ∧ ((z=t∧n<Q.length∧D⊆E Q)  ∨ 
    ∃ u, s(z,u)∈D∧s(z,u)∉E Q∧D⊆insert s(z,u) (E Q))

section
variable {V : Type}

lemma next_unique {L : List V} (hd : L.Nodup) {x y z : V}
    (p : (x,y) ∈ L.zip L.tail) (q : (x,z) ∈ L.zip L.tail) : y = z := by
  induction L with
  | nil => simp at p
  | cons a l ih =>
    cases l with
    | nil => simp at p
    | cons b l =>
      change (x,y) ∈ (a,b) :: (b :: l).zip l at p
      change (x,z) ∈ (a,b) :: (b :: l).zip l at q
      rcases List.mem_cons.mp p with e|p <;> rcases List.mem_cons.mp q with f|q
      · exact (Prod.mk.inj e).2.trans (Prod.mk.inj f).2.symm
      · exact False.elim (hd.notMem ((Prod.mk.inj e).1 ▸ (List.of_mem_zip q).1))
      · exact False.elim (hd.notMem ((Prod.mk.inj f).1 ▸ (List.of_mem_zip p).1))
      · exact ih hd.of_cons p q

variable [DecidableEq V]

lemma clean_pairs {L : List V} {A B : Finset V} {t : V} {E : Finset (Sym2 V)}
    (hd : L.Nodup) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card) (dj : Disjoint A B)
    (listed : ∀ x y, s(x,y) ∈ E → (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail)
    (fwd : ∀ x ∈ A, ∀ u ∈ A, ∀ y ∈ B, ∀ v ∈ B,
      (x,y) ∈ L.zip L.tail → (u,v) ∈ L.zip L.tail → x = u)
    (bwd : ∀ y ∈ B, ∀ v ∈ B, ∀ x ∈ A, ∀ u ∈ A,
      (y,x) ∈ L.zip L.tail → (v,u) ∈ L.zip L.tail → y = v) :
    let P := A.erase t ×ˢ B.erase t
    let good := P.filter fun q => s(q.1,q.2) ∉ E
    P.card ≤ good.card + 2 ∧ 4 ≤ good.card ∧ (t ∉ A → t ∉ B → 7 ≤ good.card) := by
  intro P good
  let left := P.filter fun q => (q.1,q.2) ∈ L.zip L.tail
  let right := P.filter fun q => (q.2,q.1) ∈ L.zip L.tail
  have sides {q : V × V} (mem : q ∈ P) : q.1 ∈ A ∧ q.2 ∈ B :=
    ⟨mem_of_mem_erase (mem_product.mp mem).1, mem_of_mem_erase (mem_product.mp mem).2⟩
  have hL : left.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu
    obtain ⟨a,p⟩ := mem_filter.mp hx
    obtain ⟨b,q⟩ := mem_filter.mp hu
    have e : x = u := fwd x (sides a).1 u (sides b).1 y (sides a).2 v (sides b).2 p q
    subst u
    exact Prod.ext rfl (next_unique hd p q)
  have hR : right.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu
    obtain ⟨a,p⟩ := mem_filter.mp hx
    obtain ⟨b,q⟩ := mem_filter.mp hu
    have e : y = v := bwd y (sides a).2 v (sides b).2 x (sides a).1 u (sides b).1 p q
    subst v
    exact Prod.ext (next_unique hd p q) rfl
  have sub : P ⊆ good ∪ (left ∪ right) := by
    intro q hq
    apply mem_union.mpr
    by_cases e : s(q.1,q.2) ∈ E
    · right
      apply mem_union.mpr
      exact (listed _ _ e).imp (fun p => mem_filter.mpr ⟨hq,p⟩)
        (fun p => mem_filter.mpr ⟨hq,p⟩)
    · exact Or.inl (mem_filter.mpr ⟨hq,e⟩)
  have lose : P.card ≤ good.card + 2 := by
    have a := (card_le_card sub).trans (card_union_le good (left ∪ right))
    have b := card_union_le left right
    omega
  have six : 6 ≤ P.card := by
    dsimp only [P]
    rw [card_product]
    by_cases i : t ∈ A
    · rw [erase_eq_of_notMem (disjoint_left.mp dj i)]
      have u := card_erase_add_one i
      exact Nat.mul_le_mul (show 2 ≤ (A.erase t).card by omega) hb
    · rw [erase_eq_of_notMem i]
      have j : 2 ≤ (B.erase t).card := by
        by_cases k : t ∈ B
        · have := card_erase_add_one k
          omega
        · rw [erase_eq_of_notMem k]
          omega
      exact Nat.mul_le_mul ha j
  refine ⟨lose, by omega, ?_⟩
  intro i j
  have nine : 9 ≤ P.card := by
    dsimp only [P]
    rw [card_product, erase_eq_of_notMem i, erase_eq_of_notMem j]
    exact Nat.mul_le_mul ha hb
  omega

end

/-- Marking all edges without escape witnesses at once is safe.
This implication is independent of any of the contact or forest assumptions. -/
lemma lift_prescriptions {V : Type} [DecidableEq V] (D M : Finset (Sym2 V))
    (E : List V → Finset (Sym2 V)) (path : List V → V → Prop) (n : ℕ) (t : V)
    (sub : D ⊆ M)
    (protect : ∀ e ∈ M, e ∉ D → ∀ Q z, path Q z → n ≤ Q.length →
      D ⊆ E Q → z ∈ e → e ∈ E Q)
    (h : ∃ Q z, path Q z ∧ n ≤ Q.length ∧
      ((z = t ∧ n < Q.length ∧ M ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ M ∧ s(z,u) ∉ E Q ∧ M ⊆ insert s(z,u) (E Q))) :
    ∃ Q z, path Q z ∧ n ≤ Q.length ∧
      ((z = t ∧ n < Q.length ∧ D ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q)) := by
  obtain ⟨Q,z,p,len,grow|rel⟩ := h
  · exact ⟨Q,z,p,len,Or.inl ⟨grow.1,grow.2.1,sub.trans grow.2.2⟩⟩
  obtain ⟨u,m,ne,rest⟩ := rel
  have d : s(z,u) ∈ D := by
    by_contra bad
    apply ne
    apply protect _ m bad Q z p len _ (by simp)
    intro e he
    rcases mem_insert.mp (rest (sub he)) with rfl|a
    · exact False.elim (bad he)
    · exact a
  exact ⟨Q,z,p,len,Or.inr ⟨u,d,ne,sub.trans rest⟩⟩

/-- Saturation works with arbitrary path predicates and arbitrary lists
of allowed edges. A maximal failing set forces a witness for every
remaining edge, and all those witnesses preserve the same larger set. -/
lemma maximal_marks {V : Type} [DecidableEq V] (D W : Finset (Sym2 V))
    (E : List V → Finset (Sym2 V)) (path : List V → V → Prop) (n : ℕ) (t : V) :
    let win := fun M : Finset (Sym2 V) => ∃ Q z, path Q z ∧ n ≤ Q.length ∧
      ((z = t ∧ n < Q.length ∧ M ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ M ∧ s(z,u) ∉ E Q ∧ M ⊆ insert s(z,u) (E Q))
    D ⊆ W → ¬ win D → ∃ M, D ⊆ M ∧ M ⊆ W ∧ ¬ win M ∧
      ∀ e ∈ W, e ∉ M → ∃ Q z, path Q z ∧ n ≤ Q.length ∧ M ⊆ E Q ∧ z ∈ e ∧ e ∉ E Q := by
  intro win dw nowin
  classical
  let bad := W.powerset.filter fun M => D ⊆ M ∧ ¬ win M
  have nonempty : bad.Nonempty :=
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr dw,Subset.refl _,nowin⟩⟩
  obtain ⟨M,bm,best⟩ := exists_max_image bad card nonempty
  obtain ⟨mw,dm,fail⟩ := mem_filter.mp bm
  have sub := mem_powerset.mp mw
  refine ⟨M,dm,sub,fail,?_⟩
  intro e ew em
  have next : win (insert e M) := by
    by_contra still
    have b : insert e M ∈ bad := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ew sub),dm.trans (subset_insert ..),still⟩
    exact (not_lt_of_ge (best _ b)) (card_lt_card (ssubset_insert em))
  by_contra no
  apply fail
  refine lift_prescriptions M (insert e M) E path n t (subset_insert ..) ?_ next
  intro f hf fm Q z p le keep endPt
  have same : f = e := (mem_insert.mp hf).resolve_right fm
  subst f
  exact Classical.byContradiction fun absent => no ⟨Q,z,p,le,keep,endPt,absent⟩

theorem main : H1 → H2 → OMA.R_mo_251558_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro one many V _ _ L s t B F D E U R path nd hd tl ds cov rows dn ds0 matching
    bound share avoid inward proper unique parity
  classical
  by_contra no
  obtain ⟨M,dm,ms,fail,full⟩ := maximal_marks D (E L) E path L.length t ds no
  let free := fun I : Set V => I.Nonempty ∧
    (∀ x ∈ I, x ∈ L ∧ x ≠ s ∧ (x ≠ t → ∀ y, s(x,y) ∉ M)) ∧
    ∀ h ∈ B, ∀ x ∈ F h, x ∈ I → ∀ y ∈ F h, y ∈ I
  by_cases narrow : ∀ I J, free I → free J → ¬ Disjoint I J
  · exact fail (one V L s t B F M nd hd tl ms cov rows (dn.mono dm) avoid full narrow)
  push Not at narrow
  obtain ⟨I,J,a,b,dj⟩ := narrow
  apply no
  apply many V L s t B F D nd hd tl ds cov rows dn ds0 matching bound share avoid
    inward proper unique parity
  refine ⟨M,dm,ms,full,I,J,a,b,dj,?_⟩
  intro h hh g hg A B'
  have sep : Disjoint (F h) (F g) :=
    disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp dj (A x hx) (B' x hy)
  have el : ∀ x y, s(x,y) ∈ E L → (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail := by
    intro x y hxy
    obtain ⟨⟨u,v⟩,m,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hxy)
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl m
    · exact Or.inr m
  have forward : ∀ x ∈ F h, ∀ y ∈ F g, s(x,y) ∉ D := by
    intro x hx y hy xy
    by_cases e : x = t
    · have ny : y ≠ t := fun ey => disjoint_left.mp sep hx (by rwa [e,←ey])
      exact (b.2.1 y (B' y hy)).2.2 ny x (dm (by rw [Sym2.eq_swap]; exact xy))
    · exact (a.2.1 x (A x hx)).2.2 e y (dm xy)
  apply clean_pairs (t := t) nd (rows h hh).2.1 (rows g hg).2.1 sep el
  · intro x hx u hu y hy v hv p q
    exact unique h hh g hg x y u v p q (forward x hx y hy) (forward u hu v hv) hx hu hy hv
  · intro y hy v hv x hx u hu p q
    exact unique g hg h hh y x v u p q (by rw [Sym2.eq_swap]; exact forward x hx y hy)
      (by rw [Sym2.eq_swap]; exact forward u hu v hv) hy hv hx hu

end OMA.R_mo_251558_R3_H2_R1_H2_R2_H2_R1_H2_R1
