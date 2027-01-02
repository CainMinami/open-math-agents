import OMAReductions.R_mo_396018_R1

-- Reduction mo-396018.R1.H4.R1 of step mo-396018.R1.H4
-- Credit: @kumagi

namespace OMA.R_mo_396018_R1_H4_R1
open Finset

/-- In an abstract signotope, every polygon splits at the chord between
its extreme vertices. Conversely any two opposite chains can be combined,
even when chosen independently. Only consecutive triples are
tested in each chain. Only interior vertices count towards k. -/
def H1 : Prop := ∀ (N : ℕ) (col : Fin N → Fin N → Fin N → Bool),
  (∀ a b c d, a < b → b < c → c < d →
      ((col a b c = col a b d ∧ col a b d = col a c d) ∨
       (col a b c = col a b d ∧ col a c d = col b c d) ∨
       (col a b d = col a c d ∧ col a c d = col b c d))) →
  let polygon (T : Finset (Fin N)) : Prop :=
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
      col a b c = col a b d ∧ col a c d = col b c d
  let chain (x y : Fin N) (s : Bool) (L : Finset (Fin N)) : Prop :=
    (∀ i ∈ L, x < i ∧ i < y) ∧
    ∀ a ∈ insert x (insert y L), ∀ b ∈ L, ∀ c ∈ insert x (insert y L),
      a < b → b < c → (∀ z ∈ L, a < z → z < c → z = b) → col a b c = s
  let edge (S : Finset (Fin N)) (k : ℕ) (x y : Fin N) : Prop :=
    x ∈ S ∧ y ∈ S ∧ x < y ∧
    ∃ L ⊆ S, ∃ U ⊆ S, chain x y false L ∧ chain x y true U ∧ k ≤ L.card + U.card
  ∀ (S : Finset (Fin N)) (k : ℕ),
    (∃ T ⊆ S, T.card = k + 2 ∧ polygon T) ↔ ∃ x y, edge S k x y

/-- Remaining extremal problem. Under the global cap n-3 and with two
consecutive saturated chords, can we thin to just over half the vertices
without preserving both optimal chain lengths of any saturated chord? -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n →
  let N := 2 ^ (n - 2) + 1
  ∀ col : Fin N → Fin N → Fin N → Bool,
  (∀ a b c d, a < b → b < c → c < d →
      ((col a b c = col a b d ∧ col a b d = col a c d) ∨
       (col a b c = col a b d ∧ col a c d = col b c d) ∨
       (col a b d = col a c d ∧ col a c d = col b c d))) →
  (∃ x y : Fin N → ℤ, StrictMono x ∧
    ∀ i j k, i < j → j < k →
      let det := (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
      det ≠ 0 ∧ col i j k = decide (0 < det)) →
  let chain (x y : Fin N) (s : Bool) (L : Finset (Fin N)) : Prop :=
    (∀ i ∈ L, x < i ∧ i < y) ∧
    ∀ a ∈ insert x (insert y L), ∀ b ∈ L, ∀ c ∈ insert x (insert y L),
      a < b → b < c → (∀ z ∈ L, a < z → z < c → z = b) → col a b c = s
  let edge (S : Finset (Fin N)) (k : ℕ) (x y : Fin N) : Prop :=
    x ∈ S ∧ y ∈ S ∧ x < y ∧
    ∃ L ⊆ S, ∃ U ⊆ S, chain x y false L ∧ chain x y true U ∧ k ≤ L.card + U.card
  (¬ ∃ x y, edge univ (n-2) x y) →
  (∃ a b c, edge univ (n-3) a b ∧ edge univ (n-3) b c) →
  ∃ S : Finset (Fin N), S.card = 2^(n-3)+1 ∧ ¬ ∃ x y, edge S (n-3) x y

/-- A chain can be tested just on consecutive triples. Split a gap
at any interior vertex different from the middle one. Both smaller
spans have the same sign, forcing the two crossing triples as well. -/
lemma fill {N : ℕ} {col : Fin N → Fin N → Fin N → Bool}
    (sig : ∀ a b c d, a < b → b < c → c < d →
      ((col a b c = col a b d ∧ col a b d = col a c d) ∨
       (col a b c = col a b d ∧ col a c d = col b c d) ∨
       (col a b d = col a c d ∧ col a c d = col b c d)))
    {A L : Finset (Fin N)} (sub : L ⊆ A) {s : Bool}
    (step : ∀ a ∈ A, ∀ b ∈ L, ∀ c ∈ A, a < b → b < c →
      (∀ z ∈ L, a < z → z < c → z = b) → col a b c = s)
    (a) (ha : a ∈ A) (b) (hb : b ∈ L) (c) (hc : c ∈ A)
    (ab : a < b) (bc : b < c) : col a b c = s := by
  induction h : c.val - a.val using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    by_cases gap : ∀ z ∈ L, a < z → z < c → z = b
    · exact step _ ha _ hb _ hc ab bc gap
    push Not at gap
    obtain ⟨z,hz,az,zc,ne⟩ := gap
    rcases lt_or_gt_of_ne ne with zb|bz
    · have l := ih (b.val - a.val) (by omega) a ha z hz b (sub hb) az zb rfl
      have r := ih (c.val - z.val) (by omega) z (sub hz) b hb c hc zb bc rfl
      rcases sig a z b c az zb bc with e|e|e
      · exact e.2.symm.trans (e.1.symm.trans l)
      · exact e.2.trans r
      · exact e.2.trans r
    · have l := ih (z.val - a.val) (by omega) a ha b hb z (sub hz) ab bz rfl
      have r := ih (c.val - b.val) (by omega) b (sub hb) z hz c hc bz zc rfl
      rcases sig a b z c ab bz zc with e|e|e
      · exact e.1.symm.trans l
      · exact e.1.symm.trans l
      · exact e.1.trans (e.2.trans r)

theorem split_join : H1 := by
  intro N col sig polygon chain edge S k
  constructor
  · rintro ⟨T, sub, size, poly⟩
    have nt : T.Nonempty := card_pos.mp (by omega)
    let x := T.min' nt
    let y := T.max' nt
    have hx : x ∈ T := min'_mem T nt
    have hy : y ∈ T := max'_mem T nt
    have lo : ∀ i ∈ T, x ≤ i := fun i hi => min'_le T i hi
    have hi : ∀ i ∈ T, i ≤ y := fun i hi => le_max' T i hi
    have xy : x < y := by
      by_contra! h
      have s : T ⊆ {x} := fun i u => mem_singleton.mpr (le_antisymm ((hi i u).trans h) (lo i u))
      have := card_le_card s
      rw [card_singleton] at this
      omega
    let I := (T.erase x).erase y
    let L (s : Bool) := I.filter fun i => col x i y = s
    have inc : I ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    have part (s : Bool) : L s ⊆ T := (filter_subset _ _).trans inc
    have side (s : Bool) : chain x y s (L s) := by
      have inside (i) (h : i ∈ L s) : x < i ∧ i < y ∧ col x i y = s := by
        obtain ⟨hI, eq⟩ := mem_filter.mp h
        obtain ⟨iy, ix⟩ := mem_erase.mp hI
        exact ⟨lt_of_le_of_ne (lo i (inc hI)) (mem_erase.mp ix).1.symm,
          lt_of_le_of_ne (hi i (inc hI)) iy, eq⟩
      have ext : insert x (insert y (L s)) ⊆ T :=
        insert_subset hx (insert_subset hy (part s))
      refine ⟨fun i h => ⟨(inside i h).1,(inside i h).2.1⟩, ?_⟩
      intro a ha b hb c hc ab bc _
      have e : col a b c = col x b c := by
        rcases (lo a (ext ha)).eq_or_lt with rfl'|xa
        · rw [rfl']
        · exact (poly x hx a (ext ha) b (part s hb) c (ext hc) xa ab bc).2.symm
      rw [e]
      rcases (hi c (ext hc)).eq_or_lt with cy|cy
      · rw [cy]; exact (inside b hb).2.2
      · exact (poly x hx b (part s hb) c (ext hc) y hy (inside b hb).1 bc cy).1.trans
          (inside b hb).2.2
    refine ⟨x,y,sub hx,sub hy,xy,L false,(part _).trans sub,L true,(part _).trans sub,
      side _,side _,?_⟩
    have ci : I.card = k := by
      unfold I
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.ne',hy⟩),card_erase_of_mem hx,size]
      omega
    have hu : I ⊆ L false ∪ L true := by
      intro i h
      cases e : col x i y
      · exact mem_union_left _ (mem_filter.mpr ⟨h,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,e⟩)
    exact ci ▸ (card_le_card hu).trans (card_union_le _ _)

  · rintro ⟨x,y,hx,hy,xy,L,lS,U,uS,cl,cu,hk⟩
    have complete (s) (V) (h : chain x y s V) :
        (∀ i ∈ V, x < i ∧ i < y ∧ col x i y = s) ∧
        ∀ a ∈ insert x (insert y V), ∀ b ∈ V, ∀ c ∈ insert x (insert y V),
          a < b → b < c → col a b c = s := by
      have sub : V ⊆ insert x (insert y V) := fun i hi => by simp [hi]
      have all := fill sig sub h.2
      refine ⟨?_,all⟩
      intro i hi
      obtain ⟨xi,iy⟩ := h.1 i hi
      exact ⟨xi,iy,all x (by simp) i hi y (by simp) xi iy⟩
    have fl := complete false L cl
    have fu := complete true U cu
    let I := L ∪ U
    let T := insert x (insert y I)
    let f (i : Fin N) := col x i y
    let D (s : Bool) := if s then U else L
    have side (s : Bool) := complete s (D s) (by cases s <;> assumption)
    have inner (i) (h : i ∈ I) : x < i ∧ i < y ∧ i ∈ D (f i) := by
      rcases mem_union.mp h with hl|hu
      · obtain ⟨a,b,e⟩ := fl.1 i hl
        change f i = false at e
        rw [e]; exact ⟨a,b,hl⟩
      · obtain ⟨a,b,e⟩ := fu.1 i hu
        change f i = true at e
        rw [e]; exact ⟨a,b,hu⟩
    have pair (i) (hi : i ∈ I) (j) (hj : j ∈ I) (ij : i < j) :
        col x i j = f i ∧ col i j y = f j := by
      obtain ⟨xi,_,di⟩ := inner i hi
      obtain ⟨_,jy,dj⟩ := inner j hj
      by_cases e : f i = f j
      · rw [← e] at dj ⊢
        exact ⟨(side _).2 x (by simp) i di j (by simp [dj]) xi ij,
          (side _).2 i (by simp [di]) j dj y (by simp) ij jy⟩
      · rcases sig x i j y xi ij jy with h|h|h
        · exact (e h.2).elim
        · exact ⟨h.1,h.2.symm⟩
        · exact (e h.1).elim
    -- A mixed triple is forced by the two anchored pairs. If its sign
    -- differed from the middle label, both other labels would equal it.
    have triple (a) (ha : a ∈ T) (b) (hb : b ∈ T) (c) (hc : c ∈ T)
        (ab : a < b) (bc : b < c) : col a b c = f b := by
      simp only [T, mem_insert] at ha hb hc
      have bounds (i) (h : i = x ∨ i = y ∨ i ∈ I) : x ≤ i ∧ i ≤ y := by
        rcases h with rfl|rfl|h
        · exact ⟨le_rfl,xy.le⟩
        · exact ⟨xy.le,le_rfl⟩
        · exact ⟨(inner _ h).1.le,(inner _ h).2.1.le⟩
      have xb := (bounds a ha).1.trans_lt ab
      have by' := bc.trans_le (bounds c hc).2
      have bi := hb.resolve_left xb.ne' |>.resolve_left by'.ne
      rcases ha with rfl'|ha
      · rw [rfl']
        rcases hc.resolve_left (xb.trans bc).ne' with eq|ci
        · rw [eq]
        · exact (pair _ bi _ ci bc).1
      have ai := ha.resolve_left (ab.trans by').ne
      rcases hc.resolve_left (xb.trans bc).ne' with eq|ci
      · rw [eq]; exact (pair _ ai _ bi ab).2
      by_contra bad
      have left : f a = f b := by
        have h := pair _ ai _ bi ab
        have r := pair _ bi _ ci bc
        rcases sig x a b c (inner _ ai).1 ab bc with z|z|z
        · exact h.1.symm.trans (z.1.trans (z.2.trans r.1))
        · exact (bad (z.2.symm.trans r.1)).elim
        · exact (bad (z.2.symm.trans r.1)).elim
      have right : f c = f b := by
        have h := pair _ ai _ bi ab
        have r := pair _ bi _ ci bc
        rcases sig a b c y ab bc (inner _ ci).2.1 with z|z|z
        · exact (bad (z.1.trans h.2)).elim
        · exact (bad (z.1.trans h.2)).elim
        · exact r.2.symm.trans (z.2.symm.trans (z.1.symm.trans h.2))
      have da := (inner _ ai).2.2
      have dc := (inner _ ci).2.2
      rw [left] at da
      rw [right] at dc
      exact bad ((side _).2 a (by simp [da]) b (inner _ bi).2.2 c (by simp [dc]) ab bc)
    have dis : Disjoint L U := by
      refine disjoint_left.mpr fun i il iu => ?_
      have e := (fl.1 i il).2.2.symm.trans (fu.1 i iu).2.2
      contradiction
    have big : k+2 ≤ T.card := by
      have xn : x ∉ I := fun h => lt_irrefl _ (inner x h).1
      have yn : y ∉ I := fun h => lt_irrefl _ (inner y h).2.1
      unfold T
      rw [card_insert_of_notMem (by simp [xy.ne,xn]),card_insert_of_notMem yn,
        show I.card = L.card + U.card from card_union_of_disjoint dis]
      omega
    obtain ⟨V,vT,sz⟩ := exists_subset_card_eq big
    have ts : T ⊆ S := insert_subset hx (insert_subset hy (union_subset lS uS))
    refine ⟨V,vT.trans ts,sz,?_⟩
    intro a ha b hb c hc d hd ab bc cd
    exact ⟨(triple _ (vT ha) _ (vT hb) _ (vT hc) ab bc).trans
            (triple _ (vT ha) _ (vT hb) _ (vT hd) ab (bc.trans cd)).symm,
           (triple _ (vT ha) _ (vT hc) _ (vT hd) (ab.trans bc) cd).trans
            (triple _ (vT hb) _ (vT hc) _ (vT hd) bc cd).symm⟩

/-- An ordered chord relation meeting every strict majority has two
consecutive edges. Partition into vertices with and without an incoming
edge. Within either class, a single edge suffices. -/
lemma consecutive {m N : ℕ} (hn : 2*m < N) (E : Fin N → Fin N → Prop)
    (hit : ∀ S : Finset (Fin N), S.card = m+1 → ∃ a ∈ S, ∃ b ∈ S, E a b) :
    ∃ a b c, E a b ∧ E b c := by
  classical
  let B := univ.filter fun b => ∃ a, E a b
  by_cases h : m+1 ≤ B.card
  · obtain ⟨S,sub,sz⟩ := exists_subset_card_eq h
    obtain ⟨b,hb,c,_,bc⟩ := hit S sz
    obtain ⟨a,ab⟩ := (mem_filter.mp (sub hb)).2
    exact ⟨a,b,c,ab,bc⟩
  · have big : m+1 ≤ (univ \ B).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq big
    obtain ⟨b,_,c,hc,bc⟩ := hit S sz
    exact ((mem_sdiff.mp (sub hc)).2 (mem_filter.mpr ⟨mem_univ _,b,bc⟩)).elim

theorem main : H1 → H2 → OMA.R_mo_396018_R1.H4 := by
  intro convert' thin n hn N col polygon sig realz ih
  let chain (x y : Fin N) (s : Bool) (L : Finset (Fin N)) : Prop :=
    (∀ i ∈ L, x < i ∧ i < y) ∧
    ∀ a ∈ insert x (insert y L), ∀ b ∈ L, ∀ c ∈ insert x (insert y L),
      a < b → b < c → (∀ z ∈ L, a < z → z < c → z = b) → col a b c = s
  let edge (S : Finset (Fin N)) (k : ℕ) (x y : Fin N) : Prop :=
    x ∈ S ∧ y ∈ S ∧ x < y ∧
    ∃ L ⊆ S, ∃ U ⊆ S, chain x y false L ∧ chain x y true U ∧ k ≤ L.card + U.card
  have conv := convert' N col sig
  change ∀ (S : Finset (Fin N)) (k : ℕ),
    (∃ T ⊆ S, T.card = k + 2 ∧ polygon T) ↔ ∃ x y, edge S k x y at conv
  have hit (S : Finset (Fin N)) (size : S.card = 2^(n-3)+1) :
      ∃ x y, edge S (n-3) x y := by
    apply (conv S _).mp
    rw [show n-3+2 = n-1 by omega]
    exact ih S size
  have majority : 2 * 2^(n-3) < N := by
    unfold N
    rw [show n-2 = (n-3)+1 by omega, pow_succ, Nat.mul_comm 2]
    omega
  have path : ∃ a b c, edge univ (n-3) a b ∧ edge univ (n-3) b c := by
    apply consecutive majority (edge univ (n-3))
    intro S size
    obtain ⟨a,b,ha,hb,ab,L,_,U,_,cl,cu,sz⟩ := hit S size
    exact ⟨a,ha,b,hb,mem_univ _,mem_univ _,ab,L,subset_univ _,U,subset_univ _,cl,cu,sz⟩
  have large : ∃ x y, edge univ (n-2) x y := by
    by_contra cap
    obtain ⟨S,sz,miss⟩ := thin n hn col sig realz cap path
    exact miss (hit S sz)
  obtain ⟨T,_,size,hT⟩ := (conv univ _).mpr large
  exact ⟨T,by omega,hT⟩

/-- Thinning is also necessary. A failure would provide precisely the
inductive input to H4, with the global cap excluding its conclusion. -/
theorem necessary (sol : OMA.R_mo_396018_R1.H4) : H2 := by
  intro n hn N col sig realz chain edge cap _
  by_contra bad
  have conv := split_join N col sig
  apply cap
  apply (conv univ (n-2)).mp
  have h := sol n hn col sig realz
  have ih : ∀ S : Finset (Fin N), S.card = 2^(n-3)+1 → ∃ x y, edge S (n-3) x y := by
    intro S size
    by_contra no
    exact bad ⟨S,size,no⟩
  have out := h (by
    intro S size
    obtain ⟨T,sub,sz,poly⟩ := (conv S _).mpr (ih S size)
    exact ⟨T,sub,by omega,poly⟩)
  obtain ⟨T,sz,poly⟩ := out
  exact ⟨T,subset_univ _,by omega,poly⟩

end OMA.R_mo_396018_R1_H4_R1

