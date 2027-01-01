import OMAStatements.S_mo_228113_c2
open OMA.S_mo_228113_c2

namespace OMA.S_mo_228113_c2
variable {X C : Type} {r : X → C → Prop} {j : X → C} {p : X → X → X}

private theorem representation {B : Ops X C} (L : B.Laws j) (e : B.incidence = r) :
    (∀ x a b, r x (B.meet a b) ↔ r x a ∧ r x b) ∧
    (∀ x a, r x (B.neg a) ↔ ¬ r x a) ∧
    (∀ x, ¬ r x B.zero) ∧
    (∀ x y, r x (B.atom y) ↔ x = y) := by
  subst r
  have atom (x : X) := (L.atoms (B.atom x)).mpr ⟨x, rfl⟩
  have empty (x : X) : ¬ B.incidence x B.zero := by
    unfold Ops.incidence Ops.below
    rw [L.bottom]
    exact Ne.symm (atom x).1
  have inter (x : X) (a b : C) : B.incidence x (B.meet a b) ↔
      B.incidence x a ∧ B.incidence x b := by
    unfold Ops.incidence Ops.below
    have left (u v : C) (h : B.meet (B.atom x) (B.meet u v) = B.atom x) :
        B.meet (B.atom x) u = B.atom x := by
      rw [← h, L.assoc, L.comm (B.meet u v) u, ← L.assoc u u, L.idem]
    constructor
    · intro h
      exact ⟨left a b h, left b a (by rw [L.comm b]; exact h)⟩
    · rintro ⟨h,k⟩
      rw [← L.assoc, h, k]
  refine ⟨inter, ?_, empty, ?_⟩
  · intro x a
    constructor
    · intro h k
      have w := (inter x a (B.neg a)).mpr ⟨k,h⟩
      rw [L.disjoint] at w
      exact empty x w
    · intro h
      have m : B.below (B.meet (B.atom x) a) (B.atom x) := by
        unfold Ops.below
        rw [L.comm (B.meet _ _), ← L.assoc, L.idem]
      rcases (atom x).2 _ m with hz | he
      · have top (b : C) : B.join b (B.neg b) = B.neg B.zero := by
          unfold Ops.join
          rw [L.disjoint]
        have ht := L.absorb (B.atom x) (B.neg (B.atom x))
        rw [top, ← top a, L.distr, hz] at ht
        have hj (c : C) : B.join B.zero c = c := by
          have t := L.absorb (B.neg c) (B.neg (B.neg c))
          rw [top, L.comm] at t
          unfold Ops.join
          rw [t, L.invol]
        rw [hj] at ht
        exact ht
      · exact (h he).elim
  · intro x y
    constructor
    · intro h
      exact L.distinct (((atom y).2 _ h).resolve_left (atom x).1)
    · rintro rfl
      exact L.idem _

private theorem expandModel (H : NBGInacc r j p) :
    ∃! B : Ops X C, Mereology B j p ∧ B.incidence = r := by
  classical
  choose m hm using H.inter
  choose n hn using H.compl
  have singles (x : X) : ∃ a, ∀ y, r y (j a) ↔ y = x := by
    obtain ⟨a, ha⟩ := H.pair x x
    exact ⟨a, fun y => (ha y).trans (by tauto)⟩
  choose s hs using singles
  obtain ⟨i, ⟨z, _, hz⟩, _⟩ := H.infinity
  let B : Ops X C := ⟨m, n, j z, fun x => j (s x)⟩
  have meet (x : X) (a b : C) : r x (B.meet a b) ↔ r x a ∧ r x b := hm a b x
  have neg (x : X) (a : C) : r x (B.neg a) ↔ ¬ r x a := hn a x
  have zero (x : X) : ¬ r x B.zero := hz x
  have atom (x y : X) : r x (B.atom y) ↔ x = y := hs y x
  have join (x : X) (a b : C) : r x (B.join a b) ↔ r x a ∨ r x b := by
    unfold Ops.join
    rw [neg, meet, neg, neg]
    tauto
  have le (a b : C) : B.below a b ↔ ∀ x, r x a → r x b := by
    constructor
    · intro h x hx
      exact ((meet x a b).mp (show r x (B.meet a b) from
        (show B.meet a b = a from h).symm ▸ hx)).2
    · intro h
      exact H.ext _ _ fun x => (meet x a b).trans (and_iff_left_of_imp (h x))
  have inc : B.incidence = r := by
    funext x a
    apply propext
    unfold Ops.incidence
    simp only [le, atom]
    simp
  have member (a : C) (h : a ≠ B.zero) : ∃ x, r x a := by
    by_contra! hn'
    exact h (H.ext _ _ fun x => iff_of_false (hn' x) (zero x))
  refine ⟨B, ⟨⟨?_, by rw [inc]; exact H⟩, inc⟩, ?_⟩
  · constructor
    · intros; apply H.ext; intro; simp only [meet]; tauto
    · intros; apply H.ext; intro; simp only [meet]; tauto
    · intros; apply H.ext; intro; simp only [meet]; tauto
    · intros; apply H.ext; intro; simp only [neg]; tauto
    · intros; apply H.ext; intro; simp only [meet, join]; tauto
    · intros; apply H.ext; intro; simp only [meet, join]; tauto
    · intros; apply H.ext; intro; simp only [meet, neg, zero]; tauto
    · intros; apply H.ext; intro; simp only [meet, zero]; tauto
    · rw [inc]; exact member
    · intro a
      constructor
      · intro h
        obtain ⟨x,hx⟩ := member a h.1
        have hne : B.atom x ≠ B.zero := by
          intro he
          apply zero x
          rw [← he]
          exact (atom x x).mpr rfl
        exact ⟨x, (h.2 _ (show B.incidence x a by rw [inc]; exact hx)).resolve_left hne⟩
      · rintro ⟨x,rfl⟩
        constructor
        · intro he
          apply zero x
          rw [← he]
          exact (atom x x).mpr rfl
        · intro b hb
          by_cases h : b = B.zero
          · exact Or.inl h
          obtain ⟨y,hy⟩ := member b h
          have e := (atom y x).mp ((le _ _).mp hb y hy)
          subst y
          right
          apply H.ext
          intro t
          exact ⟨(le _ _).mp hb t, fun ht => (atom t x).mp ht ▸ hy⟩
    · intro x y h
      apply (atom x y).mp
      rw [← h]
      exact (atom x x).mpr rfl
    · exact fun x => ⟨s x, rfl⟩
    · intro a x h
      obtain ⟨y,hy⟩ := H.restrict x a
      refine ⟨y, H.ext _ _ fun t => ?_⟩
      rw [hy]
      exact ⟨fun ha => ⟨(le _ _).mp h t ha, ha⟩, And.right⟩
    · intro x y
      obtain ⟨a,ha⟩ := H.pair x y
      obtain ⟨b,hb⟩ := H.union a
      refine ⟨b, H.ext _ _ fun t => ?_⟩
      rw [join, hb]
      constructor
      · rintro (hx | hy)
        · exact ⟨x, (ha x).mpr (.inl rfl), hx⟩
        · exact ⟨y, (ha y).mpr (.inr rfl), hy⟩
      · rintro ⟨u,hu,ht⟩
        rcases (ha u).mp hu with rfl | rfl
        · exact .inl ht
        · exact .inr ht
    · intro x h
      have allx (y : X) : r y (j x) := by rw [h, neg]; exact zero y
      obtain ⟨u,hu⟩ := H.pair x x
      have self : r x (j x) := allx x
      obtain ⟨v,hv,hd⟩ := H.foundation u ⟨x,(hu x).mpr (.inl rfl)⟩
      have ev : v = x := ((hu v).mp hv).elim id id
      subst v
      exact hd x self ((hu x).mpr (.inl rfl))
  · rintro D ⟨⟨L,_⟩,e⟩
    obtain ⟨dm,dn,dz,da⟩ := representation L e
    have em : D.meet = B.meet := by
      funext a b
      exact H.ext _ _ fun x => (dm x a b).trans (meet x a b).symm
    have en : D.neg = B.neg := by
      funext a
      exact H.ext _ _ fun x => (dn x a).trans (neg x a).symm
    have ez : D.zero = B.zero := H.ext _ _ fun x => iff_of_false (dz x) (zero x)
    have ea : D.atom = B.atom := by
      funext y
      exact H.ext _ _ fun x => (da x y).trans (atom x y).symm
    change Ops.mk D.meet D.neg D.zero D.atom = B
    rw [em, en, ez, ea]

end OMA.S_mo_228113_c2

theorem OMA.solution : type_of% @OMA.S_mo_228113_c2.main := by
  refine ⟨⟨?_, ?_⟩, fun _ _ _ _ _ h => expandModel h⟩
  · rintro ⟨X,C,j,p,B,_,h⟩
    exact ⟨X,C,j,p,B.incidence,h⟩
  · rintro ⟨X,C,j,p,r,h⟩
    obtain ⟨B,hB,_⟩ := expandModel h
    exact ⟨X,C,j,p,B,hB.1⟩
