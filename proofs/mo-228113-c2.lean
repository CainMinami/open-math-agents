import OMAStatements.S_mo_228113_c2

namespace OMA.S_mo_228113_c2

private theorem expandModel {X C : Type} {r : X → C → Prop} {j : X → C} {p : X → X → X}
    (H : NBGInacc r j p) : ∃! B : Ops X C, Mereology B j p ∧ B.incidence = r := by
  choose m hm using H.inter
  choose n hn using H.compl
  choose s hs using fun x => H.pair x x
  obtain ⟨_, ⟨z, _, hz⟩, _⟩ := H.infinity
  let B : Ops X C := ⟨m, n, j z, fun x => j (s x)⟩
  have atom x y : r x (B.atom y) ↔ x = y := (hs y x).trans or_self_iff
  have ne0 x : B.atom x ≠ B.zero := fun h => hz x (h ▸ (atom x x).mpr rfl : r x B.zero)
  have le a b : B.below a b ↔ ∀ x, r x a → r x b :=
    ⟨fun h x hx => ((hm a b x).mp (h.symm ▸ hx : r x (B.meet a b))).2,
      fun h => H.ext _ _ fun x => (hm a b x).trans (and_iff_left_of_imp (h x))⟩
  have inc : B.incidence = r := by
    funext x a
    simp [Ops.incidence, le, atom]
  have member a (h : a ≠ B.zero) : ∃ x, r x a :=
    not_forall_not.mp fun k => h (H.ext _ _ fun x => iff_of_false (k x) (hz x))
  refine ⟨B, ⟨⟨?_, by rwa [inc]⟩, inc⟩, ?_⟩
  · constructor
    iterate 8 intros; apply H.ext; intro; simp only [B, Ops.join, hm, hn, hz]; tauto
    · rwa [inc]
    · refine fun a => ⟨fun h => ?_, ?_⟩
      · obtain ⟨x,hx⟩ := member a h.1
        exact ⟨x, (h.2 _ ((le _ _).mpr fun t ht => (atom t x).mp ht ▸ hx)).resolve_left (ne0 x)⟩
      · rintro ⟨x,rfl⟩
        refine ⟨ne0 x, fun b hb => or_iff_not_imp_left.mpr fun h => ?_⟩
        obtain ⟨y,hy⟩ := member b h
        obtain rfl := (atom y x).mp ((le _ _).mp hb y hy)
        exact H.ext _ _ fun t => ⟨(le _ _).mp hb t, fun ht => (atom t _).mp ht ▸ hy⟩
    · exact fun x y h => (atom x y).mp (h ▸ (atom x x).mpr rfl)
    · exact fun x => ⟨s x, rfl⟩
    · intro a x h
      obtain ⟨y,hy⟩ := H.restrict x a
      exact ⟨y, H.ext _ _ fun t => ((hy t).trans (and_iff_right_of_imp ((le _ _).mp h t))).symm⟩
    · intro x y
      obtain ⟨a,ha⟩ := H.pair x y
      obtain ⟨b,hb⟩ := H.union a
      refine ⟨b, H.ext _ _ fun t => ?_⟩
      simp [B, Ops.join, hn, hm, hb, ha _, ← not_or]
    · intro x h
      obtain ⟨v,hv,hd⟩ := H.foundation (s x) ⟨x,(atom x x).mpr rfl⟩
      obtain rfl := (atom v x).mp hv
      exact hd _ (by rw [h]; exact (hn _ _).2 (hz _)) hv
  · rintro D ⟨⟨L,_⟩,rfl⟩
    let : Min C := ⟨D.meet⟩
    let := SemilatticeInf.mk' L.comm L.assoc L.idem
    have le' (u v : C) : D.meet u v = u ↔ u ≤ v := inf_eq_left
    have atomD x := (L.atoms (D.atom x)).mpr ⟨x, rfl⟩
    have inter x a b : D.incidence x (D.meet a b) ↔ D.incidence x a ∧ D.incidence x b := by
      simp only [Ops.incidence, Ops.below, le']
      exact le_inf_iff
    have empty x : ¬ D.incidence x D.zero := fun h => (atomD x).1 (h.symm.trans (L.bottom _))
    have negD x a : D.incidence x (D.neg a) ↔ ¬ D.incidence x a := by
      refine ⟨fun h k => empty x (L.disjoint a ▸ (inter x a _).mpr ⟨k,h⟩), fun h => ?_⟩
      have m b : D.meet (D.atom x) b = D.zero ∨ D.meet (D.atom x) b = D.atom x :=
        (atomD x).2 _ ((le' _ _).mpr inf_le_left)
      have top b : D.join b (D.neg b) = D.neg D.zero := by rw [Ops.join, L.disjoint]
      have t := L.absorb (D.atom x) (D.neg (D.atom x))
      rw [top, ← top a, L.distr, (m a).resolve_right h] at t
      refine (m _).resolve_left fun k => (atomD x).1 ?_
      rw [← t, k, Ops.join, L.idem, L.invol]
    cases D
    simp only [B, Ops.mk.injEq]
    exact ⟨funext₂ fun a b => H.ext _ _ fun x => (inter x a b).trans (hm a b x).symm,
      funext fun a => H.ext _ _ fun x => (negD x a).trans (hn a x).symm,
      H.ext _ _ fun x => iff_of_false (empty x) (hz x),
      funext fun y => H.ext _ _ fun x => ⟨fun h => (atom x y).2 (L.distinct (((atomD y).2 _ h).resolve_left (atomD x).1)),
        fun h => (atom x y).1 h ▸ L.idem _⟩⟩

end OMA.S_mo_228113_c2

theorem OMA.solution : type_of% @OMA.S_mo_228113_c2.main := by
  exact ⟨⟨fun ⟨X,C,j,p,B,_,h⟩ => ⟨X,C,j,p,B.incidence,h⟩, fun ⟨X,C,j,p,_,h⟩ =>
    let ⟨B,hB,_⟩ := S_mo_228113_c2.expandModel h
    ⟨X,C,j,p,B,hB.1⟩⟩, fun _ _ _ _ _ => S_mo_228113_c2.expandModel⟩
