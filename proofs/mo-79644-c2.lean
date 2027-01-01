import OMAStatements.S_mo_79644_c2

open FirstOrder Filter
open OMA.S_mo_79644_c2

namespace OrderCriterion

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℕ]

private theorem necessary (hom : L.IsUltrahomogeneous ℕ)
    (h : Orders L Set.univ) : CycleTest L := by
  classical
  obtain ⟨r, irr, tr, tot, inv⟩ := h
  intro F
  let E := (F ∪ F.image Prod.swap).filter (fun p => r p.1 p.2)
  refine ⟨E, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x y hxy ne
    rcases tot x y ne with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxy, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(x,y), hxy, rfl⟩), h⟩)
  · have edge : ∀ u v, Copies L E u v → r u v := by
      rintro _ _ ⟨S, fg, f, a, b, hab, rfl, rfl⟩
      obtain ⟨g, rfl⟩ := hom S fg f
      exact (inv g (Set.mem_univ _) a.val b.val).mp (Finset.mem_filter.mp hab).2
    have path : ∀ u v, Relation.TransGen (Copies L E) u v → r u v := by
      intro u v h
      induction h with
      | single e => exact edge _ _ e
      | tail _ e ih => exact tr _ _ _ ih (edge _ _ e)
    exact fun x h => irr x (path x x h)

private theorem seed (L : FirstOrder.Language.{0,0}) [L.Structure ℕ]
    {E : Finset (ℕ × ℕ)} {x y : ℕ} (h : (x,y) ∈ E) :
    Relation.TransGen (Copies L E) x y := by
  let S := FirstOrder.Language.Substructure.closure L ({x,y} : Set ℕ)
  have sub : ({x,y} : Set ℕ) ⊆ (S : Set ℕ) :=
    FirstOrder.Language.Substructure.subset_closure
  exact .single ⟨S, FirstOrder.Language.Substructure.fg_closure (by simp),
    S.subtype, ⟨x, sub (by simp)⟩, ⟨y, sub (by simp)⟩, h, rfl, rfl⟩

private theorem movePath (g : ℕ ≃[L] ℕ) {E : Finset (ℕ × ℕ)} {x y : ℕ}
    (h : Relation.TransGen (Copies L E) x y) :
    Relation.TransGen (Copies L E) (g x) (g y) := by
  have step : ∀ u v, Copies L E u v → Copies L E (g u) (g v) := by
    rintro _ _ ⟨S, fg, f, a, b, hab, rfl, rfl⟩
    exact ⟨S, fg, g.toEmbedding.comp f, a, b, hab, rfl, rfl⟩
  exact Relation.TransGen.lift (r := Copies L E) (p := Copies L E) g step x y h

private theorem sufficient (h : CycleTest L) : Orders L Set.univ := by
  classical
  unfold CycleTest at h
  choose E facts using h
  let U := Ultrafilter.of (atTop : Filter (Finset (ℕ × ℕ)))
  let P := fun F => Relation.TransGen (Copies L (E F))
  let r := fun x y => ∀ᶠ F in (U : Filter _), P F x y
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨F, hf⟩ := (show ∀ᶠ F in (U : Filter _), P F x x from hx).exists
    exact (facts F).2.2 x hf
  · intro x y z hxy hyz
    unfold r at *
    exact (hxy.and hyz).mono fun _ hp => hp.1.trans hp.2
  · intro x y ne
    unfold r
    apply Ultrafilter.eventually_or.mp
    have large : ∀ᶠ F in (U : Filter _), ({(x,y)} : Finset (ℕ × ℕ)) ≤ F :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    apply large.mono
    intro F hf
    exact ((facts F).2.1 x y (hf (by simp)) ne).imp (seed L) (seed L)
  · intro g _ x y
    unfold r
    constructor
    · exact fun hx => hx.mono fun _ hp => movePath g hp
    · intro hx
      exact hx.mono fun _ hp => by simpa using movePath g.symm hp

private theorem denseOrders (D : Set (ℕ ≃[L] ℕ)) (hd : @Dense _ (pointwise L) D) :
    Orders L D ↔ Orders L Set.univ := by
  let _ := pointwise L
  constructor
  · rintro ⟨r, irr, tr, tot, inv⟩
    refine ⟨r, irr, tr, tot, ?_⟩
    intro g _ x y
    have c : Continuous (fun f : ℕ ≃[L] ℕ => fun i : ℕ => f i) :=
      continuous_induced_dom
    have op (i : ℕ) : IsOpen {f : ℕ ≃[L] ℕ | f i = g i} :=
      (isOpen_discrete ({g i} : Set ℕ)).preimage ((continuous_apply i).comp c)
    obtain ⟨f, ⟨hx, hy⟩, hf⟩ := mem_closure_iff.mp (hd g) _ ((op x).inter (op y)) ⟨rfl, rfl⟩
    change f x = g x at hx
    change f y = g y at hy
    rw [← hx, ← hy]
    exact inv f hf x y
  · rintro ⟨r, irr, tr, tot, inv⟩
    exact ⟨r, irr, tr, tot, fun g _ => inv g (Set.mem_univ g)⟩

end OrderCriterion

theorem OMA.solution : type_of% @OMA.S_mo_79644_c2.main := by
  intro L M hom
  exact ⟨⟨OrderCriterion.necessary hom, OrderCriterion.sufficient⟩, OrderCriterion.denseOrders⟩
