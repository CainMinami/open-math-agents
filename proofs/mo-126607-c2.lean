import OMAStatements.S_mo_126607_c2

namespace CentralCosets126607
variable {G : Type} [Group G] {I : Type}

private def extend (g : G) (f : I → G) (p : Bool × I) : G :=
  if p.1 then g * f p.2 else f p.2

private lemma preserve {t g : G} {f : I → G} (hg : Commute t g)
    (hf : ∀ i, Commute t (f i)) (p : Bool × I) : Commute t (extend g f p) := by
  unfold extend
  split
  · exact hg.mul_right (hf _)
  · exact hf _

private def proj (g : G) : G ⧸ Subgroup.center G := g

-- Left translation by g gives a disjoint copy since central factors
-- preserve commutation with the test element t.
private lemma doubleSet {t g : G} {f : I → G} (hg : ¬ Commute t g)
    (hf : ∀ i, Commute t (f i)) (hi : Function.Injective (proj ∘ f)) :
    Function.Injective (proj ∘ extend g f) := by
  have sep (i j : I) (e : proj (f i) = proj (g * f j)) : False := by
    have hc : Commute t ((f i)⁻¹ * (g * f j)) :=
      Subgroup.mem_center_iff.mp (QuotientGroup.eq.mp e) t
    apply hg
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
      ((hf i).mul_right hc).mul_right (hf j).inv_right
  rintro ⟨b,i⟩ ⟨c,j⟩ e
  cases b <;> cases c
  · exact congrArg (fun k => (false,k)) (hi e)
  · exact (sep i j e).elim
  · exact (sep j i e.symm).elim
  · change proj g * proj (f i) = proj g * proj (f j) at e
    exact congrArg (fun k => (true,k)) (hi (mul_left_cancel e))

private lemma outside {w : G} (hw : w ∉ Subgroup.center G) :
    ∃ z : G, ¬ Commute w z := by
  by_contra! h
  exact hw (Subgroup.mem_center_iff.mpr fun z => (h z).symm.eq)

private lemma bound {x y w : G} (h : ¬ Commute x y) (hw : w ∉ Subgroup.center G)
    (hx : Commute w x) (hy : Commute w y) :
    Nonempty (Fin 16 ↪ (G ⧸ Subgroup.center G)) := by
  obtain ⟨z,hz⟩ := outside hw
  let f : Unit → G := fun _ => 1
  have base (t : G) : ∀ i, Commute t (f i) := fun _ => Commute.one_right _
  have i₀ : Function.Injective (proj ∘ f) := fun _ _ _ => Subsingleton.elim _ _
  have i₁ := doubleSet (show ¬ Commute z w from fun e => hz e.symm) (base z) i₀
  have i₂ := doubleSet (show ¬ Commute y x from fun e => h e.symm)
    (preserve hy.symm (base y)) i₁
  have i₃ := doubleSet h (preserve (Commute.refl x) (preserve hx.symm (base x))) i₂
  have i₄ := doubleSet hz (preserve hy (preserve hx (preserve (Commute.refl w) (base w)))) i₃
  let e : (Bool × Bool × Bool × Bool × Unit) ≃ Fin 16 :=
    Fintype.equivFinOfCardEq (by simp)
  exact ⟨e.symm.toEmbedding.trans ⟨_, i₄⟩⟩

end CentralCosets126607

open CentralCosets126607

theorem OMA.solution : type_of% @OMA.S_mo_126607_c2.main := by
  intro G inst hne
  obtain ⟨a,b,hab⟩ := hne
  have ha : a ∉ Subgroup.center G := fun e => hab (Subgroup.mem_center_iff.mp e b).symm
  have hb : b ∉ Subgroup.center G := fun e => hab (Subgroup.mem_center_iff.mp e a)
  constructor
  · intro H
    constructor
    · intro x y
      have initial : ∃ u : G, u ∉ Subgroup.center G ∧ Commute u x ∧ Commute u y := by
        by_cases ex : x ∈ Subgroup.center G
        · by_cases ey : y ∈ Subgroup.center G
          · exact ⟨a,ha,Subgroup.mem_center_iff.mp ex a,Subgroup.mem_center_iff.mp ey a⟩
          · exact ⟨y,ey,Subgroup.mem_center_iff.mp ex y,Commute.refl _⟩
        · by_cases ey : y ∈ Subgroup.center G
          · exact ⟨x,ex,Commute.refl _,Subgroup.mem_center_iff.mp ey x⟩
          · exact H x y ex ey
      obtain ⟨u,hu,hx,hy⟩ := initial
      let C := Subgroup.centralizer ({u} : Set G)
      have mx : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hx.symm.eq
      have my : y ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hy.symm.eq
      by_cases hn : ∃ r s : C, r * s ≠ s * r
      · exact ⟨u,hu,mx,my,hn⟩
      push Not at hn
      obtain ⟨z,hz⟩ := outside hu
      obtain ⟨w,hw,wu,wz⟩ := H u z hu (fun e => hz (Subgroup.mem_center_iff.mp e u))
      have mw : w ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr wu
      refine ⟨w,hw,Subgroup.mem_centralizer_singleton_iff.mpr ?_,
        Subgroup.mem_centralizer_singleton_iff.mpr ?_,
        ⟨u,Subgroup.mem_centralizer_singleton_iff.mpr wu.symm⟩,
        ⟨z,Subgroup.mem_centralizer_singleton_iff.mpr wz.symm⟩,?_⟩
      · exact congrArg Subtype.val (hn ⟨x,mx⟩ ⟨w,mw⟩)
      · exact congrArg Subtype.val (hn ⟨y,my⟩ ⟨w,mw⟩)
      · exact fun e => hz (congrArg Subtype.val e)
    · obtain ⟨w,hw,hx,hy⟩ := H a b ha hb
      exact bound (x := a) (y := b) hab hw hx hy
  · intro H x y _ _
    obtain ⟨w,hw,hx,hy,_⟩ := H.1 x y
    exact ⟨w,hw,(Subgroup.mem_centralizer_singleton_iff.mp hx).symm,
      (Subgroup.mem_centralizer_singleton_iff.mp hy).symm⟩

