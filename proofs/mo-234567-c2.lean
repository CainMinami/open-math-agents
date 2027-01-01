import OMAStatements.S_mo_234567_c2
open CategoryTheory Opposite OMA.S_mo_234567_c2

namespace OMA.S_mo_234567_c2
variable {X : Type} [TopologicalSpace X] {k : ℕ} {D : Fin (k+1) → Set X}

private theorem overlap (hm : Monotone D) (B C : Patch D) (h : B.stage ≤ C.stage) :
    ∃ W : Patch D, W.stage = B.stage ∧ W.carrier = B.carrier ∩ C.carrier ∧
      W ≤ B ∧ W ≤ C := by
  obtain ⟨U, hu, eu⟩ := B.relOpen
  obtain ⟨V, hv, ev⟩ := C.relOpen
  have ho : ∃ O, IsOpen O ∧ B.carrier ∩ C.carrier = D B.stage ∩ O := by
    refine ⟨U ∩ V, hu.inter hv, ?_⟩
    rw [eu, ev]
    exact Set.ext fun x => ⟨fun p => ⟨p.1.1, p.1.2, p.2.2⟩,
      fun p => ⟨⟨p.1, p.2.1⟩, hm h p.1, p.2.2⟩⟩
  exact ⟨⟨B.stage, _, ho⟩, rfl, rfl, ⟨le_rfl, Set.inter_subset_left⟩,
    ⟨h, Set.inter_subset_right⟩⟩

private def topology (hm : Monotone D) : GrothendieckTopology (Patch D) where
  sieves A := {S | Covers A S.arrows}
  top_mem' A x hx := ⟨A, 𝟙 _, rfl, hx, trivial⟩
  pullback_stable' := by
    intro A B S f hs x hx
    obtain ⟨C, g, ec, hc, hg⟩ := hs x ((leOfHom f).2 hx)
    obtain ⟨W, ew, e, wb, wc⟩ := overlap hm B C ((leOfHom f).1.trans ec.ge)
    refine ⟨W, homOfLE wb, ew, e.symm ▸ (show x ∈ B.carrier ∩ C.carrier from ⟨hx,hc⟩), ?_⟩
    change S.arrows (homOfLE wb ≫ f)
    rw [Subsingleton.elim (homOfLE wb ≫ f) (homOfLE wc ≫ g)]
    exact S.downward_closed hg _
  transitive' := by
    intro A S hs R hr x hx
    obtain ⟨B, f, eb, hb, hf⟩ := hs x hx
    obtain ⟨C, g, ec, hc, hg⟩ := hr hf x hb
    exact ⟨C, g ≫ f, ec.trans eb, hc, hg⟩

private theorem forwardDir (hm : Monotone D) (P : (Patch D)ᵒᵖ ⥤ Type)
    (hp : Presieve.IsSheaf (topology hm) P) : Stagewise P := by
  intro A R same cov x hx
  have hc : Sieve.generate R ∈ topology hm A := by
    intro a ha
    obtain ⟨B,f,e,h,hf⟩ := cov a ha
    exact ⟨B,f,e,h,Sieve.le_generate R B f hf⟩
  apply hp.isSheafFor R hc x
  intro B C Z u v f g hf hg _
  obtain ⟨W,ew,e,wb,wc⟩ := overlap hm B C ((same f hf).trans (same g hg).symm).le
  have zw : Z ≤ W := by
    refine ⟨(leOfHom u).1.trans ew.ge, ?_⟩
    rw [e]
    exact Set.subset_inter (leOfHom u).2 (leOfHom v).2
  have he := hx (homOfLE wb) (homOfLE wc) hf hg (ew.trans (same f hf))
  have ht := congrArg (fun a => P.map (homOfLE zw).op a) he
  simp only [← Functor.map_comp_apply, ← op_comp] at ht
  rw [Subsingleton.elim (homOfLE zw ≫ homOfLE wb) u,
      Subsingleton.elim (homOfLE zw ≫ homOfLE wc) v] at ht
  exact ht

private def sliceR {A : Patch D} (S : Sieve A) : Presieve A :=
  fun B f => B.stage = A.stage ∧ S.arrows f

private theorem sliceGlue (P : (Patch D)ᵒᵖ ⥤ Type) (hp : Stagewise P)
    {A : Patch D} (S : Sieve A) (hs : Covers A S.arrows) :
    Presieve.IsSheafFor P (sliceR S) := by
  have hc : Covers A (sliceR S) := by
    intro a ha
    obtain ⟨B,f,e,h,hf⟩ := hs a ha
    exact ⟨B,f,e,h,e,hf⟩
  intro x hx
  apply hp A _ (fun _ _ h => h.1) hc x
  intro B C W u v f g hf hg _
  exact hx u v hf hg (Subsingleton.elim _ _)

private theorem backwardDir (hm : Monotone D) (P : (Patch D)ᵒᵖ ⥤ Type)
    (hp : Stagewise P) : Presieve.IsSheaf (topology hm) P := by
  intro A S hs x hx
  have sub : sliceR S ≤ S.arrows := fun _ _ h => h.2
  obtain ⟨t, ht, uniq⟩ := sliceGlue P hp S hs _ (hx.restrict sub)
  refine ⟨t, ?_, fun y hy => uniq y (fun _ f h => hy f h.2)⟩
  intro B f hf
  let T := Sieve.generate (sliceR S)
  have hc : T ∈ topology hm A := by
    intro a ha
    obtain ⟨C,g,e,h,hg⟩ := hs a ha
    exact ⟨C,g,e,h,Sieve.le_generate (sliceR S) C g ⟨e,hg⟩⟩
  apply (sliceGlue P hp (T.pullback f) ((topology hm).pullback_stable f hc)).isSeparatedFor.ext
  intro W u hu
  have mem : (Sieve.generate (sliceR S)).arrows (u ≫ f) := hu.2
  obtain ⟨C,v,g,hg,eq⟩ := mem
  have hv := ht g hg
  change P.map g.op t = x g hg.2 at hv
  rw [← Functor.map_comp_apply, ← op_comp, ← eq, op_comp,
    Functor.map_comp_apply, hv]
  exact (hx v u hg.2 hf eq)

end OMA.S_mo_234567_c2

theorem OMA.solution : type_of% @OMA.S_mo_234567_c2.main := by
  intro X inst k D hm htop
  refine ⟨?_, ?_, ?_⟩
  · intro U
    constructor
    · intro hu
      exact ⟨⟨Fin.last k,U,⟨U,hu,by rw [htop, Set.univ_inter]⟩⟩,rfl,rfl⟩
    · rintro ⟨A,ha,rfl⟩
      obtain ⟨V,hv,e⟩ := A.relOpen
      rw [e, ha, htop, Set.univ_inter]
      exact hv
  · intro A
    obtain ⟨U,hu,e⟩ := A.relOpen
    refine ⟨⟨Fin.last k,U,⟨U,hu,by rw [htop, Set.univ_inter]⟩⟩,rfl,hu,
      ⟨Fin.le_last _, ?_⟩,e⟩
    exact e.le.trans Set.inter_subset_right
  · refine ⟨topology hm, fun _ _ => Iff.rfl, ?_⟩
    intro F
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ F (forget AddCommGrpCat),
      isSheaf_iff_isSheaf_of_type]
    exact ⟨forwardDir hm _, backwardDir hm _⟩
