import OMAStatements.S_mo_150415_c2
open CategoryTheory HomotopicalAlgebra Limits CategoryTheory.MorphismProperty
open OMA.S_mo_150415_c2

namespace Mixed150415
variable {C : Type 1} [Category.{0} C]

lemma first (M : ModelCategory C) :
    IsWeakFactorizationSystem (Cof M ⊓ W M) (Fib M) := by
  change IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)
  infer_instance

lemma second (M : ModelCategory C) :
    IsWeakFactorizationSystem (Cof M) (Fib M ⊓ W M) := by
  change IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)
  infer_instance

lemma right_eq (A B : ModelCategory C) (hc : Cof B ≤ Cof A) :
    TestRight A B = (Cof A ⊓ W B).rlp := by
  have := first B
  have e := rlp_eq_of_wfs (Cof B ⊓ W B) (Fib B)
  apply le_antisymm
  · intro X Y p hp U V j hj
    by_cases h : Cof B j
    · have hbp : (Cof B ⊓ W B).rlp p := by rw [e]; exact hp.1
      exact hbp j ⟨h, hj.2⟩
    exact hp.2 j hj.1 hj.2 h
  · intro X Y p hp
    refine ⟨?_, fun _ _ j h w _ => hp j ⟨h, w⟩⟩
    rw [← e]
    exact fun _ _ j hj => hp j ⟨hc _ hj.1, hj.2⟩

lemma restrictFib (A B : ModelCategory C) (hw : W A ≤ W B) :
    (Cof A ⊓ W B).rlp ≤ Fib A := by
  have := first A
  rw [← rlp_eq_of_wfs (Cof A ⊓ W A) (Fib A)]
  exact fun _ _ p hp _ _ j hj => hp j ⟨hj.1, hw _ hj.2⟩

lemma necessary (A B L : ModelCategory C) (hf : Fib A ≤ Fib B)
    (hw : W A ≤ W B) (hc : Cof L = Cof A) (he : W B = W L) :
    FactorizationTest A B := by
  have h := first L
  rw [hc, ← he] at h
  have := h
  intro X Y f _ _
  let d := factorizationData (Cof A ⊓ W B) (Fib L) f
  have hp : (Cof A ⊓ W B).rlp d.p := by
    rw [rlp_eq_of_wfs _ (Fib L)]
    exact d.hp
  exact ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := d.hi
           hp := ⟨hf _ (restrictFib A B hw _ hp), fun _ _ j c w _ => hp j ⟨c,w⟩⟩ }⟩

lemma trivialRight (A B : ModelCategory C) (hw : W A ≤ W B) :
    (Cof A ⊓ W B).rlp ⊓ W B = Fib A ⊓ W A := by
  have := second A
  have := B.cm2
  have := A.cm3a
  have := A.cm3b
  apply le_antisymm
  · intro X Y f h
    let d := factorizationData (Cof A) (Fib A ⊓ W A) f
    have hi : W B d.i := (W B).of_postcomp d.i d.p (hw _ d.hp.2) (d.fac.symm ▸ h.2)
    have := h.1 d.i ⟨d.hi, hi⟩
    exact of_retract (RetractArrow.ofRightLiftingProperty d.fac) d.hp
  · intro X Y f h
    have hr : (Cof A).rlp f := by
      rw [rlp_eq_of_wfs _ (Fib A ⊓ W A)]
      exact h
    exact ⟨fun _ _ i hi => hr i hi.1, hw f h.2⟩

lemma fullFact (A B : ModelCategory C) (hc : Cof B ≤ Cof A)
    (hw : W A ≤ W B) (test : FactorizationTest A B) :
    HasFactorization (Cof A ⊓ W B) (Cof A ⊓ W B).rlp := by
  have := first A
  have := second A
  have := B.cm2
  have : (Cof A).IsStableUnderComposition := by
    rw [← llp_eq_of_wfs (Cof A) (Fib A ⊓ W A)]
    infer_instance
  constructor
  intro X Y f
  by_cases w : W B f
  · let d := factorizationData (Cof A) (Fib A ⊓ W A) f
    have hp := (trivialRight A B hw).ge d.p d.hp
    exact ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac
             hi := ⟨d.hi, (W B).of_postcomp d.i d.p hp.2 (d.fac.symm ▸ w)⟩
             hp := hp.1 }⟩
  · let d := factorizationData (Cof A ⊓ W A) (Fib A) f
    have hi : W B d.i := hw _ d.hi.2
    have hp : ¬ W B d.p := fun h => w (d.fac ▸ (W B).comp_mem _ _ hi h)
    obtain ⟨e⟩ := test d.p d.hp hp
    refine ⟨{ Z := e.Z, i := d.i ≫ e.i, p := e.p
              fac := by rw [Category.assoc, e.fac, d.fac]
              hi := ⟨(Cof A).comp_mem _ _ d.hi.1 e.hi.1, (W B).comp_mem _ _ hi e.hi.2⟩
              hp := ?_ }⟩
    rw [← right_eq A B hc]
    exact e.hp

lemma mixed (A B : ModelCategory C) (hc : Cof B ≤ Cof A)
    (hw : W A ≤ W B) (test : FactorizationTest A B) :
    ∃ M : ModelCategory C, Cof M = Cof A ∧ W M = W B := by
  have := fullFact A B hc hw test
  have := A.cm3c
  have := B.cm3a
  have h₁ : IsWeakFactorizationSystem (Cof A ⊓ W B) (Cof A ⊓ W B).rlp :=
    IsWeakFactorizationSystem.mk' _ _ (fun i _ hi hp => hp i hi)
  have h₂ : IsWeakFactorizationSystem (Cof A) ((Cof A ⊓ W B).rlp ⊓ W B) := by
    rw [trivialRight A B hw]
    exact second A
  exact ⟨@ModelCategory.mk' C _ ⟨(Cof A ⊓ W B).rlp⟩ A.categoryWithCofibrations
    B.categoryWithWeakEquivalences A.cm1a A.cm1b B.cm2 h₂ h₁, rfl, rfl⟩

end Mixed150415
open Mixed150415

theorem OMA.solution : type_of% @OMA.S_mo_150415_c2.main := by
  intro C inst lim colim A B L hc hf hw loc
  obtain ⟨cl, _, incl, universal⟩ := loc
  refine ⟨necessary A B L hf hw cl, fun test => ?_⟩
  obtain ⟨M, cm, wm⟩ := mixed A B hc hw test
  have q : PreservesQuillenClasses A M (𝟭 C) := by
    unfold PreservesQuillenClasses
    rw [cm, wm]
    exact fun _ _ i hi => ⟨hi, hw i⟩
  have u := universal C M (𝟭 C) (𝟭 C) Adjunction.id q
    (by rw [wm]; exact fun _ _ _ h _ _ => h)
  unfold PreservesQuillenClasses at u
  rw [wm] at u
  have := second A
  have := L.cm2
  have := B.cm2
  refine le_antisymm incl ?_
  intro X Y f h
  let d := factorizationData (Cof A) (Fib A ⊓ W A) f
  have hp := hw _ d.hp.2
  have hi := (W L).of_postcomp d.i d.p (incl _ hp) (d.fac.symm ▸ h)
  have ci : Cof L d.i := by rw [cl]; exact d.hi
  rw [← d.fac]
  exact (W B).comp_mem _ _ ((u d.i ci).2 hi) hp
