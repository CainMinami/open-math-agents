import OMAStatements.S_mo_385388

/-!
# Martin's Maximum and the two forms of Chang's conjecture

Source: https://mathoverflow.net/questions/385388
Credit: @winsid96

Both questions reduce to universe zero. We transport Boolean club values along
order isomorphisms to descend Martin's Maximum. At a common reflection ordinal
we intersect the clubs for each arity, prove that the order type is unchanged,
and lift the witness to obtain both conclusions in the original universe.
The stationary principle and the common reflection ordinal remain hypotheses.
-/

namespace OMA.R_mo_385388_R1
open OMA.S_mo_385388 Cardinal Set Order
universe u v

section

theorem segmentIso {α : Ordinal.{0}} {β : Ordinal.{u}} (h : Ordinal.lift.{u} α = β) :
    ∃ E : Below α ≃o Below β, ∀ a, (E a).val = Ordinal.lift.{u} a.val := by
  subst β
  let F : Below α → Below (Ordinal.lift.{u} α) :=
    fun a => ⟨Ordinal.lift a.val, Ordinal.lift_lt.mpr a.property⟩
  have hm : StrictMono F := fun _ _ h => Ordinal.lift_lt.mpr h
  have hs : Function.Surjective F := by
    intro b
    obtain ⟨a, h, ha⟩ := Ordinal.lt_lift_iff.mp b.property
    exact ⟨⟨a,h⟩, Subtype.ext ha⟩
  exact ⟨StrictMono.orderIsoOfSurjective F hm hs, fun _ => rfl⟩

theorem oneIso : ∃ E : Below omegaOne.{0} ≃o Below omegaOne.{u},
    ∀ a, (E a).val = Ordinal.lift.{u} a.val := by
  apply segmentIso
  simp [omegaOne]

theorem twoIso : ∃ E : Below omegaTwo.{0} ≃o Below omegaTwo.{u},
    ∀ a, (E a).val = Ordinal.lift.{u} a.val := by
  apply segmentIso
  simp [omegaTwo]

theorem closedPull {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    (E : A ≃o B) {S : Set B} (h : DirSupClosed S) : DirSupClosed (E ⁻¹' S) := by
  intro d hd hn _ a ha
  apply h (d := E '' d) _ (hn.image E) (DirectedOn.of_linearOrder _) (E.isLUB_image'.mpr ha)
  rintro _ ⟨x,hx,rfl⟩
  exact hd hx

theorem stationaryPull {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    (E : A ≃o B) {S : Set B} (h : IsStationary S) : IsStationary (E ⁻¹' S) := by
  intro T hT
  have hC : IsClub (E.symm ⁻¹' T) := by
    refine ⟨closedPull E.symm hT.dirSupClosed, fun b => ?_⟩
    obtain ⟨a, ha, hb⟩ := hT.isCofinal (E.symm b)
    exact ⟨E a, by simpa, E.symm_apply_le.mp hb⟩
  obtain ⟨b,hb,hbt⟩ := h hC
  exact ⟨E.symm b, by simpa, hbt⟩

theorem orderLiftAlgebra (B : Type) [CompleteBooleanAlgebra B] :
    ∃ (C : Type u) (_ : CompleteBooleanAlgebra C), Nonempty (B ≃o C) := by
  let _ : CompleteBooleanAlgebra (ULift.{u} B) :=
    { (inferInstance : CompleteLattice (ULift.{u} B)) with
      compl := fun x => ⟨x.downᶜ⟩
      sdiff := fun x y => ⟨x.down ⊓ y.downᶜ⟩
      himp := fun x y => ⟨y.down ⊔ x.downᶜ⟩
      sdiff_eq := fun _ _ => rfl
      himp_eq := fun _ _ => rfl
      le_sup_inf := fun a b c => DistribLattice.le_sup_inf a.down b.down c.down
      inf_compl_le_bot := fun a => BooleanAlgebra.inf_compl_le_bot a.down
      top_le_sup_compl := fun a => BooleanAlgebra.top_le_sup_compl a.down }
  exact ⟨ULift.{u} B, inferInstance, ⟨ULift.orderIso.symm⟩⟩

end

section

/-- Cofinality of a name commutes with reindexing and complete Boolean isomorphisms. -/
theorem cofinalTransport {B : Type} {C : Type u}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (F : C ≃o B) (E : Below omegaOne.{0} ≃o Below omegaOne.{u})
    (M : Below omegaOne.{u} → C) (δ : Ordinal.{0}) (γ : Ordinal.{u})
    (cut : ∀ a, a.val < δ ↔ (E a).val < γ) :
    F (cofinalValue M γ) = cofinalValue (fun a => F (M (E a))) δ := by
  unfold cofinalValue
  simp only [F.map_iInf, F.map_iSup]
  apply le_antisymm
  · apply le_iInf
    intro a
    apply iInf_le_of_le ⟨E a.val, (cut _).mp a.property⟩
    apply iSup_le
    rintro ⟨b,hb,hγ⟩
    obtain ⟨b,rfl⟩ := E.surjective b
    exact le_iSup_of_le ⟨b,E.lt_iff_lt.mp hb,(cut _).mpr hγ⟩ le_rfl
  · apply le_iInf
    rintro ⟨a,ha⟩
    obtain ⟨a,rfl⟩ := E.surjective a
    apply iInf_le_of_le ⟨a,(cut _).mpr ha⟩
    apply iSup_le
    rintro ⟨b,hb,hδ⟩
    exact le_iSup_of_le ⟨E b,E.lt_iff_lt.mpr hb,(cut _).mp hδ⟩ le_rfl

/-- Small Boolean algebras which preserve stationary subsets still do so after lifting. -/
theorem preserveTransport {B : Type} {C : Type u}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (F : C ≃o B) (E : Below omegaOne.{0} ≃o Below omegaOne.{u})
    (hE : ∀ a, (E a).val = Ordinal.lift.{u} a.val)
    (hB : PreservesStationarySets B) : PreservesStationarySets C := by
  intro S hS M
  let m := fun a => F (M (E a))
  apply F.le_iff_le.mp
  refine le_trans ?_ ((hB _ (stationaryPull E hS) m).trans ?_)
  · unfold clubValue
    rw [map_inf]
    apply inf_le_inf
    · exact le_of_eq (cofinalTransport F E M _ _ fun a =>
        iff_of_true a.property (E a).property)
    · rw [F.map_iInf]
      apply le_iInf
      rintro ⟨a,ha⟩
      have hne : (E a).val ≠ 0 := by
        intro hz
        apply ha
        exact Ordinal.lift_inj.{u}.mp (by rw [← hE, hz, Ordinal.lift_zero])
      apply iInf_le_of_le ⟨E a,hne⟩
      change F (_ᶜ ⊔ M (E a)) ≤ _
      rw [map_sup, map_compl', cofinalTransport F E M a.val (E a).val
        (fun b => E.lt_iff_lt.symm)]
  · rw [F.map_iSup]
    apply iSup_le
    intro a
    exact le_iSup_of_le ⟨E a.val,a.property⟩ le_rfl

theorem martinDown (h : MartinMaximum.{u}) : MartinMaximum.{0} := by
  intro B hB hN hp D hd
  obtain ⟨E,hE⟩ := oneIso.{u}
  obtain ⟨C,inst,⟨U⟩⟩ := orderLiftAlgebra.{u} B
  have _ : Nontrivial C := U.injective.nontrivial
  let F := U.symm
  let A := fun i => F ⁻¹' D (E.symm i)
  have hA : ∀ i, ∀ b : C, b ≠ ⊥ → ∃ c ∈ A i, c ≠ ⊥ ∧ c ≤ b := by
    intro i b hb
    obtain ⟨c,hc,hc',hle⟩ := hd (E.symm i) (F b) (by simpa using hb)
    refine ⟨F.symm c, ?_, ?_, F.symm_apply_le.mpr hle⟩
    · simpa [A] using hc
    · simpa using hc'
  obtain ⟨G,ht,hb,hu,hm,hi⟩ := h C (preserveTransport F E hE hp) A hA
  refine ⟨F.symm ⁻¹' G, by simpa, by simpa, ?_, ?_, ?_⟩
  · exact fun _ ha _ hab => hu _ ha _ (F.symm.monotone hab)
  · intro a ha b hb
    rw [mem_preimage, map_inf]
    exact hm _ ha _ hb
  · intro i
    obtain ⟨a,ha,hda⟩ := hi (E i)
    refine ⟨F a, by simpa, ?_⟩
    simpa [A] using hda

end

section

/-- The first uncountable ordinal has the same cofinality as its cardinal. -/
theorem oneCof : Order.cof (Below omegaOne.{0}) = ℵ_ 1 := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, omegaOne, isRegular_aleph_one.cof_ord]
  simp

theorem meetArity {δ : Ordinal.{0}} {T : ℕ → Set (Below δ)}
    (h : ∀ n, IsClub (T n)) (e : Below omegaOne.{0} ≃o ↥(T 0)) :
    IsClub (⋂ n, T n) ∧ Nonempty (Below omegaOne.{0} ≃o ↥(⋂ n, T n)) := by
  have hc : Order.cof (Below δ) = ℵ_ 1 := by
    rw [← Order.cof_eq_of_isCofinal (h 0).isCofinal, ← e.cof_congr]
    exact oneCof
  have hi : IsClub (⋂ n, T n) := by
    apply IsClub.iInter _ _ h
    · rw [hc]
      exact aleph0_lt_aleph_one.ne'
    · rw [hc]
      simp
  refine ⟨hi, ?_⟩
  have _ : IsRegularCardinalOrder ↥(T 0) := by
    constructor
    rw [← e.ordinalType_congr, ← e.cof_congr, oneCof]
    rw [Ordinal.type_lt_Iio]
    simp [omegaOne]
  let V : Set ↥(T 0) := Subtype.val ⁻¹' (⋂ n, T n)
  have hv : IsCofinal V := by
    intro a
    obtain ⟨b,hb,hab⟩ := hi.isCofinal a.val
    exact ⟨⟨b,mem_iInter.mp hb 0⟩,hb,hab⟩
  let f : ↥V → ↥(⋂ n, T n) := fun a => ⟨a.val.val, a.property⟩
  have hm : StrictMono f := fun _ _ h => h
  have hs : Function.Surjective f := by
    intro b
    exact ⟨⟨⟨b.val,mem_iInter.mp b.property 0⟩,b.property⟩,rfl⟩
  exact ⟨(e.trans (Order.enum V hv)).trans (StrictMono.orderIsoOfSurjective f hm hs)⟩

theorem belowUncountable {δ : Ordinal.{0}} {C : Set (Below δ)}
    (hc : IsClub C) (e : Below omegaOne.{0} ≃o C)
    (L : Below δ ≃o Below (Ordinal.lift.{u} δ)) :
    Order.cof (Below (Ordinal.lift.{u} δ)) ≠ ℵ₀ ∧
    Nonempty (Below (Ordinal.lift.{u} δ)) ∧ NoMaxOrder (Below (Ordinal.lift.{u} δ)) := by
  have hc₀ : Order.cof (Below δ) = ℵ_ 1 := by
    rw [← Order.cof_eq_of_isCofinal hc.isCofinal, ← e.cof_congr, oneCof]
  have hm : NoMaxOrder (Below omegaOne.{0}) :=
    (Cardinal.isSuccLimit_ord aleph0_lt_aleph_one.le).isSuccPrelimit.noMaxOrder_Iio
  have h₀ : 0 < omegaOne.{0} :=
    lt_of_le_of_ne bot_le (Cardinal.isSuccLimit_ord aleph0_lt_aleph_one.le).ne_bot.symm
  refine ⟨?_, ⟨L (e ⟨0,h₀⟩).val⟩, ⟨fun x => ?_⟩⟩
  · intro heq
    have ht := L.lift_cof_congr
    rw [hc₀, heq] at ht
    exact aleph0_lt_aleph_one.ne' (by simpa using ht)
  · obtain ⟨y,hy,hxy⟩ := hc.isCofinal (L.symm x)
    obtain ⟨b,hb⟩ := exists_gt (e.symm ⟨y,hy⟩)
    exact ⟨L (e b).val, L.symm_apply_lt.mp (hxy.trans_lt (e.symm_apply_lt.mp hb))⟩

end

section

/-- Ascent of a closed witness and its bounded range of colors through ordinal lifts. -/
theorem raiseWitness (f : Finset (Below omegaTwo.{u}) → Below omegaOne.{u})
    (E : Below omegaTwo.{0} ≃o Below omegaTwo.{u})
    (hE : ∀ a, (E a).val = Ordinal.lift.{u} a.val)
    (F : Below omegaOne.{0} ≃o Below omegaOne.{u}) {δ : Ordinal.{0}}
    (hd : δ ≤ omegaTwo.{0}) (C : Set (Below δ)) (hc : IsClub C)
    (e : Below omegaOne.{0} ≃o ↥C)
    (hr : ((fun s => F.symm (f (Finset.map E.toEquiv.toEmbedding s))) ''
      {s | ∀ a ∈ s, a.val ∈ Subtype.val '' C}).Countable) :
    ∃ (X : Set (Below omegaTwo.{u})) (γ : Ordinal.{u}),
      Nonempty (Below omegaOne.{u} ≃o ↥X) ∧
      IsLUB (Subtype.val '' X) γ ∧
      IsClub ((Subtype.val : Below γ → _) ⁻¹' (Subtype.val '' X)) ∧
      Order.cof (Below γ) ≠ ℵ₀ ∧ Nonempty (Below γ) ∧
      (f '' {s | ∀ a ∈ s, a ∈ X}).Countable := by
  classical
  let γ := Ordinal.lift.{u} δ
  obtain ⟨L,hL⟩ := segmentIso (show Ordinal.lift.{u} δ = γ from rfl)
  obtain ⟨hcf,hn,hm⟩ := belowUncountable hc e L
  let j : Below δ → Below omegaTwo.{0} := fun a => ⟨a.val, a.property.trans_le hd⟩
  let k := E ∘ j
  let X := k '' C
  have hk (a : Below δ) : (k a).val = (L a).val := (hE (j a)).trans (hL a).symm
  let g : ↥C → ↥X := fun a => ⟨k a.val, mem_image_of_mem _ a.property⟩
  have hg : StrictMono g := fun _ _ h => E.strictMono (show j _ < j _ from h)
  have hs : Function.Surjective g := by
    rintro ⟨_,a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  refine ⟨X, γ, ⟨(F.symm.trans e).trans (StrictMono.orderIsoOfSurjective g hg hs)⟩,
    ?_, ?_, hcf, hn, ?_⟩
  · constructor
    · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact (hk a).le.trans (L a).property.le
    · intro b hb
      by_contra! h
      let z : Below γ := ⟨b,h⟩
      obtain ⟨w,hw⟩ := exists_gt z
      obtain ⟨a,ha,hw'⟩ := hc.isCofinal (L.symm w)
      have hx : (k a).val ≤ b := hb ⟨k a, ⟨a,ha,rfl⟩, rfl⟩
      rw [hk] at hx
      exact (hw.trans_le (L.symm_apply_le.mp hw')).not_ge hx
  · have heq : (Subtype.val : Below γ → _) ⁻¹' (Subtype.val '' X) = L.symm ⁻¹' C := by
      ext z
      constructor
      · rintro ⟨_,⟨a,ha,rfl⟩,hz⟩
        have hz' : L a = z := Subtype.ext ((hk a).symm.trans hz)
        simpa [← hz'] using ha
      · intro hz
        exact ⟨k (L.symm z), ⟨_,hz,rfl⟩, (hk _).trans (by simp)⟩
    rw [heq]
    refine ⟨closedPull L.symm hc.dirSupClosed, fun b => ?_⟩
    obtain ⟨a,ha,hb⟩ := hc.isCofinal (L.symm b)
    exact ⟨L a, by simpa, L.symm_apply_le.mp hb⟩
  · apply (hr.image F).mono
    rintro _ ⟨s,hs,rfl⟩
    let t := s.map E.symm.toEquiv.toEmbedding
    have ht : ∀ a ∈ t, a.val ∈ Subtype.val '' C := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨x,hx,rfl⟩ := hs b hb
      exact ⟨x,hx,by simp [k,j]⟩
    have hst : t.map E.toEquiv.toEmbedding = s := by
      ext b
      simp [t]
    exact ⟨_,⟨t,ht,rfl⟩,by simp [hst]⟩

end

/-- The stationary question over small Boolean algebras. -/
def H1 : Prop :=
  MartinMaximum.{0} → ChangWith.{0} (fun _ S => IsStationary S)

/-- Under the stationary conclusion, reflect all arities at one ordinal.
The clubs and the countable sets of colors can depend on the arity. -/
def H2 : Prop :=
  MartinMaximum.{0} → ChangWith.{0} (fun _ S => IsStationary S) →
    ∀ f : Finset (Below omegaTwo.{0}) → Below omegaOne.{0},
      ∃ δ : Ordinal.{0}, δ ≤ omegaTwo.{0} ∧
        ∀ n : ℕ, ∃ T : Set (Below δ), IsClub T ∧
          Nonempty (Below omegaOne.{0} ≃o ↥T) ∧
          (f '' {s | s.card = n ∧ ∀ a ∈ s, a.val ∈ Subtype.val '' T}).Countable

theorem main : H1 → H2 → type_of% @OMA.S_mo_385388.main := by
  intro h₁ h₂ hm
  have h := martinDown hm
  have hr := h₂ h (h₁ h)
  suffices both : ChangWith (fun δ S => IsClub S ∧ Order.cof (Below δ) ≠ ℵ₀ ∧ Nonempty (Below δ)) by
    constructor
    · intro f
      obtain ⟨X,δ,e,hδ,⟨hc,hcf,hn⟩,hx⟩ := both f
      exact ⟨X,δ,e,hδ,hc.isStationary hcf,hx⟩
    · intro f
      obtain ⟨X,δ,e,hδ,⟨hc,_⟩,hx⟩ := both f
      exact ⟨X,δ,e,hδ,hc.dirSupClosed,hx⟩
  intro f
  obtain ⟨E,hE⟩ := twoIso
  obtain ⟨F,_⟩ := oneIso
  let g := fun s => F.symm (f (Finset.map E.toEquiv.toEmbedding s))
  obtain ⟨δ,hδ,hT⟩ := hr g
  choose T hc he ht using hT
  obtain ⟨hi,⟨e⟩⟩ := meetArity hc (he 0).some
  have hg : (g '' {s | ∀ a ∈ s, a.val ∈ Subtype.val '' (⋂ n, T n)}).Countable := by
    apply (Set.countable_iUnion ht).mono
    rintro _ ⟨s,hs,rfl⟩
    refine mem_iUnion.mpr ⟨s.card,s,⟨rfl,?_⟩,rfl⟩
    intro a ha
    obtain ⟨b,hb,hab⟩ := hs a ha
    exact ⟨b,mem_iInter.mp hb s.card,hab⟩
  obtain ⟨X,γ,eo,hγ,hc',hf,hn,hx⟩ := raiseWitness f E hE F hδ _ hi e hg
  exact ⟨X,γ,eo,hγ,⟨hc',hf,hn⟩,hx⟩

end OMA.R_mo_385388_R1
