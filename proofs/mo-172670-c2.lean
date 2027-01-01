import OMAStatements.S_mo_172670_c2

open Order OMA.S_mo_172670_c2

namespace QuestionRepresentation

variable {B : Type} [BooleanAlgebra B]

private theorem principalCompl (b : B) : IsComplemented (Ideal.principal b) := by
  refine ⟨Ideal.principal bᶜ, IsCompl.of_eq ?_ ?_⟩
  · apply le_bot_iff.mp
    intro x hx
    rw [← Ideal.principal_bot, Ideal.mem_principal]
    change x ≤ b ∧ x ≤ bᶜ at hx
    exact (le_inf hx.1 hx.2).trans isCompl_compl.inf_eq_bot.le
  · apply top_le_iff.mp
    intro x _
    exact Ideal.mem_sup.mpr ⟨b, Ideal.mem_principal_self, bᶜ, Ideal.mem_principal_self,
      le_top.trans isCompl_compl.sup_eq_top.ge⟩

private theorem principalOfCompl {I : Ideal B} (h : IsComplemented I) :
    ∃ b, Ideal.principal b = I := by
  obtain ⟨J, hJ⟩ := h
  have ht : (⊤ : B) ∈ I ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.mem_sup.mp ht
  refine ⟨a, le_antisymm (Ideal.principal_le_iff.mpr ha) ?_⟩
  intro x hx
  have hz : x ⊓ b ∈ I ⊓ J :=
    ⟨I.lower inf_le_left hx, J.lower inf_le_right hb⟩
  rw [hJ.inf_eq_bot, ← Ideal.principal_bot, Ideal.mem_principal] at hz
  rw [Ideal.mem_principal]
  calc
    x = x ⊓ (a ⊔ b) := by rw [top_le_iff.mp hab, inf_top_eq]
    _ ≤ a := by rw [inf_sup_left]; exact sup_le inf_le_right (hz.trans bot_le)

private theorem idealFrame (I : Ideal B) (S : Set (Ideal B)) :
    I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J := by
  let K := ⨆ J ∈ S, I ⊓ J
  let T : Ideal B := {
    carrier := {b | ∀ a ∈ I, a ⊓ b ∈ K}
    lower' := fun _ _ h hb a ha => K.lower (inf_le_inf_left a h) (hb a ha)
    nonempty' := ⟨⊥, fun a _ => by rw [inf_bot_eq]; exact K.bot_mem⟩
    directed' := by
      intro x hx y hy
      refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
      intro a ha
      rw [inf_sup_left]
      exact Ideal.sup_mem (hx a ha) (hy a ha) }
  have hT : sSup S ≤ T := by
    apply sSup_le
    intro J hJ b hb a ha
    have h : I ⊓ J ≤ K := le_iSup₂_of_le J hJ le_rfl
    exact h (⟨I.lower inf_le_left ha, J.lower inf_le_right hb⟩)
  refine le_antisymm ?_ (iSup₂_le fun J hJ => inf_le_inf_left I (le_sSup hJ))
  intro x hx
  have ha : x ∈ I := hx.1
  have hb : x ∈ sSup S := hx.2
  have hh : x ⊓ x ∈ K := hT hb x ha
  rwa [inf_idem] at hh

private theorem directedMem {S : Set (Ideal B)} (hn : S.Nonempty)
    (hd : DirectedOn (· ≤ ·) S) {b : B} (hb : b ∈ sSup S) : ∃ I ∈ S, b ∈ I := by
  let U : Ideal B := {
    carrier := {x | ∃ I ∈ S, x ∈ I}
    lower' := by
      rintro x y h ⟨I, hi, hy⟩
      exact ⟨I, hi, I.lower h hy⟩
    nonempty' := ⟨⊥, hn.choose, hn.choose_spec, Ideal.bot_mem _⟩
    directed' := by
      rintro x ⟨I, hi, hx⟩ y ⟨J, hj, hy⟩
      obtain ⟨K, hk, hiK, hjK⟩ := hd I hi J hj
      exact ⟨x ⊔ y, ⟨K, hk, Ideal.sup_mem (hiK hx) (hjK hy)⟩, le_sup_left, le_sup_right⟩ }
  have h : sSup S ≤ U := sSup_le fun I hi _ hx => ⟨I, hi, hx⟩
  exact h hb

variable {A : Type} [CompleteLattice A]

private theorem characterize (e : A ≃o Ideal B) : QuestionFrame A := by
  refine ⟨?_, ?_, ?_⟩
  · intro x S
    apply e.injective
    rw [e.map_inf, e.map_sSup, ← sSup_image, idealFrame, iSup_image]
    simp only [OrderIso.map_iSup, OrderIso.map_inf]
  · rintro c ⟨d, hd⟩
    obtain ⟨b, hb⟩ := principalOfCompl ⟨e d, e.isCompl hd⟩
    rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le]
    intro S hn hdir h
    have hh := e.monotone h
    rw [← hb, e.map_sSup, ← sSup_image, Ideal.principal_le_iff] at hh
    obtain ⟨_, ⟨x, hx, rfl⟩, hm⟩ := directedMem (hn.image e)
      (DirectedOn.mono_comp e.monotone hdir) hh
    exact ⟨x, hx, e.le_iff_le.mp (by rw [← hb]; exact Ideal.principal_le_iff.mpr hm)⟩
  · intro x
    refine le_antisymm (sSup_le fun _ h => h.2) (e.le_iff_le.mp ?_)
    intro b hb
    obtain ⟨J, hJ⟩ := principalCompl b
    have h : e.symm (Ideal.principal b) ≤ x := by
      rw [← e.le_iff_le, e.apply_symm_apply, Ideal.principal_le_iff]
      exact hb
    rw [← Ideal.principal_le_iff, ← e.apply_symm_apply (Ideal.principal b)]
    exact e.monotone (le_sSup (show e.symm (Ideal.principal b) ∈
      {c : A | IsComplemented c ∧ c ≤ x} from ⟨⟨_, e.symm.isCompl hJ⟩, h⟩))

private theorem reconstruct (h : QuestionFrame A) :
    ∃ inst : BooleanAlgebra (Complementeds A),
        @Rebuild A _ (Complementeds A) inst Subtype.val := by
  let _ : DistribLattice A := DistribLattice.ofInfSupLe (by
    intro a b c
    rw [← sSup_pair, h.1]
    apply iSup₂_le
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact le_sup_left
    · rw [Set.mem_singleton_iff.mp hy]
      exact le_sup_right)
  let _ : BooleanAlgebra (Complementeds A) :=
    DistribLattice.booleanAlgebraOfComplemented _
  refine ⟨DistribLattice.booleanAlgebraOfComplemented _, fun _ _ => Iff.rfl, ?_⟩
  let f : A → Ideal (Complementeds A) := fun x => {
    carrier := {b | b.val ≤ x}
    lower' := fun _ _ hbc hc => le_trans (show _ ≤ _ from Subtype.coe_le_coe.mpr hbc) hc
    nonempty' := ⟨⊥, show (⊥ : A) ≤ x from bot_le⟩
    directed' := fun b hb c hc =>
      ⟨b ⊔ c, show b.val ⊔ c.val ≤ x from sup_le hb hc, le_sup_left, le_sup_right⟩ }
  have hf : ∀ x y, f x ≤ f y ↔ x ≤ y := by
    intro x y
    constructor
    · intro hxy
      rw [← h.2.2 x]
      apply sSup_le
      intro b hb
      exact @hxy ⟨b, hb.1⟩ hb.2
    · intro hxy b hb
      exact le_trans (show b.val ≤ x from hb) hxy
  have hs : Function.Surjective f := by
    intro I
    refine ⟨sSup (Subtype.val '' (I : Set (Complementeds A))), le_antisymm ?_ ?_⟩
    · intro b hb
      have hk := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le A b.val).mp
        (h.2.1 b.val b.property)
      have hm : Monotone (Subtype.val : Complementeds A → A) := fun _ _ hle => hle
      obtain ⟨_, ⟨c, hc, rfl⟩, hbc⟩ :=
        hk _ (I.nonempty.image _) (DirectedOn.mono_comp hm I.directed) hb
      exact I.lower (show b ≤ c from hbc) hc
    · intro b hb
      exact le_sSup (Set.mem_image_of_mem Subtype.val hb)
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hs, fun _ _ => Iff.rfl⟩

private theorem recover (B : Type) [BooleanAlgebra B] :
    ∃ e : B ≃o Complementeds (Ideal B), ∀ b, (e b).val = Ideal.principal b := by
  let f : B → Complementeds (Ideal B) := fun b => ⟨_, principalCompl b⟩
  have hf : ∀ a b, f a ≤ f b ↔ a ≤ b := by
    intro a b
    change Ideal.principal a ≤ Ideal.principal b ↔ a ≤ b
    rw [Ideal.principal_le_iff, Ideal.mem_principal]
  have hs : Function.Surjective f := by
    intro I
    obtain ⟨b, hb⟩ := principalOfCompl I.property
    exact ⟨b, Subtype.ext hb⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hs, fun _ => rfl⟩

end QuestionRepresentation

open QuestionRepresentation

theorem OMA.solution : type_of% @OMA.S_mo_172670_c2.main := by
  refine ⟨?_, fun _ _ h => reconstruct h, recover⟩
  intro A _
  constructor
  · intro h
    obtain ⟨inst, _, e, _⟩ := reconstruct h
    exact ⟨Complementeds A, inst, ⟨e⟩⟩
  · rintro ⟨B, inst, ⟨e⟩⟩
    exact characterize e
