import OMAStatements.S_mo_329900_c2

namespace OMA.S_mo_329900_c2
open Module
noncomputable section
variable (K : Type) [Field K] {α : Type} [DecidableEq α] (s : Finset α) (op : α → α → α)

private abbrev Ideals :=
  {U : Submodule K (↥s → K) // U ≠ ⊥ ∧
    ∀ x ∈ U, ∀ y, mul K s op y x ∈ U ∧ mul K s op x y ∈ U}

private def dim (U : Ideals K s op) : Fin (s.card + 1) :=
  ⟨finrank K U.val, Nat.lt_succ_of_le (by
    simpa only [finrank_pi, Fintype.card_coe] using U.val.finrank_le)⟩

private abbrev Slice (d : Fin (s.card + 1)) := {U : Ideals K s op // dim K s op U = d}

private lemma expandLeft (x y : ↥s → K) :
    mul K s op y x = ∑ i : ↥s, y i • mul K s op (Pi.single i 1) x := by
  simp [mul, Pi.single_apply, ite_smul, Finset.smul_sum]

private lemma expandRight (x y : ↥s → K) :
    mul K s op x y = ∑ i : ↥s, y i • mul K s op x (Pi.single i 1) := by
  unfold mul
  rw [Finset.sum_comm]
  simp [Pi.single_apply, ite_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable {K s op} {d : Fin (s.card + 1)}

private lemma rankFrame (F : frames K s op d.val) :
    finrank K F.val.range = d.val := by
  rw [← (LinearEquiv.ofInjective F.val F.property.1).finrank_eq, finrank_pi, Fintype.card_fin]

private def space (hd : d.val ≠ 0) (F : frames K s op d.val) : Slice K s op d := by
  refine ⟨⟨F.val.range, ?_, ?_⟩, Fin.ext (rankFrame F)⟩
  · exact mt Submodule.finrank_eq_zero.mpr (by rw [rankFrame]; exact hd)
  · rintro _ ⟨v, rfl⟩ y
    rw [expandLeft K s op (F.val v) y, expandRight K s op (F.val v) y]
    constructor
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      obtain ⟨a, b, ha, hb⟩ := F.property.2 i v
      exact ⟨a, ha⟩
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      obtain ⟨a, b, ha, hb⟩ := F.property.2 i v
      exact ⟨b, hb⟩

private def includeFrame (U : Slice K s op d) (e : (Fin d.val → K) ≃ₗ[K] U.val.val) :
    frames K s op d.val := by
  refine ⟨U.val.val.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective, ?_⟩
  intro i v
  obtain ⟨hl, hr⟩ := U.val.property.2 _ (e v).property (Pi.single i 1)
  exact ⟨e.symm ⟨_, hl⟩, e.symm ⟨_, hr⟩, congrArg Subtype.val (e.apply_symm_apply _),
    congrArg Subtype.val (e.apply_symm_apply _)⟩

private lemma includeRange (U : Slice K s op d) (e : (Fin d.val → K) ≃ₗ[K] U.val.val) :
    (includeFrame U e).val.range = U.val.val := by
  change (U.val.val.subtype.comp e.toLinearMap).range = _
  rw [LinearMap.range_comp, e.range, Submodule.map_top, Submodule.range_subtype]

private def frameEquiv (hd : d.val ≠ 0) :
    (Σ U : Slice K s op d, (Fin d.val → K) ≃ₗ[K] U.val.val) ≃ frames K s op d.val := by
  refine Equiv.ofBijective (fun z => includeFrame z.1 z.2) ⟨?_, ?_⟩
  · rintro ⟨U, e⟩ ⟨V, f⟩ h
    change includeFrame U e = includeFrame V f at h
    have huv : U = V := Subtype.ext (Subtype.ext (by
      rw [← includeRange U e, ← includeRange V f, h]))
    subst V
    have hef : e = f := by
      apply LinearEquiv.ext
      intro x
      exact Subtype.ext (congrArg (fun z : frames K s op d.val => z.val x) h)
    rw [hef]
  · intro F
    exact ⟨⟨space hd F, LinearEquiv.ofInjective F.val F.property.1⟩, rfl⟩

private def changeBasis (U : Slice K s op d) :
    ((Fin d.val → K) ≃ₗ[K] U.val.val) ≃ ((Fin d.val → K) ≃ₗ[K] (Fin d.val → K)) := by
  have hu : finrank K U.val.val = d.val := congrArg Fin.val U.property
  let e : (Fin d.val → K) ≃ₗ[K] U.val.val :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, hu])
  exact ⟨fun f => f.trans e.symm, fun g => g.trans e,
    fun f => by ext x; simp, fun g => by ext x; simp⟩

variable (K s op) [Finite K]

private theorem count : idealCount K s op = formula K s op := by
  classical
  change Nat.card (Ideals K s op) = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (dim K s op)), Nat.card_sigma]
  unfold formula
  refine Finset.sum_congr rfl fun d _ => ?_
  change Nat.card (Slice K s op d) = _
  split
  next hd =>
    have : IsEmpty (Slice K s op d) := by
      exact ⟨fun U => U.val.property.1 (Submodule.finrank_eq_zero.mp
        ((show finrank K U.val.val = d.val from congrArg Fin.val U.property).trans hd))⟩
    simp
  next hd =>
    let G := ((Fin d.val → K) ≃ₗ[K] (Fin d.val → K))
    have : Finite G := Finite.of_injective (fun e : G => e.toFun)
      (by intro e f h; exact LinearEquiv.ext (congrFun h))
    have : Nonempty G := ⟨LinearEquiv.refl K _⟩
    let E : frames K s op d.val ≃ Slice K s op d × G :=
      (frameEquiv hd).symm.trans ((Equiv.sigmaCongrRight (fun U => changeBasis U)).trans
        (Equiv.sigmaEquivProd _ _))
    rw [Nat.card_congr E, Nat.card_prod]
    exact (Nat.mul_div_cancel _ (Nat.card_pos (α := G))).symm

end
end OMA.S_mo_329900_c2

theorem OMA.solution : type_of% @OMA.S_mo_329900_c2.main := by
  intro K _ _ n m _ _
  exact ⟨OMA.S_mo_329900_c2.count _ _ _, OMA.S_mo_329900_c2.count _ _ _⟩
