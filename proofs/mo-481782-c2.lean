import OMAStatements.S_mo_481782_c2

open scoped ENNReal
namespace OMA.S_mo_481782_c2

variable {L : Type} [Lattice L] [BoundedOrder L] [Compl L]

private theorem orthSup (h : Orthomodular L) {x y r : L}
    (hx : r ≤ xᶜ) (hy : r ≤ yᶜ) : r ≤ (x ⊔ y)ᶜ := by
  have a : x ≤ rᶜ := (h.invol x).symm.le.trans (h.anti hx)
  have b : y ≤ rᶜ := (h.invol y).symm.le.trans (h.anti hy)
  exact (h.invol r).symm.le.trans (h.anti (sup_le a b))

private theorem recover (h : Orthomodular L) {x y q : L}
    (hx : x ≤ q) (hy : y ≤ qᶜ) : (x ⊔ y) ⊓ q = x := by
  let t := (x ⊔ y) ⊓ q
  have a : q ≤ yᶜ := (h.invol q).symm.le.trans (h.anti hy)
  have b : t ⊓ xᶜ ≤ (x ⊔ y)ᶜ :=
    orthSup h inf_le_right (inf_le_left.trans (inf_le_right.trans a))
  have c : t ⊓ xᶜ = ⊥ := eq_bot_iff.mpr
    ((le_inf (inf_le_left.trans inf_le_left) b).trans (h.meet _).le)
  exact (h.law x t (le_inf le_sup_left hx)).trans (by rw [c, sup_bot_eq])

private theorem factor (h : Orthomodular L) (w : L → ℝ≥0∞) (q : L) :
    WeightedProduct w q ↔ Central q ∧ Splits w q := by
  let cut : L → Set.Iic q × Set.Iic qᶜ := fun p =>
    (⟨p ⊓ q, inf_le_right⟩, ⟨p ⊓ qᶜ, inf_le_right⟩)
  let glue : Set.Iic q × Set.Iic qᶜ → L := fun z => z.1.val ⊔ z.2.val
  have right : Function.RightInverse glue cut := by
    intro z
    apply Prod.ext
    · exact Subtype.ext (recover h z.1.property z.2.property)
    · apply Subtype.ext
      change (z.1.val ⊔ z.2.val) ⊓ qᶜ = z.2.val
      rw [sup_comm]
      exact recover h z.2.property (by rw [h.invol]; exact z.1.property)
  constructor
  · rintro ⟨e, he, hw⟩
    have ec : ⇑e = cut := funext fun p =>
      Prod.ext (Subtype.ext (he p).1) (Subtype.ext (he p).2)
    constructor
    · intro p
      change p = glue (cut p)
      apply e.injective
      rw [ec, right (cut p)]
    · intro p
      simpa only [OrderIso.symm_apply_apply, (he p).1, (he p).2] using hw (e p)
  · rintro ⟨hc, hs⟩
    have left : Function.LeftInverse glue cut := fun p => (hc p).symm
    let e : L ≃o (Set.Iic q × Set.Iic qᶜ) :=
      { toFun := cut
        invFun := glue
        left_inv := left
        right_inv := right
        map_rel_iff' := by
          intro p r
          change cut p ≤ cut r ↔ p ≤ r
          constructor
          · intro a
            have b : glue (cut p) ≤ glue (cut r) := sup_le_sup a.1 a.2
            rwa [left p, left r] at b
          · intro a
            exact ⟨inf_le_inf_right _ a, inf_le_inf_right _ a⟩ }
    refine ⟨e, fun _ => ⟨rfl, rfl⟩, fun z => ?_⟩
    have a := hs (glue z)
    change w (glue z) = w (cut (glue z)).1.val + w (cut (glue z)).2.val at a
    rw [right z] at a
    exact a

private theorem sets (X : Type) : Orthomodular (Set X) where
  meet := fun _ => inf_compl_eq_bot
  join := fun _ => sup_compl_eq_top
  invol := fun _ => compl_compl _
  anti := fun _ _ a => compl_le_compl a
  law := by
    intro x y a
    change y = x ∪ (y ∩ xᶜ)
    change x ⊆ y at a
    grind

end OMA.S_mo_481782_c2

open OMA.S_mo_481782_c2

theorem OMA.solution : type_of% @OMA.S_mo_481782_c2.main := by
  constructor
  · intro X μ A
    rw [factor (sets X), and_iff_right (show Central A from by
      intro E
      rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq])]
    rfl
  · intro L _ _ _ h w q
    refine ⟨factor h w q, ?_, ?_⟩
    · intro add
      rw [factor h]
      refine ⟨And.left, fun hc => ⟨hc, fun p => ?_⟩⟩
      exact (congrArg w (hc p)).trans
        (add _ _ (inf_le_right.trans (h.anti inf_le_right)))
    · intro zero
      rw [factor h]
      refine ⟨And.right, fun hs => ⟨?_, hs⟩⟩
      intro p
      let s := (p ⊓ q) ⊔ (p ⊓ qᶜ)
      let r := p ⊓ sᶜ
      have vanish (x : L) (a : p ⊓ x ≤ s) : r ⊓ x = ⊥ := by
        have b : r ⊓ x ≤ s := (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans a
        exact eq_bot_iff.mpr ((le_inf b (inf_le_left.trans inf_le_right)).trans (h.meet s).le)
      have vr : r = ⊥ := (zero r).mp (by
        rw [hs r, vanish q le_sup_left, vanish qᶜ le_sup_right, (zero ⊥).mpr rfl, zero_add])
      exact (h.law s p (sup_le inf_le_left inf_le_left)).trans
        (show s ⊔ r = s by rw [vr, sup_bot_eq])
