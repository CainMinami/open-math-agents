import OMAStatements.S_mo_42043_c2

namespace OMA.S_mo_42043_c2

variable {G H K : Type} [Group G] [Group H] [Group K]

local instance finiteHom [Finite G] [Finite H] : Finite (G →* H) :=
  Finite.of_injective (fun f : G →* H => (f : G → H))
    (fun _ _ h => MonoidHom.ext (congrFun h))

-- Count maps killing a prescribed set. This condition splits over products.
private abbrev Vanish (H : Type) [Group H] (P : G → Prop) :=
  {f : G →* H // ∀ x, P x → f x = 1}

private def splitHom (P : G → Prop) :
    Vanish (H × K) P ≃ Vanish H P × Vanish K P where
  toFun f := (⟨(MonoidHom.fst H K).comp f.val, fun x hx => congrArg Prod.fst (f.property x hx)⟩,
              ⟨(MonoidHom.snd H K).comp f.val, fun x hx => congrArg Prod.snd (f.property x hx)⟩)
  invFun f := ⟨f.1.val.prod f.2.val, fun x hx =>
    Prod.ext (f.1.property x hx) (f.2.property x hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def transport (e : H ≃* K) (P : G → Prop) : Vanish H P ≃ Vanish K P where
  toFun f := ⟨e.toMonoidHom.comp f.val, fun x hx =>
    (congrArg e (f.property x hx)).trans (map_one e)⟩
  invFun f := ⟨e.symm.toMonoidHom.comp f.val, fun x hx =>
    (congrArg e.symm (f.property x hx)).trans (map_one e.symm)⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply (f.val x))
  right_inv f := Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply (f.val x))

variable [Finite G] [Finite H] [Finite K]

omit [Finite H] in
private theorem sameCount (e : G × K ≃* H × K) (P : G → Prop) :
    Nat.card (Vanish G P) = Nat.card (Vanish H P) := by
  have : Nonempty (Vanish K P) := ⟨⟨1, fun _ _ => rfl⟩⟩
  have h := Nat.card_congr ((splitHom P).symm.trans ((transport e P).trans (splitHom P)))
  rw [Nat.card_prod, Nat.card_prod] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

-- Further require that no element of s lies in the kernel.
-- Partitioning at one element lets us subtract the maps killing it.
private abbrev Restricted (H : Type) [Group H] (P : G → Prop) (s : Finset G) :=
  {f : G →* H // (∀ x, P x → f x = 1) ∧ ∀ x ∈ s, f x ≠ 1}

open scoped Classical in
private theorem partitionCount (H : Type) [Group H] [Finite H]
    (P : G → Prop) (s : Finset G) (a : G) :
    Nat.card (Restricted H P s) =
      Nat.card (Restricted H (fun x => P x ∨ x = a) s) +
      Nat.card (Restricted H P (insert a s)) := by
  let p := fun f : G →* H => (∀ x, P x → f x = 1) ∧ ∀ x ∈ s, f x ≠ 1
  let q := fun f : G →* H => f a = 1
  have h := Nat.card_congr (Equiv.sumCompl (fun f : Subtype p => q f.val))
  rw [Nat.card_sum] at h
  refine h.symm.trans (congrArg₂ (· + ·) ?_ ?_)
  · apply Nat.card_congr
    refine (Equiv.subtypeSubtypeEquivSubtypeInter p q).trans (Equiv.subtypeEquivRight ?_)
    intro f
    dsimp [p, q]
    grind
  · apply Nat.card_congr
    refine (Equiv.subtypeSubtypeEquivSubtypeInter p (fun f => ¬ q f)).trans
      (Equiv.subtypeEquivRight ?_)
    intro f
    simp only [p, q, Finset.forall_mem_insert]
    tauto

private theorem restrictedCount (e : G × K ≃* H × K) (P : G → Prop) (s : Finset G) :
    Nat.card (Restricted G P s) = Nat.card (Restricted H P s) := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simpa [Restricted, Vanish] using sameCount e P
  | @insert a s _ ih =>
    have h := ih P
    rw [partitionCount G P s a, partitionCount H P s a,
      ih (fun x => P x ∨ x = a)] at h
    exact Nat.add_left_cancel h

-- The identity contributes to the count with trivial kernel, so H receives
-- an injection from G. Equality of orders then gives an isomorphism.
private theorem cancelFactor (e : G × K ≃* H × K) : Nonempty (G ≃* H) := by
  classical
  let := Fintype.ofFinite G
  let s : Finset G := Finset.univ.erase 1
  let P := fun _ : G => False
  have : Nonempty (Restricted G P s) :=
    ⟨⟨MonoidHom.id G, fun _ h => False.elim h, fun x hx => (Finset.mem_erase.mp hx).1⟩⟩
  have h : 0 < Nat.card (Restricted G P s) := Nat.card_pos
  rw [restrictedCount e P s] at h
  obtain ⟨f, _, hf⟩ := (Nat.card_pos_iff.mp h).1
  have hi : Function.Injective f := by
    intro x y he
    by_contra hxy
    apply hf (x / y) (Finset.mem_erase.mpr ⟨div_ne_one.mpr hxy, Finset.mem_univ _⟩)
    rw [map_div]
    exact div_eq_one.mpr he
  have hc := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_prod] at hc
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi, Nat.eq_of_mul_eq_mul_right Nat.card_pos hc⟩)⟩

private def Carrier {m : ℕ} (_ : Law m) := Fin m

variable {m : ℕ}

local instance (a : Law m) : Group (Carrier a) := a
local instance (a : Law m) : Finite (Carrier a) := inferInstanceAs (Finite (Fin m))

private def label (k : ℕ) (a : Law m) :
    Fin (m * k) ≃ Carrier a × Multiplicative (Fin k) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) Multiplicative.ofAdd)

private abbrev extendLaw (k : ℕ) [NeZero k] (a : Law m) : Law (m * k) :=
  (label k a).group

private def unlabel (k : ℕ) [NeZero k] (a : Law m) :
    Carrier (extendLaw k a) ≃* Carrier a × Multiplicative (Fin k) :=
  (label k a).mulEquiv

-- Choose one representative per class and multiply it by a cyclic group.
-- Cancellation proves injectivity even when m and k share prime factors.
private theorem monotoneMul (m k : ℕ) [NeZero k] : f m ≤ f (m * k) := by
  let j : Quotient (isoRel m) → Quotient (isoRel (m * k)) :=
    fun q => Quotient.mk _ (extendLaw k q.out)
  apply Cardinal.mk_le_of_injective (f := j)
  intro x y h
  have he : Nonempty (Carrier (extendLaw k x.out) ≃* Carrier (extendLaw k y.out)) :=
    Quotient.exact h
  obtain ⟨e⟩ := he
  have hc := cancelFactor (((unlabel k x.out).symm.trans e).trans (unlabel k y.out))
  exact x.out_eq.symm.trans ((Quotient.sound hc).trans y.out_eq)

end OMA.S_mo_42043_c2

theorem OMA.solution : type_of% @OMA.S_mo_42043_c2.main := by
  intro m n _ hn h
  obtain ⟨k, rfl⟩ := h
  have : NeZero k := ⟨fun hk => by simp [hk] at hn⟩
  exact OMA.S_mo_42043_c2.monotoneMul m k
