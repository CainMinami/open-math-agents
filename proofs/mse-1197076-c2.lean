import OMAStatements.S_mse_1197076_c2

open OMA.S_mse_1197076_c2

private theorem criterion (G E : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] :
    IsLocallyTrivialPrincipalBundle G E ↔ HasLocalEquivariantMaps G E := by
  constructor
  · intro h b
    obtain ⟨U, ho, hb, e, _, he⟩ := h b
    refine ⟨U, ho, hb, ⟨fun x => (e x).2, e.continuous.snd⟩, ?_⟩
    intro g x hx
    exact congrArg Prod.snd (he g x hx)
  intro h b
  obtain ⟨U, ho, hb, f, hf⟩ := h b
  let q := Quotient.mk (MulAction.orbitRel G E)
  let D := q ⁻¹' U
  let p : D → U := U.restrictPreimage q
  have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
  have hp : Topology.IsQuotientMap p := hq.restrictPreimage_isOpen ho
  have same (g : G) (x : E) : q (g • x) = q x :=
    Quotient.sound (show g • x ∈ MulAction.orbit G x from ⟨g, rfl⟩)
  let act (g : G) (x : D) : D :=
    ⟨g • x.val, show q (g • x.val) ∈ U by rw [same]; exact x.property⟩
  have equiv (g : G) (x : D) : f (act g x) = g * f x := hf g x _
  have base (g : G) (x : D) : p (act g x) = p x := Subtype.ext (same g x.val)
  choose r hr using hp.surjective
  let s (u : U) : E := (f (r u))⁻¹ • (r u).val
  have norm (x : D) : s (p x) = (f x)⁻¹ • x.val := by
    have eq : q (r (p x)).val = q x.val := congrArg Subtype.val (hr (p x))
    obtain ⟨g, hg⟩ := (show (r (p x)).val ∈ MulAction.orbit G x.val from Quotient.exact eq)
    have er : r (p x) = act g x := Subtype.ext hg.symm
    unfold s
    rw [er, equiv, mul_inv_rev, mul_smul]
    change (f x)⁻¹ • (g⁻¹ • (g • x.val)) = _
    rw [inv_smul_smul]
  have cs : Continuous s := by
    apply hp.continuous_iff.mpr
    rw [show s ∘ p = fun x : D => (f x)⁻¹ • x.val from funext norm]
    exact f.continuous.inv.smul continuous_subtype_val
  let t (z : U × G) : D := act z.2 (act (f (r z.1))⁻¹ (r z.1))
  have ct : Continuous t := by
    exact (continuous_snd.smul (cs.comp continuous_fst)).subtype_mk (fun z => (t z).property)
  let e : D ≃ₜ U × G :=
    { toFun := fun x => (p x, f x)
      invFun := t
      left_inv := by
        intro x
        apply Subtype.ext
        change f x • s (p x) = x.val
        rw [norm, smul_inv_smul]
      right_inv := by
        intro z
        apply Prod.ext
        · change p (t z) = z.1
          unfold t
          rw [base, base, hr]
        · change f (t z) = z.2
          unfold t
          rw [equiv, equiv, inv_mul_cancel, mul_one]
      continuous_toFun := hp.continuous.prodMk f.continuous
      continuous_invFun := ct }
  refine ⟨U, ho, hb, e, fun _ => rfl, ?_⟩
  intro g x hx
  exact Prod.ext (base g x) (equiv g x)

theorem OMA.solution : type_of% @OMA.S_mse_1197076_c2.main := by
  intro G E _ _ _ _ _ _ _ _
  exact criterion G E
