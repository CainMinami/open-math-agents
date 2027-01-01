import OMAStatements.S_mo_275278_c2
import Mathlib

/-!
Proof for `mo-275278-c2`: Szele's theorem through Z-groups, then duality for finite abelian groups.
-/

namespace Mo275278C2

open TensorProduct Module

/-- Szele: a finite group whose order is coprime to its totient is cyclic. -/
lemma szele (G : Type*) [Group G] [Finite G]
    (h : Nat.Coprime (Nat.card G) (Nat.totient (Nat.card G))) : IsCyclic G := by
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hsq : Squarefree (Nat.card G) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have h1 : p ∣ Nat.totient (Nat.card G) :=
      (Dvd.intro _ (Nat.totient_mul_of_prime_of_dvd hp dvd_rfl).symm).trans
        (Nat.totient_dvd_of_dvd hpp)
    have h2 : p ∣ Nat.card G := (Dvd.intro _ rfl).trans hpp
    exact hp.one_lt.ne' (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd h2 h1))
  have : IsZGroup G := IsZGroup.of_squarefree hsq
  have : IsCyclic (commutator G) := IsZGroup.isCyclic_commutator G
  let φ : G →* MulAut (commutator G) := MulAut.conjNormal
  have hφ : ∀ g, φ g = 1 := by
    intro g
    have h1 : orderOf (φ g) ∣ Nat.card G := (orderOf_map_dvd φ g).trans (orderOf_dvd_natCard g)
    have h2 : orderOf (φ g) ∣ Nat.totient (Nat.card G) := by
      refine (orderOf_dvd_natCard (φ g)).trans ?_
      rw [IsCyclic.card_mulAut]
      exact Nat.totient_dvd_of_dvd (Subgroup.card_subgroup_dvd_card _)
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd h1 h2))
  have : Group.IsNilpotent G := by
    refine Subgroup.isNilpotent_of_ker_le_center (Abelianization.of (G := G)) ?_
    intro x hx
    rw [Abelianization.ker_of] at hx
    rw [Subgroup.mem_center_iff]
    intro g
    have h3 := congrArg (fun e : MulAut (commutator G) => ((e ⟨x, hx⟩ : commutator G) : G)) (hφ g)
    simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at h3
    exact mul_inv_eq_iff_eq_mul.1 h3
  infer_instance

/-- If the group-likes span, `H` is the group algebra of a cyclic group. -/
lemma iso_of_span (k H : Type) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (hc : Nat.Coprime (finrank k H) (Nat.totient (finrank k H)))
    (hs : Submodule.span k {a : H | IsGroupLikeElem k a} = ⊤) :
    Nonempty (H ≃ₐc[k] MonoidAlgebra k (Multiplicative (ZMod (finrank k H)))) := by
  have hr : Set.range (GroupLike.val (R := k) (A := H)) = {a : H | IsGroupLikeElem k a} := by
    ext a
    exact ⟨fun ⟨g, hg⟩ => hg ▸ g.2, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
  have hli := linearIndep_groupLikeVal (R := k) (A := H)
  let B : Basis (GroupLike k H) k H := Basis.mk hli (by rw [hr, hs])
  have : Finite (GroupLike k H) := Module.Finite.finite_basis B
  have hcard : Nat.card (GroupLike k H) = finrank k H := (finrank_eq_nat_card_basis B).symm
  have : IsCyclic (GroupLike k H) := szele _ (by rw [hcard]; exact hc)
  have hbij : Function.Bijective (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)) := by
    have hlin : ∀ x : MonoidAlgebra k (GroupLike k H),
        MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H) x = B.repr.symm x.coeff := by
      intro x
      rw [Basis.repr_symm_apply, Finsupp.linearCombination_apply]
      simp [MonoidAlgebra.liftGroupLikeBialgHom, MonoidAlgebra.lift_apply, B]
    constructor
    · intro x y hxy
      rw [hlin, hlin] at hxy
      have := B.repr.symm.injective hxy
      exact MonoidAlgebra.ext this
    · intro y
      refine ⟨MonoidAlgebra.ofCoeff (B.repr y), ?_⟩
      rw [hlin]
      simp
  let e1 := BialgEquiv.ofBijective _ hbij
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := GroupLike k H)
  let e2 : Multiplicative (ZMod (finrank k H)) ≃* GroupLike k H :=
    zmodMulEquivOfGenerator hg hcard
  exact ⟨e1.symm.trans (MonoidAlgebra.domCongrBialgEquiv k k e2.symm)⟩

/-- On a finite-dimensional reduced commutative algebra the algebra maps to `k` span the dual. -/
lemma span_algHom (k H : Type) [Field k] [IsAlgClosed k] [CommRing H] [Algebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] :
    Submodule.span k (Set.range fun f : H →ₐ[k] k => (f.toLinearMap : Dual k H)) = ⊤ := by
  set W := Submodule.span k (Set.range fun f : H →ₐ[k] k => (f.toLinearMap : Dual k H)) with hW
  have h0 : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    have hj : x ∈ Ring.jacobson H := by
      rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
      intro I hI
      have : I.IsMaximal := hI
      letI : Field (H ⧸ I) := Ideal.Quotient.field I
      have : Algebra.IsAlgebraic k (H ⧸ I) := Algebra.IsAlgebraic.of_finite k (H ⧸ I)
      let f : (H ⧸ I) →ₐ[k] k := IsAlgClosed.lift
      have := hx _ (Submodule.subset_span ⟨f.comp (Ideal.Quotient.mkₐ k I), rfl⟩)
      have h2 : f (Ideal.Quotient.mk I x) = 0 := this
      exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero f).1 h2)
    rwa [IsSemisimpleRing.jacobson_eq_bot] at hj
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h0,
    Submodule.dualAnnihilator_bot]

/-- Products of algebra maps separate the points of `H ⊗ H`. -/
lemma sep (k H : Type) [Field k] [CommRing H] [Algebra k H] [FiniteDimensional k H]
    (hs : Submodule.span k (Set.range fun f : H →ₐ[k] k => (f.toLinearMap : Dual k H)) = ⊤)
    (z w : H ⊗[k] H) (h : ∀ f g : H →ₐ[k] k,
      Algebra.TensorProduct.lift f g (fun _ _ => .all ..) z =
        Algebra.TensorProduct.lift f g (fun _ _ => .all ..) w) : z = w := by
  have hd : ∀ (f g : H →ₐ[k] k) (u : H ⊗[k] H),
      Algebra.TensorProduct.lift f g (fun _ _ => .all ..) u =
        TensorProduct.dualDistrib k H H (f.toLinearMap ⊗ₜ g.toLinearMap) u := by
    intro f g u
    induction u with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k H H).surjective φ
  change TensorProduct.dualDistrib k H H t (z - w) = 0
  induction t with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | tmul a b =>
    have ha : a ∈ Submodule.span k
        (Set.range fun f : H →ₐ[k] k => (f.toLinearMap : Dual k H)) := hs ▸ Submodule.mem_top
    have hb : b ∈ Submodule.span k
        (Set.range fun f : H →ₐ[k] k => (f.toLinearMap : Dual k H)) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [add_tmul, map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [← smul_tmul', map_smul, LinearMap.smul_apply, hx, smul_zero]
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => rw [tmul_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [tmul_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]
      | mem y hy =>
        obtain ⟨g, rfl⟩ := hy
        have := h f g
        rw [hd, hd] at this
        rw [map_sub, this, sub_self]

/-- A commutative semisimple `H` of cyclic dimension is spanned by its group-likes. -/
lemma span_groupLike (k H : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hc : Nat.Coprime (finrank k H) (Nat.totient (finrank k H))) :
    Submodule.span k {a : H | IsGroupLikeElem k a} = ⊤ := by
  have hs := span_algHom k H
  let G := WithConv (H →ₐ[k] k)
  let v : G → Dual k H := fun f => f.ofConv.toLinearMap
  have hv : LinearIndependent k v := by
    have h1 := linearIndependent_monoidHom H k
    have h2 : LinearIndependent k (fun f : G => (((f.ofConv : H →ₐ[k] k) : H →* k) : H → k)) :=
      h1.comp (fun f : G => ((f.ofConv : H →ₐ[k] k) : H →* k)) (fun f g hfg => by
        apply WithConv.ofConv_injective
        ext x
        exact DFunLike.congr_fun hfg x)
    exact LinearIndependent.of_comp (LinearMap.ltoFun k H k k) h2
  have hsv : Submodule.span k (Set.range v) = ⊤ := by
    rw [← hs]
    congr 1
    ext x
    exact ⟨fun ⟨f, hf⟩ => ⟨f.ofConv, hf⟩, fun ⟨f, hf⟩ => ⟨WithConv.toConv f, hf⟩⟩
  let B : Basis G k (Dual k H) := Basis.mk hv hsv.ge
  have : Finite G := Module.Finite.finite_basis B
  have hcard : Nat.card G = finrank k H := by
    rw [← finrank_eq_nat_card_basis B, Subspace.dual_finrank_eq]
  have : IsCyclic G := szele G (by rw [hcard]; exact hc)
  letI : CommGroup G := IsCyclic.commGroup
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent G : ℕ) : k) := NeZero.charZero
  have hex : ∀ χ : G →* kˣ, ∃ h : H, ∀ f : G, f.ofConv h = χ f := by
    intro χ
    obtain ⟨h, hh⟩ := (Module.evalEquiv k H).surjective (B.constr k (fun f => ((χ f : kˣ) : k)))
    refine ⟨h, fun f => ?_⟩
    have h1 := LinearMap.congr_fun hh (B f)
    rw [Basis.constr_basis] at h1
    rw [← h1]
    simp [B, v]
  choose h hh using hex
  have hgl : ∀ χ, IsGroupLikeElem k (h χ) := by
    intro χ
    refine ⟨?_, ?_⟩
    · have := hh χ 1
      rw [map_one, Units.val_one] at this
      exact this
    · apply sep k H hs
      intro f g
      have h1 := AlgHom.convMul_apply (WithConv.toConv f) (WithConv.toConv g) (h χ)
      have h2 := hh χ (WithConv.toConv f * WithConv.toConv g)
      rw [map_mul, Units.val_mul, ← hh, ← hh] at h2
      refine h1.symm.trans (Eq.trans h2 ?_)
      simp
  let F : (G →* kˣ) → GroupLike k H := fun χ => ⟨h χ, hgl χ⟩
  have hF : Function.Injective F := by
    intro χ ψ he
    have he' : h χ = h ψ := congrArg GroupLike.val he
    ext f
    rw [← hh, ← hh, he']
  have hli := linearIndep_groupLikeVal (R := k) (A := H)
  have hli2 := hli.comp F hF
  have hn : Nat.card (G →* kˣ) = finrank k H := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, hcard]
  have : Finite (G →* kˣ) := hli2.finite
  letI := Fintype.ofFinite (G →* kˣ)
  have : Nonempty (G →* kˣ) := ⟨1⟩
  have := hli2.span_eq_top_of_card_eq_finrank (by rw [← Nat.card_eq_fintype_card, hn])
  rw [eq_top_iff, ← this]
  refine Submodule.span_mono ?_
  rintro _ ⟨χ, rfl⟩
  exact hgl χ

lemma comm_of_iso (k H : Type) [Field k] [Ring H] [HopfAlgebra k H] (n : ℕ)
    (e : H ≃ₐc[k] MonoidAlgebra k (Multiplicative (ZMod n))) (x y : H) : x * y = y * x := by
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

end Mo275278C2

open Mo275278C2 in
theorem OMA.solution : type_of% @OMA.S_mo_275278_c2.main := by
  intro k H _ _ _ _ _ _ _ hc
  have h1 : OMA.S_mo_275278_c2.IsTrivialHopf k H → ∀ x y : H, x * y = y * x := by
    rintro (hs | hs)
    · obtain ⟨e⟩ := iso_of_span k H hc hs
      exact comm_of_iso k H _ e
    · intro x y
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      have hφ : φ ∈ Submodule.span k
        (Set.range fun f : H →ₐ[k] k => (f.toLinearMap : Module.Dual k H)) :=
        hs ▸ Submodule.mem_top
      induction hφ using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
      | mem a ha =>
        obtain ⟨f, rfl⟩ := ha
        change f (x * y - y * x) = 0
        rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  have h2 : (∀ x y : H, x * y = y * x) → Submodule.span k {a : H | IsGroupLikeElem k a} = ⊤ := by
    intro h
    letI : CommRing H := { (inferInstance : Ring H) with mul_comm := h }
    exact span_groupLike k H hc
  refine ⟨⟨h1, fun h => Or.inl (h2 h)⟩, fun h => iso_of_span k H hc (h2 (h1 h)), ?_⟩
  rintro ⟨e⟩
  exact Or.inl (h2 (comm_of_iso k H _ e))
