import OMAStatements.S_mo_438565_c2

-- Upstream: lefttosolve statements/mo-438565-c2.lean (declaration OMA.S_mo_438565_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof: the two products agree factor by factor. At a closed point `x` the morphism
-- `Spec κ(x) ⟶ X ⟶ Spec 𝔽_p` is a closed immersion followed by a morphism locally of finite type
-- into a Jacobson scheme, hence finite (Mathlib's `isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`,
-- a form of Zariski's lemma), so `κ(x)` is a finite-dimensional `𝔽_p`-vector space and
-- `N x = p ^ deg x`; then `(p ^ deg x) ^ (-s) = p ^ (-s · deg x)`.

open OMA.S_mo_438565_c2 AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_438565_c2.main := by
  intro p _ X f _ s
  congr 1
  funext x
  have hx : IsClosed {(x : X)} := x.2
  have hfinite : IsFinite (X.fromSpecResidueField x ≫ f) := by
    rw [isClosed_singleton_iff_isClosedImmersion] at hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  have hfin : (structMap f x).Finite := by
    change (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.Finite
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact hfinite
  let _ := (structMap f x).toAlgebra
  have : Module.Finite (ZMod p) (X.residueField x) := hfin
  have hc : Nat.card (X.residueField x) = p ^ deg f x := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rfl
  rw [hc, Nat.cast_pow, mul_comm, Real.rpow_natCast_mul (Nat.cast_nonneg p)]
