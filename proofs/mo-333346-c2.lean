import OMAStatements.S_mo_333346_c2

namespace OMA.S_mo_333346_c2
open CategoryTheory Polynomial Sheaf

noncomputable section
variable {U V : Site}

instance (U : Site) : Algebra.FinitePresentation ℂ (Coord U) := U.unop.property

def arrow (φ : Coord U →ₐ[ℂ] Coord V) : V ⟶ U :=
  (ObjectProperty.homMk (P := fp) (X := U.unop) (Y := V.unop) (CommAlgCat.ofHom φ)).op

lemma arrow_ext {f g : V ⟶ U} (h : res f = res g) : f = g :=
  Quiver.Hom.unop_inj (ObjectProperty.hom_ext fp (CommAlgCat.hom_ext h))

def largest : GrothendieckTopology Site where
  sieves U := {S | S ∈ canonicalTopology Site U ∧
    ∀ L : Site, IsLocalRing (Coord L) → ∀ f : L ⟶ U, S f}
  top_mem' U := ⟨(canonicalTopology _).top_mem U, fun _ _ _ => trivial⟩
  pullback_stable' _ _ _ f h :=
    ⟨(canonicalTopology _).pullback_stable f h.1, fun L hl g => h.2 L hl (g ≫ f)⟩
  transitive' _ _ hs R hr :=
    ⟨(canonicalTopology _).transitive hs.1 R fun _ _ h => (hr h).1,
      fun L hl f => by simpa using (hr (hs.2 L hl f)).2 L hl (𝟙 L)⟩

lemma criterion (U : Site) (S : Sieve U) : S ∈ largest U ↔
    (∀ (V : Site) (f : V ⟶ U), Glues (S.pullback f)) ∧
    (∀ (L : Site), IsLocalRing (Coord L) → ∀ f : L ⟶ U, S f) := by
  refine and_congr_left' ⟨fun h _ f => ?_, fun h => mem_finestTopology_of_forall_isSheafFor ?_⟩
  · exact Presieve.isSheafFor_of_nat_equiv (P₂ := unopUnop _ ⋙ fp.ι ⋙ forget _)
      (fun W => (⟨fun p => res p X, fun a => arrow (aeval a),
        fun _ => arrow_ext (algHom_ext (aeval_X _)), aeval_X⟩ : (W ⟶ line) ≃ Coord W)) (fun _ _ _ _ => rfl)
      (isSheaf_yoneda_obj line _ ((canonicalTopology _).pullback_stable f h))
  rintro _ ⟨T, rfl⟩ V f x hx
  have hs := h V f
  let I := Σ W, {g : W ⟶ V // S.pullback f g}
  let ρ : Coord V →ₐ[ℂ] ∀ i : I, Coord i.1 := AlgHom.pi fun i => res i.2.1
  let σ : Coord T →ₐ[ℂ] ∀ i : I, Coord i.1 := AlgHom.pi fun i => res (x _ i.2.2)
  have hρ : Function.Injective ρ := fun a b h =>
    (hs (fun _ g _ => res g b) fun _ _ _ _ _ _ _ _ _ e => congrArg (res · b) e).unique
      (fun _ g hg => congrFun h ⟨_, g, hg⟩) fun _ _ _ => rfl
  have hσ a : σ a ∈ ρ.range := by
    obtain ⟨b, hb, -⟩ := hs (fun _ g hg => res (x g hg) a) fun _ _ _ g k _ _ hu hv e =>
      congrArg (res · a) (hx g k hu hv e)
    exact ⟨b, funext fun i => hb _ i.2.2⟩
  let e := AlgEquiv.ofInjective ρ hρ
  let φ := e.symm.toAlgHom.comp (σ.codRestrict _ hσ)
  have hφ a : ρ (φ a) = σ a := congrArg Subtype.val (e.apply_symm_apply _)
  exact ⟨arrow φ, fun _ g hg => arrow_ext (AlgHom.ext fun a => congrFun (hφ a) ⟨_, g, hg⟩),
    fun q hq => arrow_ext (AlgHom.ext fun a =>
      hρ ((funext fun i => congrArg (res · a) (hq _ i.2.2)).trans (hφ a).symm))⟩

abbrev Quad {R : Type} [CommRing R] (a : R) := QuadraticAlgebra R a 0

abbrev double (a : Coord U) : Site :=
  .op ⟨.of ℂ (Quad a),
    Algebra.FinitePresentation.of_finiteType.mp (.trans (S := Coord U) inferInstance inferInstance)⟩

def proj (a : Coord U) : double a ⟶ U :=
  arrow (IsScalarTower.toAlgHom ℂ (Coord U) _)

end
end OMA.S_mo_333346_c2

open OMA.S_mo_333346_c2 CategoryTheory Polynomial QuadraticAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_333346_c2.main :=
by
  refine ⟨largest, ⟨⟨⟨fun _ _ h => h.1⟩, fun L hl _ h => Sieve.id_mem_iff_eq_top.mp (h.2 L hl (𝟙 L))⟩,
    fun K (hk : Admissible K) U _ h => ⟨hk.1.le_canonical U h, fun L hl f =>
      (Sieve.mem_iff_pullback_eq_top f).mpr (hk.2 L hl _ (K.pullback_stable f h))⟩⟩, criterion,
    ⟨fun _ f => IsSquare (res f X) ∨ IsUnit (res f X) ∨ IsNilpotent (res f X),
      fun h g => h.imp (·.map (res g)) (.imp (·.map (res g)) (·.map (res g)))⟩,
    (criterion _ _).mpr ⟨fun V f x hx => ?_, fun L hl f => .inr (or_iff_not_imp_left.mpr fun ha => ?_)⟩,
    fun _ _ => Iff.rfl, fun n Y f hf hcover => ?_⟩
  · have hp : IsSquare (res (proj (res f X) ≫ f) X) := ⟨_, omega_mul_omega_eq_mk.symm⟩
    refine ⟨re (x _ (.inl hp)), fun W g hg => ?_, fun c hc => congrArg re (hc _ (.inl hp))⟩
    let φ : Quad (res f X) →ₐ[ℂ] Quad (res g (res f X)) := by
      refine' { toFun := fun z => ⟨res g z.re, res g z.im⟩, .. }
      all_goals intros; ext <;> simp [re_one, im_one, Algebra.algebraMap_eq_smul_one]
    exact congrArg re (hx (arrow (U := double (res f X)) (V := double (res g (res f X))) φ) (proj _) (.inl hp) hg
      (arrow_ext (AlgHom.ext fun b => congrArg (mk (res g b)) (map_zero (res g)))))
  · have : IsJacobsonRing (Coord L) := isJacobsonRing_of_finiteType (A := ℂ)
    rw [← mem_nilradical, nilradical, Ideal.zero_eq_bot, Ideal.radical_eq_jacobson,
      IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact ha
  let k i := nilpotencyClass (res (f i) X)
  let N := Finset.univ.sup k
  let R := AdjoinRoot ((X : ℂ[X]) ^ (N + 2))
  let w : R := AdjoinRoot.root _
  have hnw : w ^ (N + 1) ≠ 0 := fun h => by
    have := (pow_dvd_pow_iff X_ne_zero not_isUnit_X).mp
      (AdjoinRoot.mk_eq_zero.mp ((map_pow _ _ _).trans h))
    omega
  have hw : IsNilpotent w := ⟨N + 2, (map_pow (AdjoinRoot.mk _) X _).symm.trans AdjoinRoot.mk_self⟩
  have : Nontrivial R := nontrivial_of_ne _ _ hnw
  have : IsLocalRing R := .of_isUnit_or_isUnit_one_sub_self fun a => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    have hn := (Commute.all w (AdjoinRoot.mk _ p.divX)).isNilpotent_mul_right hw
    rw [← p.X_mul_divX_add, map_add, map_mul]
    by_cases h : p.coeff 0 = 0
    · exact .inr (by simpa [h] using hn.isUnit_one_sub)
    · exact .inl (hn.isUnit_add_right_of_commute ((isUnit_C.mpr (Ne.isUnit h)).map _) (.all _ _))
  let L : Site := .op ⟨.of ℂ R, inferInstance⟩
  obtain ⟨i, g, hg⟩ := (Sieve.mem_ofArrows_iff Y f _).mp
    (hcover.2 L this (arrow (V := L) (aeval w)))
  have e : res g (res (f i) X) = w := (congrArg (res · X) hg).symm.trans (aeval_X w)
  rcases hf i with hs | hu | he
  · obtain ⟨z, hz⟩ : IsSquare w := e ▸ hs.map (res g)
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    have h := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp (hz.trans (map_mul _ q q).symm))
    have h0 : q.coeff 0 = 0 := by simpa [mul_coeff_zero] using h 0 (by omega)
    simpa [mul_coeff_one, h0] using h 1 (by omega)
  · exact hw.not_isUnit (e ▸ hu.map (res g))
  · exact hnw (by
      rw [← e, ← map_pow, pow_eq_zero_of_le (Nat.le_succ_of_le (Finset.le_sup (f := k) (Finset.mem_univ i)))
        (pow_nilpotencyClass he), map_zero])
