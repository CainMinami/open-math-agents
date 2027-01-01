import OMAStatements.S_mo_478120_c2
namespace OMA.S_mo_478120_c2
open Module
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
variable {X Y : ArtinRep k A}

private lemma splitIso (hX : Indec X) (hY : Indec Y)
    (f : Hom X Y) (s : Hom Y X) (hs : f.comp s = LinearMap.id) :
    Function.Bijective f := by
  have hf (y : Y.V) : f (s y) = y := DFunLike.congr_fun hs y
  have he : s.comp f = LinearMap.id := by
    apply hX.2
    · ext x
      simp [hf]
    · intro hz
      let := hY.1
      obtain ⟨y, hy⟩ := exists_ne (0 : Y.V)
      have h : s (f (s y)) = 0 := DFunLike.congr_fun hz (s y)
      rw [hf] at h
      exact hy ((hf y).symm.trans (by rw [h, map_zero]))
  exact ⟨Function.LeftInverse.injective (g := s) (fun x => DFunLike.congr_fun he x),
    fun y => ⟨s y, hf y⟩⟩

private lemma defect [IsAlgClosed k] (hX : Indec X)
    (D : Submodule k (Hom X Y))
    (hd : ∀ f : Hom X Y, f ∈ D ↔ ¬ Function.Bijective f) :
    dim X Y = finrank k D + delta X Y := by
  classical
  unfold dim delta
  split
  next h =>
    obtain ⟨e⟩ := h
    let := hX.1
    have hne : D ≠ ⊤ := fun ht => (hd e.toLinearMap).mp (by rw [ht]; trivial) e.bijective
    have hlt : finrank k D < finrank k (Hom X Y) :=
      lt_of_le_of_ne D.finrank_le (fun he => hne (D.eq_top_of_finrank_eq he))
    let b : (D × k) →ₗ[k] Hom X Y :=
      { toFun := fun z => z.1.val + z.2 • e.toLinearMap
        map_add' := by intros; simp [add_smul]; abel
        map_smul' := by intros; simp [smul_add, mul_smul] }
    have hb : Function.Surjective b := by
      intro f
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((e.symm.toLinearMap.comp f).restrictScalars k)
      obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
      have hev : e.symm (f x) = c • x := hx.apply_eq_smul
      have hm : f - c • e.toLinearMap ∈ D := by
        apply (hd _).mpr
        intro hi
        apply hx.2
        apply hi.1
        rw [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
        apply e.symm.injective
        rw [hev]
        change c • x = e.symm.toLinearMap (c • e x)
        rw [LinearMap.map_smul_of_tower]; simp
      refine ⟨(⟨_, hm⟩, c), ?_⟩
      exact sub_add_cancel _ _
    have hu := LinearMap.finrank_le_finrank_of_surjective hb
    rw [finrank_prod, finrank_self] at hu
    omega
  next h =>
    have ht : D = ⊤ := top_unique fun f _ => (hd f).mpr fun hf =>
      h ⟨LinearEquiv.ofBijective f hf⟩
    rw [ht, finrank_top, add_zero]

private lemma simpleIndec (T : ArtinRep k A) [IsSimpleModule A T.V] : Indec T := by
  refine ⟨IsSimpleModule.nontrivial A T.V, fun e he hn => ?_⟩
  have hi := (e.injective_or_eq_zero.resolve_right hn)
  ext x
  exact hi (DFunLike.congr_fun he x)

private lemma preInj {F : ArtinRep k A} (q : Hom F X) (hq : Function.Surjective q)
    (Y : ArtinRep k A) : Function.Injective (pre q Y) := by
  intro f g h
  ext x
  obtain ⟨z, rfl⟩ := hq x
  exact DFunLike.congr_fun h z

private lemma rightDim [IsAlgClosed k] (X Y L E : ArtinRep k A) (i : Hom L E) (p : Hom E Y)
    (hx : Indec X) (hy : Indec Y) (h : RightMesh i p) :
    dim X L + dim X Y = dim X E + delta X Y := by
    obtain ⟨hi, he, hf⟩ := h.2 X
    have hd := defect (Y := Y) hx (post p X).range (by
      intro f
      constructor
      · rintro ⟨g, rfl⟩ hb
        let e := LinearEquiv.ofBijective (p.comp g) hb
        exact h.1 ⟨g.comp e.symm.toLinearMap, LinearMap.ext fun y => e.apply_symm_apply y⟩
      · exact fun hn => hf f fun ⟨s, hs⟩ => hn (splitIso hx hy f s hs))
    have hr := (post p X).finrank_range_add_finrank_ker
    rw [← he, LinearMap.finrank_range_of_inj hi] at hr
    rw [hd]
    unfold dim
    omega

private lemma sumTarget {ι : Type} [Fintype ι] (X : ArtinRep k A) (V : ι → ArtinRep k A) :
    dim X (sumRep V) = ∑ a, dim X (V a) := by
  refine (LinearEquiv.linearMapPi (R := A) (M₂ := X.V)
    (φ := fun a => (V a).V) k).symm.finrank_eq.trans ?_
  exact finrank_pi_fintype k

private lemma copiesDim {ι : Type} [Fintype ι] (X : ArtinRep k A)
    (V : ι → ArtinRep k A) (m : ι → ℕ) :
    (dim X (copies V m) : ℤ) = ∑ a, (dim X (V a) : ℤ) * m a := by
  simp [copies, sumTarget, mul_comm]

end OMA.S_mo_478120_c2

open OMA.S_mo_478120_c2 Module

theorem OMA.solution : type_of% @OMA.S_mo_478120_c2.main := by
  intro k A _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y n q hq
    have he : (relations q Y).ker = (pre q Y).range := by
      ext f
      constructor
      · intro hf
        have hz : f.comp (LinearMap.ker q).subtype = 0 := LinearMap.mem_ker.mp hf
        have hle : q.ker ≤ f.ker := fun x hx =>
          LinearMap.mem_ker.mpr (DFunLike.congr_fun hz ⟨x, hx⟩)
        let e := q.quotKerEquivOfSurjective hq
        refine ⟨(q.ker.liftQ f hle).comp e.symm.toLinearMap, ?_⟩
        ext x
        change q.ker.liftQ f hle (e.symm (e (q.ker.mkQ x))) = f x
        rw [e.symm_apply_apply]
        rfl
      · rintro ⟨g, rfl⟩
        apply LinearMap.mem_ker.mpr
        ext x
        change g (q x.val) = 0
        rw [LinearMap.mem_ker.mp x.property, map_zero]
    have hr := (relations q Y).finrank_range_add_finrank_ker
    rw [he, LinearMap.finrank_range_of_inj (preInj q hq Y), add_comm] at hr
    refine hr.trans ((LinearEquiv.piRing A Y.V (Fin n) k).finrank_eq.trans ?_)
    simp [finrank_pi_fintype]
  · intro P Y n q s hs
    have hq : Function.Surjective q := fun x => ⟨s x, DFunLike.congr_fun hs x⟩
    have he : (pre (s.comp q) Y).range = (pre q Y).range := by
      ext f
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g.comp s, rfl⟩
      · rintro ⟨g, rfl⟩
        refine ⟨g.comp q, ?_⟩
        ext x
        exact congrArg g (DFunLike.congr_fun hs (q x))
    rw [he, LinearMap.finrank_range_of_inj (preInj q hq Y)]
    rfl
  · intro ι κ _ _ X Y
    classical
    refine (LinearMap.lsum A (M := (sumRep Y).V) (fun i => (X i).V) k).symm.finrank_eq.trans ?_
    rw [finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (LinearEquiv.linearMapPi (R := A) (M₂ := (X i).V)
      (φ := fun j => (Y j).V) k).symm.finrank_eq.trans ?_
    exact finrank_pi_fintype k
  · exact rightDim
  · intro X Y E R i p hx hy h
    obtain ⟨hi, he, hf⟩ := h.2 Y
    have hd := defect (Y := Y) hx (pre i Y).range (by
      intro f
      constructor
      · rintro ⟨g, rfl⟩ hb
        let e := LinearEquiv.ofBijective (g.comp i) hb
        exact h.1 ⟨e.symm.toLinearMap.comp g, LinearMap.ext fun x => e.symm_apply_apply x⟩
      · intro hn
        apply hf
        rintro ⟨s, hs⟩
        have hb := splitIso hy hx s f hs
        apply hn
        exact ⟨Function.LeftInverse.injective (g := s) (fun x => DFunLike.congr_fun hs x),
          fun y => ⟨s y, hb.1 (DFunLike.congr_fun hs (s y))⟩⟩)
    have hr := (pre i Y).finrank_range_add_finrank_ker
    rw [← he, LinearMap.finrank_range_of_inj hi] at hr
    rw [hd]
    unfold dim
    omega
  · intro ι _ _ V l m hv hd hm
    symm
    apply Matrix.inv_eq_left_inv
    rw [mul_sub, mul_add, mul_one]
    ext a b
    obtain ⟨i, p, h⟩ := hm b
    have he := rightDim (V a) (V b) _ _ i p (hv a) (hv b) h
    have hi : (delta (V a) (V b) : ℤ) = (1 : Matrix ι ι ℤ) a b := by
      rw [Matrix.one_apply]
      by_cases hab : a = b
      · subst b
        rw [if_pos rfl, delta, if_pos ⟨LinearEquiv.refl A _⟩, Nat.cast_one]
      · rw [if_neg hab, delta, if_neg (mt (hd a b) hab), Nat.cast_zero]
    have hz := congrArg (Nat.cast : ℕ → ℤ) he
    rw [Nat.cast_add, Nat.cast_add, copiesDim, copiesDim, hi] at hz
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.map_apply]
    linear_combination hz
  · intro X hx hn
    classical
    have dx : delta X X = 1 := if_pos ⟨LinearEquiv.refl A X.V⟩
    constructor
    · rintro ⟨J, hj⟩
      have hjx := (hj X hx).trans dx
      have nt : Nontrivial J.V := by
        rcases subsingleton_or_nontrivial J.V with hs | ht
        · have hz : dim X J = 0 := finrank_zero_of_subsingleton
          omega
        exact ht
      have : IsArtinian A J.V := isArtinian_of_tower k inferInstance
      obtain ⟨S, hs⟩ := IsAtomic.exists_atom (Submodule A J.V)
      have : FiniteDimensional k S :=
        FiniteDimensional.of_injective (S.subtype.restrictScalars k) S.subtype_injective
      let T : ArtinRep k A := { V := S }
      have ht : IsSimpleModule A T.V := isSimpleModule_iff_isAtom.mpr hs
      have d : delta T X = 0 := if_neg fun ⟨e⟩ => hn (e.isSimpleModule_iff.mp ht)
      have hz := (hj T (simpleIndec T)).trans d
      have hp : 0 < dim T J := by
        apply finrank_pos_iff.mpr
        have := IsSimpleModule.nontrivial A T.V
        obtain ⟨x, h⟩ := exists_ne (0 : T.V)
        exact ⟨S.subtype, 0, fun he => h (S.subtype_injective
          ((DFunLike.congr_fun he x).trans (map_zero S.subtype).symm))⟩
      omega
    · rintro ⟨J, hj⟩
      have hjx := (hj X hx).trans dx
      have nt : Nontrivial J.V := by
        rcases subsingleton_or_nontrivial J.V with hs | ht
        · have hz : dim J X = 0 := finrank_zero_of_subsingleton
          omega
        exact ht
      have : IsNoetherian A J.V := isNoetherian_of_tower k inferInstance
      obtain ⟨S, hs⟩ := IsCoatomic.exists_coatom (Submodule A J.V)
      let T : ArtinRep k A := { V := J.V ⧸ S }
      have ht : IsSimpleModule A T.V := isSimpleModule_iff_isCoatom.mpr hs
      have d : delta X T = 0 := if_neg fun ⟨e⟩ => hn (e.isSimpleModule_iff.mpr ht)
      have hz := (hj T (simpleIndec T)).trans d
      have hp : 0 < dim J T := by
        apply finrank_pos_iff.mpr
        have := IsSimpleModule.nontrivial A T.V
        obtain ⟨x, h⟩ := exists_ne (0 : T.V)
        obtain ⟨y, rfl⟩ := S.mkQ_surjective x
        exact ⟨S.mkQ, 0, fun he => h (DFunLike.congr_fun he y)⟩
      omega
