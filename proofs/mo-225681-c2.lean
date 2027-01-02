import OMAStatements.S_mo_225681_c2

open OMA.S_mo_225681_c2
open scoped TensorProduct

namespace OMA.S_mo_225681_c2

variable {K G H A C : Type} [Field K] [Group G] [Group H]
  [CommRing A] [Algebra K A] [CommRing C] [Algebra K C]

-- Apply the invariant-line criterion to the constants in the regular representation.
private theorem integral (X : AffineGroup K G A) (hX : Reductive X) :
    ∃ I : A →ₗ[K] K, I 1 = 1 ∧ ∀ g a, I (X.right g a) = I a := by
  let R : RationalRep X A :=
    { act := fun g => (X.right g).toLinearEquiv.toLinearMap
      unit := by
        intro a
        apply X.separate
        intro x
        change X.point x (X.right 1 a) = _
        rw [X.right_eval, mul_one]
      mul := by
        intro g h a
        apply X.separate
        intro x
        change X.point x (X.right (g * h) a) = X.point x (X.right g (X.right h a))
        rw [X.right_eval, X.right_eval, X.right_eval, mul_assoc]
      regular := by
        intro a
        obtain ⟨n, u, v, huv⟩ := X.mul_regular a
        refine ⟨n, v, u, fun g => X.separate _ _ fun x => ?_⟩
        change X.point x (X.right g a) = _
        rw [X.right_eval, huv, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm] }
  have h1 : (1 : A) ≠ 0 := fun h => one_ne_zero
    (by simpa only [map_one, map_zero] using congrArg (X.point 1) h : (1 : K) = 0)
  exact hX A R 1 h1 (fun g => map_one (X.right g))

-- Average a matrix coefficient of a functional taking the value 1 at v.
private theorem ofIntegral (X : AffineGroup K G A) (I : A →ₗ[K] K)
    (hI : I 1 = 1) (inv : ∀ g a, I (X.right g a) = I a) : Reductive X := by
  intro V _ _ ρ v hv hfix
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hv
  have coeff (w : V) : ∃ a : A, ∀ g, X.point g a = l (ρ.act g w) := by
    obtain ⟨n, f, u, h⟩ := ρ.regular w
    refine ⟨∑ i, l (u i) • f i, fun g => ?_⟩
    rw [h, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  choose c hc using coeff
  let F : V →ₗ[K] A :=
    { toFun := c
      map_add' := by
        intro u w
        apply X.separate
        intro x
        rw [hc, map_add, map_add, map_add, hc, hc]
      map_smul' := by
        intro k w
        apply X.separate
        intro x
        simp only [hc, map_smul, RingHom.id_apply] }
  refine ⟨I.comp F, ?_, ?_⟩
  · have cv : c v = 1 := X.separate _ _ fun g => by rw [hc, hfix, hl, map_one]
    change I (c v) = 1
    rw [cv, hI]
  · intro g w
    have cg : c (ρ.act g w) = X.right g (c w) := by
      apply X.separate
      intro x
      rw [hc, X.right_eval, hc, ρ.mul]
    change I (c (ρ.act g w)) = I (c w)
    rw [cg, inv]

-- First evaluate the A factor, then recover each coefficient in a basis of C.
private theorem product_ext (X : AffineGroup K G A) (Y : AffineGroup K H C)
    (s t : A ⊗[K] C) (h : ∀ x y, productEval X Y x y s = productEval X Y x y t) :
    s = t := by
  let slice (x : G) := (TensorProduct.lid K C).toLinearMap.comp
    ((X.point x).toLinearMap.rTensor C)
  have ev (x : G) (y : H) (z : A ⊗[K] C) :
      Y.point y (slice x z) = productEval X Y x y z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change Y.point y (X.point x a • c) = X.point x a * Y.point y c
      rw [map_smul, smul_eq_mul]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have hs (x : G) : slice x s = slice x t :=
    Y.separate _ _ fun y => by rw [ev, ev, h]
  let b := Module.Free.chooseBasis K C
  apply (b.baseChange A).repr.injective
  ext i
  apply X.separate
  intro x
  have co (z : A ⊗[K] C) :
      X.point x ((b.baseChange A).repr z i) = b.repr (slice x z) i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change X.point x ((b.baseChange A).repr (a ⊗ₜ[K] c) i) =
        b.repr (X.point x a • c) i
      simp only [Module.Basis.baseChange_repr_tmul, map_smul, Finsupp.smul_apply,
        smul_eq_mul, mul_comm]
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
  rw [co, co, hs]

private theorem eval_translate (X : AffineGroup K G A) (Y : AffineGroup K H C)
    (x : G) (y h : H) (z : A ⊗[K] C) :
    productEval X Y x y ((Y.right h).toLinearEquiv.toLinearMap.lTensor A z) =
      productEval X Y x (y * h) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    change X.point x a * Y.point y (Y.right h c) = X.point x a * Y.point (y * h) c
    rw [Y.right_eval]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

end OMA.S_mo_225681_c2

theorem OMA.solution : type_of% @OMA.S_mo_225681_c2.main := by
  intro K G H A C _ _ _ _ _ _ _ _ _ X Y ι _ hX hQ
  obtain ⟨I, hI, inv⟩ := integral X hX
  obtain ⟨B, _, fixed, flat, e, he⟩ := hQ
  have equiv (h : H) (a b : A) : e (a ⊗ₜ[B] X.right (ι h) b) =
      (Y.right h).toLinearEquiv.toLinearMap.lTensor A (e (a ⊗ₜ[B] b)) := by
    apply product_ext X Y
    intro x y
    rw [eval_translate, he, he, X.right_eval, map_mul ι y h, mul_assoc x (ι y) (ι h)]
  -- The largest B-submodule in the kernel of the normalized integral.
  let D : Submodule B A :=
    { carrier := {x | ∀ b : B, I (b • x) = 0}
      zero_mem' := by intro b; simp
      add_mem' := by
        intro x y hx hy b
        rw [smul_add, map_add, hx b, hy b, add_zero]
      smul_mem' := by
        intro b x hx c
        rw [← mul_smul]
        exact hx (c * b) }
  have unit_ne : D.mkQ 1 ≠ 0 := by
    intro bad
    have hmem : (1 : A) ∈ D := (Submodule.Quotient.mk_eq_zero D).mp bad
    have h := hmem (1 : B)
    rw [one_smul, hI] at h
    exact one_ne_zero h
  -- Multiplication by an invariant commutes with H-translation.
  have diff (h : H) (a : A) : D.mkQ (X.right (ι h) a) = D.mkQ a := by
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    intro b
    have hb := (fixed b.val).mp b.property h
    change I (b.val * (X.right (ι h) a - a)) = 0
    rw [mul_sub, map_sub, sub_eq_zero]
    simpa only [map_mul, hb] using inv (ι h) (b.val * a)
  -- Faithful flatness keeps the image of 1 nonzero after base change.
  let q := D.mkQ.baseChange A
  have qne : q 1 ≠ 0 := by
    rw [Algebra.TensorProduct.one_def, show q = D.mkQ.baseChange A from rfl,
      LinearMap.baseChange_tmul, Ne, Module.FaithfullyFlat.one_tmul_eq_zero_iff]
    exact unit_ne
  let T := (q.comp e.symm.toLinearMap).restrictScalars K
  have Tne : T 1 ≠ 0 := by
    change q (e.symm 1) ≠ 0
    rw [map_one]
    exact qne
  -- Transfer invariance across the torsor isomorphism on pure tensors,
  -- then use additivity on the entire tensor product.
  have transport (h : H) (z : A ⊗[K] C) :
      T ((Y.right h).toLinearEquiv.toLinearMap.lTensor A z) = T z := by
    obtain ⟨w, rfl⟩ := e.surjective z
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [← equiv]
      change q (e.symm (e _)) = q (e.symm (e _))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      simp only [q, LinearMap.baseChange_tmul, diff]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  -- Restriction to 1 ⊗ K[H], followed by a scalar-valued linear functional.
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one K Tne
  let j : C →ₐ[K] A ⊗[K] C := Algebra.TensorProduct.includeRight
  refine ofIntegral Y (L.comp (T.comp j.toLinearMap)) ?_ ?_
  · change L (T (j 1)) = 1
    rw [map_one, hL]
  · intro h c
    change L (T (j (Y.right h c))) = L (T (j c))
    exact congrArg L (transport h (j c))
