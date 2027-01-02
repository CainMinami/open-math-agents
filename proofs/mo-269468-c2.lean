import OMAStatements.S_mo_269468_c2

/-!
取多项式环与三点消失理想的商模所成的平方零扩张。其幂零根的零化子
在约化环中恢复这三个点。基变换同构诱导半线性自同构，约化后由一次
多项式给出。因此三个点的差比只能取有限多个值，而题设中 T 的像两两不同。
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TrivSqZeroExt
noncomputable section
namespace MarkedLine
variable {K : Type} [Field K]

private theorem liftIso {R : Type} [CommRing R] (c : K →+* R) (a : K ≃+* K)
    (i : (Over.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))).obj
      (Over.mk (Spec.map (CommRingCat.ofHom c))) ≅ Over.mk (Spec.map (CommRingCat.ofHom c))) :
    ∃ e : R ≃+* R, ∀ x, e (c x) = c (a x) := by
  let b := CommRingCat.ofHom a.toRingHom
  let d := CommRingCat.ofHom c
  have : IsIso b := ⟨CommRingCat.ofHom a.symm.toRingHom,
    by ext x; exact a.symm_apply_apply x, by ext x; exact a.apply_symm_apply x⟩
  let f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) :=
    i.inv.left ≫ pullback.fst (Spec.map d) (Spec.map b)
  have : IsIso (Spec.map b) := ⟨Spec.map (inv b), by rw [← Spec.map_comp]; simp, by rw [← Spec.map_comp]; simp⟩
  have : IsIso i.inv.left := (Over.forget _).map_isIso i.inv
  have : IsIso (pullback.fst (Spec.map d) (Spec.map b)) := by infer_instance
  have : IsIso f := by unfold f; infer_instance
  have hf : f ≫ Spec.map d = Spec.map d ≫ Spec.map b := by
    have w : i.inv.left ≫ pullback.snd (Spec.map d) (Spec.map b) = Spec.map d := Over.w i.inv
    unfold f; rw [Category.assoc, pullback.condition, ← Category.assoc, w]
  have h : d ≫ Spec.preimage f = b ≫ d := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hf]
  have hi (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R)) [IsIso g] :
      Spec.preimage g ≫ Spec.preimage (inv g) = 𝟙 _ := by
    apply Spec.map_injective
    simp [Spec.map_comp]
  refine ⟨{ (Spec.preimage f).hom with
            invFun := (Spec.preimage (inv f)).hom
            left_inv := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hi f)) x
            right_inv := fun x => ?_ }, fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x⟩
  have hh := hi (inv f)
  rw [IsIso.inv_inv] at hh
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) x

variable (I : Ideal K[X])
private abbrev A := TrivSqZeroExt K[X] (K[X] ⧸ I)
private abbrev inc := inlHom K[X] (K[X] ⧸ I)
private abbrev proj : A I →+* K[X] := (fstHom K[X] K[X] (K[X] ⧸ I)).toRingHom

private lemma kill (e : A I ≃+* A I) (m : K[X] ⧸ I) :
    (e (inr m)).fst = 0 := by
  have h := congrArg (fun z : A I => (e z).fst) (inr_mul_inr K[X] m m)
  change (e (inr m * inr m)).fst = (e 0).fst at h
  rw [map_mul, fst_mul, map_zero, fst_zero] at h
  exact mul_self_eq_zero.mp h

private lemma reduce (e : A I ≃+* A I) (z : A I) :
    (e (inc I z.fst)).fst = (e z).fst := by
  conv => rhs; rw [← inl_fst_add_inr_snd_eq z, map_add, fst_add, kill, add_zero]
  rfl

private lemma preserve (e : A I ≃+* A I) (z : A I) (hz : z.fst ∈ I) :
    (e z).fst ∈ I := by
  let w : A I := inr (1 : K[X] ⧸ I)
  let y := e.symm w
  have hy : y.fst = 0 := kill I e.symm _
  have hzy : z * y = 0 := by
    ext
    · simp [hy]
    · rw [snd_mul, hy, MulOpposite.op_zero, zero_smul, add_zero, snd_zero]
      change Ideal.Quotient.mk I z.fst * y.snd = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, zero_mul]
  have h : e z * w = 0 := by simpa [y] using congrArg e hzy
  have hh := congrArg TrivSqZeroExt.snd h
  simp [w] at hh
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mk I (e z).fst * 1 = 0 at hh
  simpa using hh

private lemma linear (F : K[X] →+* K[X]) (a : K ≃+* K)
    (hc : ∀ x, F (C x) = C (a x)) (hs : Function.Surjective F) :
    ∃ m b : K, m ≠ 0 ∧ ∀ P x, eval x (F P) = a (eval (a.symm (b + m*x)) P) := by
  let g := F X
  have form (P : K[X]) : F P = (P.map a.toRingHom).comp g := by
    have eq : F = eval₂RingHom (C.comp a.toRingHom) g := by
      apply Polynomial.ringHom_ext
      · intro x; simp [hc]
      · simp [g]
    rw [eq]; change eval₂ (C.comp a.toRingHom) g P = _
    unfold Polynomial.comp; rw [eval₂_map]
  obtain ⟨P,hP⟩ := hs X
  rw [form] at hP
  have hd := congrArg natDegree hP
  rw [natDegree_comp, natDegree_X] at hd
  have dg : g.natDegree = 1 := Nat.eq_one_of_dvd_one ⟨_, hd.symm.trans (Nat.mul_comm _ _)⟩
  have hg : g = C (g.coeff 0) + C (g.coeff 1) * X := by
    simpa [dg, Finset.sum_range_succ] using g.as_sum_range_C_mul_X_pow
  refine ⟨g.coeff 1, g.coeff 0, ?_, ?_⟩
  · rw [← dg]; exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at dg)
  · intro Q x
    rw [form, eval_comp]
    conv => lhs; rw [hg]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    rw [← eval₂_eq_eval_map]
    conv => lhs; arg 2; rw [← a.apply_symm_apply (g.coeff 0 + g.coeff 1 * x)]
    exact eval₂_at_apply (p := Q) a.toRingHom (a.symm (g.coeff 0 + g.coeff 1 * x))

private def marks (t : K) : Ideal K[X] :=
  RingHom.ker (evalRingHom 0) ⊓ RingHom.ker (evalRingHom 1) ⊓ RingHom.ker (evalRingHom t)

private def line (t : K) : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom ((inc (marks t)).comp C)))

private def ratios (t : K) : Set K :=
  (fun q : K × K × K => (q.2.2 - q.1) / (q.2.1 - q.1)) ''
    ({0,1,t} ×ˢ ({0,1,t} ×ˢ {0,1,t}))

private lemma bound (t : K) (a : K ≃+* K)
    (i : (Over.pullback (Spec.map (CommRingCat.ofHom a.toRingHom))).obj (line t) ≅ line t) :
    a t ∈ ratios t := by
  let J := marks t
  obtain ⟨e,he⟩ := liftIso ((inc J).comp C) a i
  let F := (proj J).comp (e.symm.toRingHom.comp (inc J))
  have hc (x : K) : F (C x) = C (a.symm x) := by
    have h := he (a.symm x)
    rw [a.apply_symm_apply] at h
    change (e.symm (((inc J).comp C) x)).fst = _
    rw [← h, e.symm_apply_apply]
    rfl
  have hs : Function.Surjective F := by
    intro P
    refine ⟨(e (inc J P)).fst, ?_⟩
    change (e.symm (inc J _)).fst = _
    rw [reduce, e.symm_apply_apply]
    rfl
  obtain ⟨m,b,hm,hl⟩ := linear F a.symm hc hs
  let P : K[X] := X * (X - 1) * (X - C t)
  have hp : P ∈ J := by
    change (eval 0 P = 0 ∧ eval 1 P = 0) ∧ eval t P = 0
    simp [P]
  have hq : F P ∈ J := preserve J e.symm (inc J P) hp
  change (eval 0 (F P) = 0 ∧ eval 1 (F P) = 0) ∧ eval t (F P) = 0 at hq
  let u := fun x => a (b + m*x)
  have mem (x : K) (hx : eval x (F P) = 0) : u x ∈ ({0,1,t} : Set K) := by
    rw [hl] at hx
    have h : eval (u x) P = 0 := a.symm.injective (hx.trans (map_zero a.symm).symm)
    simpa [P, sub_eq_zero, or_assoc] using h
  refine ⟨(u 0, u 1, u t), ⟨mem _ hq.1.1, mem _ hq.1.2, mem _ hq.2⟩, ?_⟩
  simp [u, mul_div_cancel_left₀, hm]

end MarkedLine

open MarkedLine

theorem OMA.solution : type_of% @OMA.S_mo_269468_c2.main := by
  intro p hp K T a ha
  have inj : Function.Injective (fun n => a n T) := by
    intro n m h
    change a n T = a m T at h
    rw [ha, ha] at h
    have eq := add_left_cancel h
    unfold T at eq
    rw [HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow] at eq
    have d := congrArg HahnSeries.order eq
    rw [HahnSeries.order_single one_ne_zero, HahnSeries.order_single one_ne_zero] at d
    simpa using d
  have fin : ({0,1,T} : Set K).Finite := by simp
  have hr : (ratios T).Finite := (fin.prod (fin.prod fin)).image _
  obtain ⟨N,hN⟩ := (hr.preimage inj.injOn).bddAbove
  refine ⟨line T, fun k => N + 1 + k, fun i j h => by dsimp; omega, ?_⟩
  rintro k ⟨i⟩
  have h : N + 1 + k ≤ N := hN (show N + 1 + k ∈ (fun n => a n T) ⁻¹' ratios T from
    bound T _ i)
  omega
