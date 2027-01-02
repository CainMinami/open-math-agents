import OMAStatements.S_mo_275369_c2

open OMA.S_mo_275369_c2
open scoped commutatorElement

namespace TensorConstruction

variable {G : Type} [Group G] {M N : Subgroup G} [M.Normal] [N.Normal]

private theorem act_one (x : M) : act (1 : G) x = x := by
  apply Subtype.ext
  simp [act]

private theorem act_comp (g h : G) (x : M) : act g (act h x) = act (g * h) x := by
  apply Subtype.ext
  simp [act, mul_assoc]

private theorem act_mul (g : G) (x a : M) : act g (x * a) = act g x * act g a := by
  apply Subtype.ext
  simp [act, mul_assoc]

private theorem left_rel (x a : M) (y : N) :
    tensor (x * a) y = tensor (act x.val a) (act x.val y) * tensor x y :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relations M N)
    (x := FreeGroup.of (x * a, y))
    (y := FreeGroup.of (act x.val a, act x.val y) * FreeGroup.of (x, y))
    (.inl ⟨x, a, y, rfl⟩)

private theorem right_rel (x : M) (y b : N) :
    tensor x (y * b) = tensor x y * tensor (act y.val x) (act y.val b) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relations M N)
    (x := FreeGroup.of (x, y * b))
    (y := FreeGroup.of (x, y) * FreeGroup.of (act y.val x, act y.val b))
    (.inr ⟨x, y, b, rfl⟩)

private def bracket (p : M × N) : ↥⁅M, N⁆ :=
  ⟨⁅p.1.val, p.2.val⁆, Subgroup.commutator_mem_commutator p.1.property p.2.property⟩

private theorem respects (r : FreeGroup (M × N)) (hr : r ∈ relations M N) :
    FreeGroup.lift bracket r = 1 := by
  rcases hr with ⟨x, a, y, rfl⟩ | ⟨x, y, b, rfl⟩ <;>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] <;>
    apply Subtype.ext <;> simp only [bracket, act, Subgroup.coe_mul, commutatorElement_def] <;> group

private def κ (M N : Subgroup G) [M.Normal] [N.Normal] : Tensor M N →* ↥⁅M, N⁆ :=
  PresentedGroup.toGroup (respects (M := M) (N := N))

private theorem eval_tensor (x : M) (y : N) :
    (κ M N (tensor x y)).val = ⁅x.val, y.val⁆ := by
  unfold κ tensor
  rw [PresentedGroup.toGroup.of]
  rfl

private theorem onto : Function.Surjective (κ M N) := by
  have h : ⁅M, N⁆ ≤ (⁅M, N⁆.subtype.comp (κ M N)).range := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact ⟨tensor (⟨x, hx⟩ : M) (⟨y, hy⟩ : N), eval_tensor _ _⟩
  intro u
  obtain ⟨t, ht⟩ := h u.property
  exact ⟨t, Subtype.ext ht⟩

/- 按两种顺序展开 (xa) ⊗ (yb)，得到张量积中的共轭公式。 -/
private theorem cross (x a : M) (y b : N) :
    tensor (act (x.val * y.val) a) (act (x.val * y.val) b) * tensor x y =
      tensor x y * tensor (act (y.val * x.val) a) (act (y.val * x.val) b) := by
  have h := (left_rel x a (y * b)).symm.trans (right_rel (x * a) y b)
  rw [act_mul, right_rel, right_rel, act_mul, left_rel, left_rel] at h
  have eqc (g k : G) (z : G) (hz : z = g * k * g⁻¹) :
      z * g = g * k := by rw [hz, mul_assoc, inv_mul_cancel, mul_one]
  have e₁ : (act x.val y).val * x.val = x.val * y.val := eqc _ _ _ rfl
  have e₂ : (act y.val x).val * y.val = y.val * x.val := eqc _ _ _ rfl
  simp only [act_comp, e₁, e₂, mul_assoc, mul_right_inj] at h
  apply mul_right_cancel (b := tensor (act y.val x) (act y.val b))
  simpa only [mul_assoc] using h

private theorem peiffer (x a : M) (y b : N) :
    tensor x y * tensor a b * (tensor x y)⁻¹ =
    tensor (act ⁅x.val, y.val⁆ a) (act ⁅x.val, y.val⁆ b) := by
  have h := cross x (act (y.val * x.val)⁻¹ a) y (act (y.val * x.val)⁻¹ b)
  simp only [act_comp, mul_inv_cancel, act_one] at h
  simp only [mul_inv_rev, ← mul_assoc,
    ← commutatorElement_def] at h
  exact mul_inv_eq_iff_eq_mul.mpr h.symm

private theorem central : (κ M N).ker ≤ Subgroup.center (Tensor M N) := by
  let P (t : Tensor M N) := ∀ (a : M) (b : N),
    t * tensor a b * t⁻¹ =
      tensor (act (κ M N t).val a) (act (κ M N t).val b)
  let S : Subgroup (Tensor M N) := {
    carrier := {t | P t}
    one_mem' := by
      change P 1
      intro a b
      simp [act_one]
    mul_mem' := by
      intro t u ht hu
      change P t at ht
      change P u at hu
      intro a b
      rw [show t * u * tensor a b * (t * u)⁻¹ =
        t * (u * tensor a b * u⁻¹) * t⁻¹ by group, hu, ht, map_mul,
        Subgroup.coe_mul, act_comp, act_comp]
    inv_mem' := by
      intro t ht
      change P t at ht
      intro a b
      rw [map_inv, Subgroup.coe_inv]
      have he := ht (act (κ M N t).val⁻¹ a) (act (κ M N t).val⁻¹ b)
      simp only [act_comp, mul_inv_cancel, act_one] at he
      rw [← he]
      group }
  intro t ht
  have h : P t := PresentedGroup.generated_by (relations M N) S (by
    rintro ⟨x,y⟩
    change P (tensor x y)
    intro a b
    rw [eval_tensor]
    exact peiffer x a y b) t
  have kt := MonoidHom.mem_ker.mp ht
  have hc (u : Tensor M N) : u ∈ Subgroup.centralizer ({t} : Set (Tensor M N)) := by
    apply PresentedGroup.generated_by
    rintro ⟨x,y⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl'
    obtain rfl := Set.mem_singleton_iff.mp rfl'
    have he := h x y
    rw [kt, Subgroup.coe_one, act_one, act_one] at he
    exact mul_inv_eq_iff_eq_mul.mp he
  exact Subgroup.mem_center_iff.mpr fun u =>
    (Subgroup.mem_centralizer_iff.mp (hc u) t rfl).symm

/- 模掉中心子群后若所得商群有限，则交换子取值有限。 -/
private theorem few_commutators {T D : Type} [Group T] [Group D] [Finite D]
    (f : T →* D) (hf : Function.Surjective f) (hc : f.ker ≤ Subgroup.center T) :
    Finite (commutatorSet T) := by
  choose s hs using hf
  have he (x y : T) : ⁅s (f x), y⁆ = ⁅x,y⁆ := by
    have hm : x⁻¹ * s (f x) ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
    have h := Subgroup.mem_center_iff.mp (hc hm) y
    calc
      ⁅s (f x), y⁆ = ⁅x * (x⁻¹ * s (f x)), y⁆ := by rw [mul_inv_cancel_left]
      _ = ⁅x, y⁆ := by
        rw [commutatorElement_mul_left_eq_conj_mul,
          commutatorElement_eq_one_iff_mul_comm.mpr h.symm]
        simp
  refine Finite.of_surjective (fun p : D × D =>
    (⟨⁅s p.1, s p.2⁆, s p.1, s p.2, rfl⟩ : commutatorSet T)) ?_
  rintro ⟨z, x, y, rfl⟩
  refine ⟨(f x, f y), Subtype.ext ?_⟩
  change ⁅s (f x), s (f y)⁆ = ⁅x,y⁆
  rw [he, ← commutatorElement_inv (s (f y)) x, he, commutatorElement_inv]

private def actPerm (M : Subgroup G) [M.Normal] (g : G) : Equiv.Perm M where
  toFun := act g
  invFun := act g⁻¹
  left_inv a := by rw [act_comp, inv_mul_cancel, act_one]
  right_inv a := by rw [act_comp, mul_inv_cancel, act_one]

/- 在任意阿贝尔像中，固定第二个变量，将所有第一个变量对应的张量像相乘。
第二个关系说明所得函数是同态。第一个关系进而给出每个生成元的阶整除两群阶之积。 -/
private theorem exponent [Fintype M] [Fintype N] {A : Type} [CommGroup A]
    (f : Tensor M N →* A) (x : M) (y : N) :
    f (tensor x y) ^ (Fintype.card M * Fintype.card N) = 1 := by
  let p (a : M) (b : N) := f (tensor a b)
  let s (b : N) := ∏ a : M, p a b
  have hr (b c : N) : s (b * c) = s b * s (act b.val c) := by
    have h (a : M) : p a (b * c) = p a b * p (act b.val a) (act b.val c) := by
      unfold p
      rw [right_rel, map_mul]
    unfold s
    simp only [h, Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (Equiv.prod_comp (actPerm M b.val) (fun a => p a (act b.val c)))
  have hm (b c : N) : s (b * c) = s b * s c := by
    have e : act c.val (c⁻¹ * b * c) = b := by
      apply Subtype.ext
      simp [act, mul_assoc]
    have h := hr c (c⁻¹ * b * c)
    rwa [e, ← mul_assoc, mul_inv_cancel_left, mul_comm (s c)] at h
  have hs (b : N) : s b ^ Fintype.card N = 1 := by
    let φ : N →* A := MonoidHom.mk' s hm
    change φ b ^ Fintype.card N = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  have hl (a : M) : p (x * a) y = p (act x.val a) (act x.val y) * p x y := by
    unfold p
    rw [left_rel, map_mul]
  have he : s y = s (act x.val y) * p x y ^ Fintype.card M := by
    calc
      s y = ∏ a : M, p (x * a) y :=
        (Equiv.prod_comp (Equiv.mulLeft x) (fun a => p a y)).symm
      _ = _ := by
        simp only [hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        exact congrArg (· * _) (Equiv.prod_comp (actPerm M x.val) (fun a => p a (act x.val y)))
  have h := congrArg (· ^ Fintype.card N) he
  rw [mul_pow, hs, hs, one_mul] at h
  rw [pow_mul]
  exact h.symm

private theorem finite_tensor [Finite M] [Finite N] : Finite (Tensor M N) := by
  let := Fintype.ofFinite M
  let := Fintype.ofFinite N
  let : Finite ↥⁅M,N⁆ := Finite.of_injective _ (Subgroup.inclusion_injective
    (Subgroup.commutator_le_left M N))
  let : Finite (commutatorSet (Tensor M N)) := few_commutators (κ M N) onto central
  let : Group.FG (Tensor M N) := Group.fg_iff.mpr
    ⟨_, PresentedGroup.closure_range_of (relations M N), Set.finite_range _⟩
  let f : Tensor M N →* Abelianization (Tensor M N) := Abelianization.of
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  let : Group.FG (Abelianization (Tensor M N)) := Group.fg_of_surjective hf
  apply (finite_iff_subgroup_quotient (commutator (Tensor M N))).mpr
  refine ⟨inferInstance, ?_⟩
  change Finite (Abelianization (Tensor M N))
  apply CommGroup.finite_of_fg_isMulTorsion
  intro u
  obtain ⟨t,rfl⟩ := hf u
  refine isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Fintype.card M * Fintype.card N, Nat.mul_pos Fintype.card_pos Fintype.card_pos, ?_⟩
  let ψ := (powMonoidHom (α := Abelianization (Tensor M N))
    (Fintype.card M * Fintype.card N)).comp f
  change t ∈ ψ.ker
  apply PresentedGroup.generated_by
  rintro ⟨x,y⟩
  exact exponent f x y

section Inflation

variable {T D : Type} [Group T] [Group D] (f : T →* D)

private def partitionClass (H : Subgroup D) (t : T) :
    {x : H.comap f // IsConj (x : T) t} ≃
      Σ v : {v : H // IsConj (v : D) (f t)}, {x : T // IsConj x t ∧ f x = v.val.val} where
  toFun x := ⟨⟨⟨f x.val.val, x.val.property⟩, f.map_isConj x.property⟩,
    ⟨x.val.val, x.property, rfl⟩⟩
  invFun p := ⟨⟨p.2.val, by
    change f p.2.val ∈ H
    rw [p.2.property.2]
    exact p.1.val.property⟩, p.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨v,hv⟩,hc⟩,⟨x,hx,hf⟩⟩
    change f x = v at hf
    subst v
    rfl

private theorem liftClass (hf : Function.Surjective f) (t : T) (v w : D)
    (h : IsConj v w) :
    Nonempty ({x : T // IsConj x t ∧ f x = v} ≃ {x : T // IsConj x t ∧ f x = w}) := by
  obtain ⟨d, rfl⟩ := isConj_iff.mp h
  obtain ⟨a, rfl⟩ := hf d
  refine ⟨(MulAut.conj a).toEquiv.subtypeEquiv ?_⟩
  intro x
  change (IsConj x t ∧ f x = v) ↔
    IsConj (a * x * a⁻¹) t ∧ f (a * x * a⁻¹) = f a * v * (f a)⁻¹
  have ha : IsConj x (a * x * a⁻¹) := isConj_iff.mpr ⟨a,rfl⟩
  simp only [map_mul, map_inv, mul_left_inj, mul_right_inj]
  exact and_congr ⟨ha.symm.trans, ha.trans⟩ Iff.rfl

private theorem inflate (hf : Function.Surjective f) (V W : Subgroup D) (h : Gassmann V W) :
    Gassmann (V.comap f) (W.comap f) := by
  intro t
  obtain ⟨e⟩ := h (f t)
  refine ⟨(partitionClass f V t).trans
    ((Equiv.sigmaCongr e ?_).trans (partitionClass f W t).symm)⟩
  intro v
  exact (liftClass f hf t _ _ (v.property.trans (e v).property.symm)).some

private theorem conjugacy (hf : Function.Surjective f) (V W : Subgroup D) :
    Conjugate (V.comap f) (W.comap f) ↔ Conjugate V W := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨f t, fun d => ?_⟩
    obtain ⟨x,rfl⟩ := hf d
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using ht x
  · rintro ⟨d, hd⟩
    obtain ⟨t,rfl⟩ := hf d
    refine ⟨t, fun x => ?_⟩
    simpa only [Subgroup.mem_comap, map_mul, map_inv] using hd (f x)

private theorem cosets (hf : Function.Surjective f) (H : Subgroup D) :
    f.ker ≤ H.comap f ∧ ∃ e : (T ⧸ H.comap f) ≃ (D ⧸ H),
      ∀ (t : T) q, e (t • q) = f t • e q := by
  refine ⟨fun x hx => show f x ∈ H by rw [MonoidHom.mem_ker.mp hx]; exact H.one_mem, ?_⟩
  let p : (T ⧸ H.comap f) → (D ⧸ H) := Quotient.map' f (by
    intro a b h
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_comap, map_mul, map_inv] at h
    exact QuotientGroup.leftRel_apply.mpr h)
  have hp : Function.Bijective p := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
      change (f x : D ⧸ H) = ↑(f y) → (x : T ⧸ H.comap f) = ↑y
      simp only [QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv, imp_self]
    · intro q
      obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨t,rfl⟩ := hf d
      exact ⟨↑t,rfl⟩
  refine ⟨Equiv.ofBijective p hp, fun t q => ?_⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  change (f (t * x) : D ⧸ H) = ↑(f t * f x)
  rw [map_mul]

private theorem lifts (hf : Function.Surjective f) : LiftsTriples f :=
  ⟨hf, cosets f hf, fun V W h => ⟨inflate f hf V W h, conjugacy f hf V W⟩⟩

end Inflation

section WreathSquare

variable {U : Type} [Group U]

private theorem trivial_right (d : ↥⁅(⊤ : Subgroup (Wreath U)), (⊤ : Subgroup (Wreath U))⁆) : d.val.right = 1 := by
  let r : Wreath U →* (Multiplicative (ZMod 2)) := RegularWreathProduct.rightHom
  have h : ⁅(⊤ : Subgroup (Wreath U)), (⊤ : Subgroup (Wreath U))⁆ ≤ r.ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  exact h d.property

private def coord (U : Type) [Group U] :
    ↥⁅(⊤ : Subgroup (Wreath U)), (⊤ : Subgroup (Wreath U))⁆ →* U :=
  MonoidHom.mk' (fun d => d.val.left 1) (by
    intro a b
    simp [trivial_right a])

private def flip (U : Type) [Group U] : (⊤ : Subgroup (Wreath U)) :=
  ⟨⟨1, Multiplicative.ofAdd 1⟩, Subgroup.mem_top _⟩

private theorem square_onto : Function.Surjective ((coord U).comp (κ (⊤ : Subgroup (Wreath U)) (⊤ : Subgroup (Wreath U)))) := by
  intro u
  let a : (⊤ : Subgroup (Wreath U)) := ⟨⟨fun i => if i = 1 then u else 1, 1⟩, Subgroup.mem_top _⟩
  refine ⟨tensor a (flip U), ?_⟩
  change (κ (⊤ : Subgroup (Wreath U)) (⊤ : Subgroup (Wreath U)) (tensor a (flip U))).val.left 1 = u
  rw [eval_tensor]
  have h : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ ≠ 1 := by decide
  simp [commutatorElement_def, a, flip, h]

/- 用两个 C₂ 坐标的模二乘积检测翻转元的自张量。 -/
private def parityPair (p : (⊤ : Subgroup (Wreath U)) × (⊤ : Subgroup (Wreath U))) : (Multiplicative (ZMod 2)) :=
  Multiplicative.ofAdd (p.1.val.right.toAdd * p.2.val.right.toAdd)

private theorem parity_rel (r : FreeGroup ((⊤ : Subgroup (Wreath U)) × (⊤ : Subgroup (Wreath U)))) (hr : r ∈ relations (⊤ : Subgroup (Wreath U)) (⊤ : Subgroup (Wreath U))) :
    FreeGroup.lift parityPair r = 1 := by
  rcases hr with ⟨x, a, y, rfl⟩ | ⟨x, y, b, rfl⟩ <;>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] <;>
    apply Multiplicative.ext <;>
    simp only [parityPair, act, Subgroup.coe_mul, RegularWreathProduct.mul_right,
      RegularWreathProduct.inv_right, toAdd_mul, toAdd_inv,
      toAdd_ofAdd] <;> ring

private theorem flip_ne : tensor (flip U) (flip U) ≠ 1 := by
  let χ : Square U →* (Multiplicative (ZMod 2)) := PresentedGroup.toGroup parity_rel
  have e : χ (tensor (flip U) (flip U)) = Multiplicative.ofAdd 1 := by
    unfold χ tensor
    rw [PresentedGroup.toGroup.of]
    change Multiplicative.ofAdd ((1 : ZMod 2) * 1) = _
    rw [mul_one]
  intro h
  rw [h, map_one] at e
  exact (by decide : (1 : (Multiplicative (ZMod 2))) ≠ Multiplicative.ofAdd 1) e

private theorem flip_ker : tensor (flip U) (flip U) ∈ (κ (⊤ : Subgroup (Wreath U)) (⊤ : Subgroup (Wreath U))).ker := by
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  rw [eval_tensor, commutatorElement_self, Subgroup.coe_one]

end WreathSquare

end TensorConstruction

open TensorConstruction

theorem OMA.solution : type_of% @OMA.S_mo_275369_c2.main := by
  constructor
  · intro G _ M N _ _
    refine ⟨κ M N, eval_tensor, central, ?_, lifts _ onto⟩
    intro hM hN
    exact finite_tensor
  · intro U _
    let B := (⊤ : Subgroup (Wreath U))
    refine ⟨(coord U).comp (κ B B), ?_, ?_, ?_, lifts _ square_onto⟩
    · intro x y
      change (κ B B (tensor x y)).val.left 1 = _
      rw [eval_tensor]
    · refine ⟨tensor (flip U) (flip U), flip_ne, ?_, central flip_ker⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp flip_ker, map_one]
    · intro hU
      exact finite_tensor

