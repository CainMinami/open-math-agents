import OMAStatements.S_mo_471339_c2

/-!
# Drinfeld 元素在扭曲下的不变性

记 W(X) = m(S ⊗ id) X，U(X) = W(X₂₁)。从交织等式和原题给出的
U(R) 的中心性推出 S² = id。将扭曲方程分别按 contract 和 E 收缩，得到
W(J) 的逆元以及 K(J) Δ(W(J)) J = W(J) ⊗ W(J)，其中 K = (S ⊗ S) ∘ flip。
这说明 g = W(J)⁻¹ S(W(J)) 对 Δʲ 是群状元。其左乘算子有有限阶，
而迹的循环性给出 tr(L_g) = dim A，故 g = 1。最后直接计算 uʲ = g u。

关于 S(W(J)) = W(J) 以及群状关系，参见 Negron 与 Ng 的
Gauge invariants from the powers of antipodes，定理 3.3 和引理 7.1
（https://arxiv.org/abs/1609.00994 ，文中 F = J⁻¹）。这里直接用张量恒等式
和线性代数证明，未假设扭曲后的 Drinfeld 元素具有中心性。
-/

open HopfAlgebra Bialgebra TensorProduct Coalgebra
open OMA.S_mo_471339_c2

namespace M471339
noncomputable section
variable {A : Type} [Ring A] [HopfAlgebra ℂ A]

def K : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
  TensorProduct.map (antipode ℂ) (antipode ℂ) ∘ₗ OMA.S_mo_471339_c2.flip

@[simp] lemma ft (a b : A) : OMA.S_mo_471339_c2.flip (a ⊗ₜ[ℂ] b) = b ⊗ₜ a := rfl
@[simp] lemma wt (a b : A) : twistElement (a ⊗ₜ[ℂ] b) = antipode ℂ a * b := rfl
@[simp] lemma ut (a b : A) : drinfeldElement (a ⊗ₜ[ℂ] b) = antipode ℂ b * a := rfl
@[simp] lemma kt (a b : A) : K (a ⊗ₜ[ℂ] b) = antipode ℂ b ⊗ₜ antipode ℂ a := rfl

def wrap (z : A) : (A ⊗[ℂ] A) →ₗ[ℂ] A :=
  LinearMap.mul' ℂ A ∘ₗ ((LinearMap.mulRight ℂ z ∘ₗ antipode ℂ).rTensor A) ∘ₗ
    OMA.S_mo_471339_c2.flip

@[simp] lemma wrap_t (z a b : A) : wrap z (a ⊗ₜ[ℂ] b) = antipode ℂ b * z * a := rfl

lemma wrap_mul (z : A) (x y : A ⊗[ℂ] A) :
    wrap z (x * y) = wrap (wrap z x) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [mul_add, map_add, ha, hb]
  | tmul a b =>
    rw [wrap_t]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [add_mul, map_add, hc, hd, mul_add]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

lemma wrap_one (x : A ⊗[ℂ] A) : wrap 1 x = drinfeldElement x := by
  induction x using TensorProduct.induction_on <;> simp_all

lemma u_mul (x y : A ⊗[ℂ] A) : drinfeldElement (x * y) = wrap (drinfeldElement x) y := by
  rw [← wrap_one, wrap_mul, wrap_one]

lemma wrap_central (z : A) (h : ∀ a, z * a = a * z) (x : A ⊗[ℂ] A) : wrap z x = z * drinfeldElement x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | tmul a b => rw [wrap_t, ut, ← h, mul_assoc]

lemma w_comul (a : A) : twistElement (comul (R := ℂ) a) = algebraMap ℂ A (counit a) :=
  mul_antipode_rTensor_comul_apply a

open WithConv in
lemma involutive (R : (A ⊗[ℂ] A)ˣ) (hr : IsQuasitriangular R.val)
    (hc : ∀ a, drinfeldElement R.val * a = a * drinfeldElement R.val) (a : A) :
    antipode ℂ (antipode ℂ a) = a := by
  have h1 : drinfeldElement R.val * drinfeldElement (↑R⁻¹) = 1 := by
    rw [← wrap_central _ hc, ← u_mul, Units.mul_inv, Algebra.TensorProduct.one_def, ut,
      antipode_one, mul_one]
  have ho (x : A) : drinfeldElement (comul (R := ℂ) x) = algebraMap ℂ A (counit x) := by
    have ht := congrArg drinfeldElement (hr.1 x)
    rw [u_mul, wrap_central _ hc, u_mul, show drinfeldElement (OMA.S_mo_471339_c2.flip (comul (R := ℂ) x)) =
        algebraMap ℂ A (counit x) by
          rw [← w_comul]; generalize comul (R := ℂ) x = t
          induction t using TensorProduct.induction_on <;> simp_all] at ht
    rw [wrap_central _ (fun y => Algebra.commutes _ y), hc] at ht
    calc
      _ = drinfeldElement (comul (R := ℂ) x) * (drinfeldElement R.val * drinfeldElement (↑R⁻¹)) := by rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, ht, mul_assoc, h1, mul_one]
  have hi : toConv (antipode ℂ (A := A)) * toConv (antipode ℂ (A := A) ∘ₗ antipode ℂ) = 1 := by
    ext x
    rw [(ℛ ℂ x).convMul_apply, LinearMap.convOne_apply]
    have hh := congrArg (antipode ℂ) (ho x)
    rw [← (ℛ ℂ x).eq, map_sum, map_sum, Algebra.algebraMap_eq_smul_one, map_smul,
      antipode_one] at hh
    simpa [antipode_mul_antidistrib, Algebra.algebraMap_eq_smul_one] using hh
  have he := left_inv_eq_right_inv (LinearMap.id_mul_antipode (R := ℂ) (C := A)) hi
  exact LinearMap.congr_fun (congrArg ofConv he.symm) a

lemma kmul (x y : A ⊗[ℂ] A) : K (x * y) = K y * K x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [mul_add, map_add, hc, hd, add_mul]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]

open WithConv in
lemma k_comul (x : A) : K (comul (R := ℂ) x) = comul (R := ℂ) (antipode ℂ x) := by
  have hi (i : A →ₐ[ℂ] A ⊗[ℂ] A) :
      toConv (i.toLinearMap ∘ₗ antipode ℂ) * toConv i.toLinearMap = 1 := by
    apply WithConv.ext
    have he := LinearMap.algHom_comp_convMul_distrib i (toConv (antipode ℂ (A := A))) (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id] at he
    refine he.symm.trans ?_
    ext a
    simp
  have hl : toConv (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A).toLinearMap *
      toConv (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A).toLinearMap =
      toConv (comul (R := ℂ) (A := A)) := by
    ext a
    rw [(ℛ ℂ a).convMul_apply]
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using (ℛ ℂ a).eq
  have hr : toConv ((Algebra.TensorProduct.includeRight : A →ₐ[ℂ] A ⊗[ℂ] A).toLinearMap ∘ₗ antipode ℂ) *
      toConv ((Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A).toLinearMap ∘ₗ antipode ℂ) =
      toConv (K ∘ₗ comul (R := ℂ) (A := A)) := by
    ext a
    rw [(ℛ ℂ a).convMul_apply]
    simpa [map_sum, Algebra.TensorProduct.tmul_mul_tmul] using congrArg K (ℛ ℂ a).eq
  have hinv : toConv (K ∘ₗ comul (R := ℂ) (A := A)) * toConv (comul (R := ℂ) (A := A)) = 1 := by
    rw [← hr, ← hl, mul_assoc,
      ← mul_assoc (toConv ((Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A).toLinearMap ∘ₗ antipode ℂ)),
      hi, one_mul, hi]
  exact LinearMap.congr_fun (congrArg ofConv
    (left_inv_eq_right_inv hinv LinearMap.comul_right_inv)) x

/- 将扭曲等式中的前两项收缩。P(a ⊗ b) = (S(a) ⊗ 1) Δ(b)。 -/
def P : (A ⊗[ℂ] A) →ₗ[ℂ] (A ⊗[ℂ] A) :=
  LinearMap.mul' ℂ (A ⊗[ℂ] A) ∘ₗ
    TensorProduct.map ((Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A).toLinearMap ∘ₗ antipode ℂ)
      (comul (R := ℂ))

@[simp] lemma pt (a b : A) : P (a ⊗ₜ[ℂ] b) = (antipode ℂ a ⊗ₜ 1) * comul (R := ℂ) b := rfl

def contract : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] A) := (twistElement).rTensor A

def N₁ : (A ⊗[ℂ] A) →ₗ[ℂ] A := ((TensorProduct.lid ℂ A).toLinearMap ∘ₗ
  (Coalgebra.counit (R := ℂ) (A := A)).rTensor A)
def N₂ : (A ⊗[ℂ] A) →ₗ[ℂ] A := ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ
  (Coalgebra.counit (R := ℂ) (A := A)).lTensor A)

@[simp] lemma ct (x : A ⊗[ℂ] A) (b : A) : contract (x ⊗ₜ[ℂ] b) = twistElement x ⊗ₜ b := rfl
@[simp] lemma lt (a b : A) : comulLeft (a ⊗ₜ[ℂ] b) = comul (R := ℂ) a ⊗ₜ b := rfl
@[simp] lemma rt (a b : A) : comulRight (a ⊗ₜ[ℂ] b) =
    (TensorProduct.assoc ℂ A A A).symm (a ⊗ₜ comul (R := ℂ) b) := rfl
@[simp] lemma t12 (x : A ⊗[ℂ] A) : r12 x = x ⊗ₜ[ℂ] (1 : A) := rfl
@[simp] lemma t23 (a b : A) : r23 (a ⊗ₜ[ℂ] b) = ((1 : A) ⊗ₜ a) ⊗ₜ[ℂ] b := rfl

lemma w_mul (x : A ⊗[ℂ] A) (a b : A) : twistElement (x * (a ⊗ₜ[ℂ] b)) = antipode ℂ a * twistElement x * b := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => simp [hc, hd, add_mul, mul_add]
  | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

lemma contract_left (x y : A ⊗[ℂ] A) :
    contract (comulLeft x * r12 y) = twistElement y ⊗ₜ[ℂ] N₁ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb, tmul_add]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, mul_add, hc, hd, add_tmul]
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, w_mul, w_comul,
        Algebra.algebraMap_eq_smul_one, N₁, tmul_smul, smul_tmul']

lemma contract_right (x y : A ⊗[ℂ] A) :
    contract (comulRight x * r23 y) = P x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | tmul a b =>
    rw [rt, pt]
    generalize comul (R := ℂ) b = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [tmul_add, map_add, mul_add, add_mul, hu, hv]
    | tmul u v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [map_add, mul_add, hc, hd]
      | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

lemma p_comul (x : A) : P (comul (R := ℂ) x) = (1 : A) ⊗ₜ[ℂ] x := by
  have h (y : A ⊗[ℂ] A) : contract (comulRight y) = P y := by
    simpa [show r23 (1 : A ⊗[ℂ] A) = 1 by
      rw [Algebra.TensorProduct.one_def, t23]
      rfl] using contract_right y 1
  rw [← h, show comulRight (comul (R := ℂ) x) = comulLeft (comul (R := ℂ) x) from coassoc_symm_apply x]
  have h' (y : A ⊗[ℂ] A) : contract (comulLeft y) = (1 : A) ⊗ₜ[ℂ] N₁ y := by
    simpa only [show r12 (1 : A ⊗[ℂ] A) = 1 by rfl, mul_one,
      show twistElement (A := A) 1 = 1 by rw [Algebra.TensorProduct.one_def, wt, antipode_one, mul_one]]
      using contract_left y 1
  rw [h']
  simp [N₁]

def E : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] A) :=
  LinearMap.mul' ℂ (A ⊗[ℂ] A) ∘ₗ TensorProduct.map K (comul (R := ℂ))

@[simp] lemma et (x : A ⊗[ℂ] A) (b : A) : E (x ⊗ₜ[ℂ] b) = K x * comul (R := ℂ) b := rfl

lemma e_left (x y : A ⊗[ℂ] A) : E (comulLeft x * r12 y) = K y * comul (R := ℂ) (twistElement x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | tmul a b =>
    rw [lt, t12, Algebra.TensorProduct.tmul_mul_tmul, mul_one, et, kmul, k_comul, wt,
      Bialgebra.comul_mul, mul_assoc]

lemma e_right (x y : A ⊗[ℂ] A) : E (comulRight x * r23 y) = ((1 : A) ⊗ₜ twistElement x) * P y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, tmul_add, ha, hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, mul_add, hc, hd]
    | tmul c d =>
      rw [rt, wt, t23, pt]
      have he (t : A ⊗[ℂ] A) :
          E ((TensorProduct.assoc ℂ A A A).symm (a ⊗ₜ t) * (((1 : A) ⊗ₜ c) ⊗ₜ d)) =
            (antipode ℂ c ⊗ₜ antipode ℂ a) * P t * comul (R := ℂ) d := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [tmul_add, map_add, mul_add, add_mul, hu, hv]
        | tmul u v =>
          simp only [TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, et, kt, antipode_mul_antidistrib, Bialgebra.comul_mul, pt]
          rw [← mul_assoc (antipode ℂ c ⊗ₜ[ℂ] antipode ℂ a), Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc]
      rw [he, p_comul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul]

lemma p_twist (J : (A ⊗[ℂ] A)ˣ) (hj : IsDrinfeldTwist J.val) :
    P J.val = (twistElement J.val ⊗ₜ (1 : A)) * (↑J⁻¹ : A ⊗[ℂ] A) := by
  have h := congrArg contract hj.1
  rw [contract_left, contract_right, show N₁ J.val = 1 from hj.2.1] at h
  rw [h, mul_assoc, Units.mul_inv, mul_one]

def V : (A ⊗[ℂ] A) →ₗ[ℂ] A := LinearMap.mul' ℂ A ∘ₗ (antipode ℂ).lTensor A
@[simp] lemma vt (a b : A) : V (a ⊗ₜ[ℂ] b) = a * antipode ℂ b := rfl

lemma v_left (a : A) (x : A ⊗[ℂ] A) : V ((a ⊗ₜ (1 : A)) * x) = a * V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => simp [hc, hd, mul_add]
  | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

lemma w_inv (J : (A ⊗[ℂ] A)ˣ) (hj : IsDrinfeldTwist J.val) : twistElement J.val * twistInverse J = 1 := by
  have hp (x : A ⊗[ℂ] A) : V (P x) = antipode ℂ (N₂ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [pt, v_left, show V (comul (R := ℂ) b) = algebraMap ℂ A (counit b)
        from mul_antipode_lTensor_comul_apply b]
      simp [N₂, Algebra.algebraMap_eq_smul_one]
  have h := hp J.val
  rw [p_twist J hj, v_left, show N₂ J.val = 1 from hj.2.2, antipode_one] at h
  exact h

lemma delta_w (J : (A ⊗[ℂ] A)ˣ) (hj : IsDrinfeldTwist J.val) :
    K J.val * comul (R := ℂ) (twistElement J.val) * J.val =
      twistElement J.val ⊗ₜ[ℂ] twistElement J.val := by
  have h := congrArg E hj.1
  rw [e_left, e_right, p_twist J hj] at h
  rw [h, mul_assoc, mul_assoc, Units.inv_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

lemma sw (hs : ∀ a : A, antipode ℂ (antipode ℂ a) = a) (x : A ⊗[ℂ] A) :
    antipode ℂ (twistElement x) = drinfeldElement x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rw [wt, ut, antipode_mul_antidistrib, hs]

lemma delta_u (hs : ∀ a : A, antipode ℂ (antipode ℂ a) = a)
    (J : (A ⊗[ℂ] A)ˣ) (hj : IsDrinfeldTwist J.val) :
    K J.val * comul (R := ℂ) (drinfeldElement J.val) * J.val =
      drinfeldElement J.val ⊗ₜ[ℂ] drinfeldElement J.val := by
  have hkk (x : A ⊗[ℂ] A) : K (K x) = x := by
    induction x using TensorProduct.induction_on <;> simp_all
  have h := congrArg K (delta_w J hj)
  rw [kmul, kmul, hkk, k_comul, kt, sw hs, ← mul_assoc] at h
  exact h

def pivot (J : (A ⊗[ℂ] A)ˣ) : A := twistInverse J * drinfeldElement J.val

variable [IsSemisimpleRing A]

lemma pivot_unit (hs : ∀ a : A, antipode ℂ (antipode ℂ a) = a)
    (J : (A ⊗[ℂ] A)ˣ) (hj : IsDrinfeldTwist J.val) :
    IsUnit (pivot J) := by
  have h := (mul_eq_one_comm.mp (w_inv J hj))
  have h' := congrArg (antipode ℂ) h
  rw [antipode_mul_antidistrib, sw hs, antipode_one] at h'
  exact (IsUnit.of_mul_eq_one _ h).mul (IsUnit.of_mul_eq_one _ h')

lemma pivot_delta (hs : ∀ a : A, antipode ℂ (antipode ℂ a) = a)
    (J : (A ⊗[ℂ] A)ˣ) (hj : IsDrinfeldTwist J.val) :
    comul (R := ℂ) (pivot J) * J.val = J.val * (pivot J ⊗ₜ[ℂ] pivot J) := by
  have hu : IsUnit (K J.val * comul (R := ℂ) (twistElement J.val)) := by
    have hk : IsUnit (K J.val) := by
      refine ⟨⟨K J.val, K (↑J⁻¹), ?_, ?_⟩, rfl⟩
      · rw [← kmul, Units.inv_mul, Algebra.TensorProduct.one_def, kt, antipode_one]
      · rw [← kmul, Units.mul_inv, Algebra.TensorProduct.one_def, kt, antipode_one]
    exact hk.mul ((IsUnit.of_mul_eq_one _ (w_inv J hj)).map (comulAlgHom ℂ A))
  have h : twistElement J.val * pivot J = drinfeldElement J.val := by
    rw [pivot, ← mul_assoc, w_inv J hj, one_mul]
  apply hu.mul_right_inj.mp
  rw [← mul_assoc, ← mul_assoc (K J.val * comul (R := ℂ) (twistElement J.val)) J.val, delta_w J hj,
    Algebra.TensorProduct.tmul_mul_tmul, h, mul_assoc (K J.val),
    ← Bialgebra.comul_mul, h, delta_u hs J hj]

/- 群状元的幂只能取有限多个值。对每一个坐标函数 φ，
   群状元 x 的坐标 φ(x) 是 (φ ⊗ id) Δʲ 的特征值。 -/
variable [Module.Finite ℂ A]

omit [IsSemisimpleRing A] in
lemma finite_order (J : (A ⊗[ℂ] A)ˣ) (g : A) (hu : IsUnit g)
    (hg : comul (R := ℂ) g * J.val = J.val * (g ⊗ₜ[ℂ] g)) : IsOfFinOrder g := by
  let : Nontrivial A := Bialgebra.nontrivial ℂ
  let d := LinearMap.mulLeft ℂ (↑J⁻¹ : A ⊗[ℂ] A) ∘ₗ LinearMap.mulRight ℂ J.val ∘ₗ comul (R := ℂ)
  have hpow (n : ℕ) : comul (R := ℂ) (g ^ n) * J.val = J.val * ((g ^ n) ⊗ₜ[ℂ] (g ^ n)) := by
    induction n with
    | zero => simp [← Algebra.TensorProduct.one_def]
    | succ n ih =>
      rw [pow_succ, Bialgebra.comul_mul, mul_assoc, hg, ← mul_assoc, ih,
        mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
  have hd (n : ℕ) : d (g ^ n) = (g ^ n) ⊗ₜ[ℂ] (g ^ n) := by
    change (↑J⁻¹ : A ⊗[ℂ] A) * (comul (R := ℂ) (g ^ n) * J.val) = _
    rw [hpow, ← mul_assoc, Units.inv_mul, one_mul]
  let b := Module.finBasis ℂ A
  let f (i : Fin (Module.finrank ℂ A)) : Module.End ℂ A :=
    (TensorProduct.lid ℂ A).toLinearMap ∘ₗ (b.coord i).rTensor A ∘ₗ d
  have hf : (Set.range fun n : ℕ => g ^ n).Finite := by
    apply Set.Finite.of_injOn (f := fun a i => b.coord i a) _ _
      (Set.Finite.pi fun i => (f i).finite_hasEigenvalue)
    · rintro _ ⟨n, rfl⟩ i -
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := g ^ n)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, (hu.pow n).ne_zero⟩
      simp [f, hd]
    · intro x _ y _ he
      apply b.repr.injective
      ext i
      exact congrFun he i
  have hn : ¬ Function.Injective (fun n : ℕ => g ^ n) :=
    fun h => Set.infinite_range_of_injective h hf
  obtain ⟨m, n, he, hne⟩ := Function.not_injective_iff.mp hn
  have aux (r s : ℕ) (hrs : r < s) (h : g ^ r = g ^ s) : IsOfFinOrder g := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨s - r, by omega, (hu.pow r).mul_right_inj.mp ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hrs.le, mul_one, h]
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux m n h he
  · exact aux n m h he.symm

lemma sum_bound (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) :
    s.sum.re ≤ (s.card : ℝ) ∧ (s.sum.re = (s.card : ℝ) → ∀ z ∈ s, z = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hl := Complex.re_le_norm a
    obtain ⟨hs, he⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by linarith, ?_⟩
    intro ht z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · have hr : z.re = 1 := by linarith
      have hi : z.im = 0 := by
        have hn := Complex.sq_norm z
        rw [Complex.normSq_apply, hr, ha] at hn
        nlinarith
      exact Complex.ext (by simpa using hr) (by simpa using hi)
    · exact he (by linarith) z hz

open Module.End Polynomial in
lemma full_trace {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    (f : Module.End ℂ M) (h : IsOfFinOrder f)
    (ht : LinearMap.trace ℂ M f = (Module.finrank ℂ M : ℂ)) : f = 1 := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hs : f.IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero).squarefree
    simp [hp]
  have hsp := IsAlgClosed.splits f.charpoly
  have he (z : ℂ) : z ∈ f.charpoly.roots ↔ f.HasEigenvalue z := by
    rw [mem_roots (LinearMap.charpoly_monic f).ne_zero, hasEigenvalue_iff_isRoot_charpoly]
  have hnorm (z : ℂ) (hz : z ∈ f.charpoly.roots) : ‖z‖ = 1 := by
    obtain ⟨v, hv⟩ := ((he z).mp hz).exists_hasEigenvector
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ hn.ne'
    apply smul_left_injective ℂ hv.2
    change z ^ n • v = (1 : ℂ) • v
    rw [one_smul, ← hv.pow_apply, hp]
    rfl
  have hall : ∀ z ∈ f.charpoly.roots, z = 1 := by
    apply (sum_bound _ hnorm).2
    rw [← trace_eq_sum_roots_charpoly_of_splits hsp, ht, ← hsp.natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree, Complex.natCast_re]
  suffices htop : f.eigenspace 1 = ⊤ by
    ext v
    have hv := mem_eigenspace_iff.mp (show v ∈ f.eigenspace 1 by rw [htop]; trivial)
    simpa using hv
  apply top_unique
  rw [← hs.iSup_eigenspace_eq_top]
  refine iSup_le fun z => ?_
  by_cases hz : f.eigenspace z = ⊥
  · rw [hz]; exact bot_le
  · rw [hall z ((he z).mpr hz)]

def τ : A →ₗ[ℂ] ℂ := LinearMap.trace ℂ A ∘ₗ (Algebra.lmul ℂ A).toLinearMap

omit [IsSemisimpleRing A] [Module.Finite ℂ A] in
lemma trace_cycle (a b : A) : τ (a * b) = τ (b * a) := by
  simp only [τ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact LinearMap.trace_mul_comm ℂ _ _

omit [IsSemisimpleRing A] [Module.Finite ℂ A] in
lemma trace_twist (x y : A ⊗[ℂ] A) : τ (V y * drinfeldElement x) = τ (V (x * y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, add_mul, mul_add, hc, hd]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, vt, vt, ut, antipode_mul_antidistrib,
        ← mul_assoc, trace_cycle _ a]
      simp [mul_assoc]

lemma pivot_one (hs : ∀ a : A, antipode ℂ (antipode ℂ a) = a)
    (J : (A ⊗[ℂ] A)ˣ) (hj : IsDrinfeldTwist J.val) :
    pivot J = 1 := by
  have hp := finite_order J (pivot J) (pivot_unit hs J hj) (pivot_delta hs J hj)
  have ht : τ (pivot J) = τ (1 : A) := by
    change τ (V (↑J⁻¹) * drinfeldElement J.val) = _
    rw [trace_twist, Units.mul_inv, Algebra.TensorProduct.one_def, vt, antipode_one, mul_one]
  have he : Algebra.lmul ℂ A (pivot J) = 1 := by
    apply full_trace _ ((Algebra.lmul ℂ A).toMonoidHom.isOfFinOrder hp)
    change τ (pivot J) = _
    rw [ht]
    change LinearMap.trace ℂ A (Algebra.lmul ℂ A 1) = _
    rw [map_one, LinearMap.trace_one]
  simpa using LinearMap.congr_fun he 1

omit [IsSemisimpleRing A] [Module.Finite ℂ A] in
lemma wrap_flip (x y : A ⊗[ℂ] A) : wrap (twistElement x) (OMA.S_mo_471339_c2.flip y) = twistElement (x * y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => simp only [map_add, mul_add, hc, hd]
  | tmul c d => rw [ft, wrap_t, w_mul]

omit [IsSemisimpleRing A] [Module.Finite ℂ A] in
lemma twisted_eval (J : (A ⊗[ℂ] A)ˣ) (x : A ⊗[ℂ] A) :
    LinearMap.mul' ℂ A ((twistedAntipode J).rTensor A (OMA.S_mo_471339_c2.flip x)) =
      twistInverse J * wrap (twistElement J.val) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => simp only [map_add, mul_add, hc, hd]
  | tmul c d => simp [twistedAntipode, mul_assoc]

lemma invariant (R J : (A ⊗[ℂ] A)ˣ) (hr : IsQuasitriangular R.val)
    (hc : ∀ x, drinfeldElement R.val * x = x * drinfeldElement R.val) (hj : IsDrinfeldTwist J.val) :
    twistedDrinfeldElement R J = drinfeldElement R.val := by
  have hp := pivot_one (involutive R hr hc) J hj
  rw [twistedDrinfeldElement, twistedR, twisted_eval, wrap_mul, wrap_mul, wrap_flip,
    Units.mul_inv, show twistElement (A := A) 1 = 1 by rw [Algebra.TensorProduct.one_def, wt, antipode_one, mul_one],
    wrap_one, wrap_central _ hc, hc, ← mul_assoc, ← pivot, hp, one_mul]

end
end M471339

theorem OMA.solution : type_of% @OMA.S_mo_471339_c2.main := by
  intro A _ _ _ _ R hr hc J hj
  exact M471339.invariant R J hr hc hj

