import OMAStatements.S_mo_292132_c2

/-!
取左正则表示的迹 h，按内积 h(x* y) 选正交归一基。
乘法张量的循环对称性由迹的循环性直接得到。
对余乘法，先用两个 antipode 恒等式证明 h ⋆ h = h(1) h，
再由 C* 正性推出 Haar 不变性。将强不变性公式与第三个基向量配对，
即可逐项比较循环置换前后的余乘法系数。
-/

open OMA.S_mo_292132_c2 HopfAlgebra Coalgebra Bialgebra WithConv
open scoped TensorProduct RingTheory.LinearMap

noncomputable section
namespace CyclicBasis

open scoped ComplexOrder

def reg {A : Type} [Ring A] [Algebra ℂ A] : A →ₗ[ℂ] ℂ :=
  LinearMap.trace ℂ A ∘ₗ (Algebra.lmul ℂ A).toLinearMap

section Positivity
open scoped CStarAlgebra
variable {A : Type} [CStarAlgebra A] [Module.Finite ℂ A]

lemma roots (a : A) (z : ℂ) :
    z ∈ (Algebra.lmul ℂ A a).charpoly.roots ↔ z ∈ spectrum ℂ a := by
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Module.End.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, spectrum.mem_iff,
    ← (Algebra.lmul ℂ A).commutes, ← map_sub, Algebra.lmul_isUnit_iff]

variable [PartialOrder A] [StarOrderedRing A]

/-- 正元的左乘算子的特征值非负，且包含该正元的范数。 -/
lemma reg_pos (a : A) (ha : 0 ≤ a) : 0 ≤ reg a ∧ (reg a = 0 → a = 0) := by
  have hn : ∀ z ∈ (Algebra.lmul ℂ A a).charpoly.roots, 0 ≤ z :=
    fun z hz => spectrum_nonneg_of_nonneg ha ((roots a z).mp hz)
  have he : reg a = (Algebra.lmul ℂ A a).charpoly.roots.sum :=
    Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)
  rw [he]
  refine ⟨Multiset.sum_nonneg hn, fun hz => ?_⟩
  nontriviality A
  have hm := spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg ha)
  have h := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hn hz _ ((roots a _).mpr hm)
  simpa using h

lemma reg_star (a : A) : reg (star a) = star (reg a) := by
  obtain ⟨y, hy, -, he⟩ := CStarAlgebra.exists_sum_four_nonneg a
  rw [he, star_sum, map_sum, map_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, map_smul, map_smul, star_smul, (IsSelfAdjoint.of_nonneg (hy i)).star_eq,
    (IsSelfAdjoint.of_nonneg (reg_pos _ (hy i)).1).star_eq]

end Positivity

section Algebra
variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H]

omit [Module.Finite ℂ H] in
lemma reg_comm (a b : H) : reg (a * b) = reg (b * a) := by
  change LinearMap.trace ℂ H (Algebra.lmul ℂ H (a * b)) =
    LinearMap.trace ℂ H (Algebra.lmul ℂ H (b * a))
  rw [map_mul (Algebra.lmul ℂ H), map_mul (Algebra.lmul ℂ H), LinearMap.trace_mul_comm]

lemma reg_antipode [StarRing H] (hs : Function.Involutive (antipode ℂ (A := H)))
    (hd : ∀ x : H, reg (star x * x) = 0 → x = 0) (x : H) :
    reg (antipode ℂ x) = reg x := by
  let t : H →ₗ[ℂ] Module.Dual ℂ H :=
    (LinearMap.mul ℂ H).compr₂ reg ∘ₗ antipode ℂ
  have ht : Function.Injective t := by
    refine (injective_iff_map_eq_zero t).mpr fun z hz => hs.injective ?_
    rw [map_zero]
    apply hd
    rw [reg_comm]
    exact DFunLike.congr_fun hz (star (antipode ℂ z))
  let e := LinearEquiv.ofBijective t ⟨ht,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp ht⟩
  have he : Module.Dual.transpose (Algebra.lmul ℂ H (antipode ℂ x)) =
      e.conj (Algebra.lmul ℂ H x) := by
    ext v y
    obtain ⟨z, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply]
    change reg (antipode ℂ z * (antipode ℂ x * y)) = reg (antipode ℂ (x * z) * y)
    rw [antipode_mul_antidistrib, mul_assoc]
  change LinearMap.trace ℂ H (Algebra.lmul ℂ H (antipode ℂ x)) = _
  rw [← LinearMap.trace_transpose', he, LinearMap.trace_conj']
  rfl

end Algebra

section Hopf
variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

/-- 沿余乘法的第二个因子应用线性泛函。 -/
def slice (f : H →ₗ[ℂ] ℂ) : Module.End ℂ H :=
  TensorProduct.lift ((LinearMap.lsmul ℂ H ∘ₗ f).flip) ∘ₗ comul

lemma slice_sum {x : H} {ι : Type} (r : Coalgebra.Repr ℂ x ι) (f : H →ₗ[ℂ] ℂ) :
    slice f x = ∑ i ∈ r.index, f (r.right i) • r.left i := by
  simp [slice, ← r.eq]

/-- 若 m 在余乘法的像上等于余单位的常数倍，则可收缩三重余乘法的后两个因子。 -/
lemma contract {x : H} {ι : Type} (r : Coalgebra.Repr ℂ x ι)
    (m : H ⊗[ℂ] H →ₗ[ℂ] ℂ) (c : ℂ) (hm : ∀ y : H, m (comul y) = counit y * c) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ ℂ (r.left i)).index,
      m ((ℛ ℂ (r.left i)).right j ⊗ₜ[ℂ] r.right i) • (ℛ ℂ (r.left i)).left j =
      c • x := by
  let u := TensorProduct.lift ((LinearMap.lsmul ℂ H ∘ₗ m).flip)
  have h := congrArg u (sum_tmul_tmul_eq r (fun i => ℛ ℂ (r.left i)) (fun i => ℛ ℂ (r.right i)))
  simp only [u, map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearMap.lsmul_apply] at h
  rw [h]
  have hc : ∑ i ∈ r.index, counit (R := ℂ) (r.right i) • r.left i = x := by
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
      congrArg (TensorProduct.rid ℂ H) (sum_tmul_counit_eq r)
  simp_rw [← Finset.sum_smul, ← map_sum, Coalgebra.Repr.eq, hm, mul_comm _ c,
    ← smul_smul, ← Finset.smul_sum, hc]

/-- 把乘积上的线性泛函展开为两组坐标泛函的乘积之和。 -/
lemma separate [Module.Finite ℂ H] (f : H →ₗ[ℂ] ℂ) :
    ∃ (n : ℕ) (p q : Fin n → H →ₗ[ℂ] ℂ),
      ∀ a b : H, ∑ i, p i a * q i b = f (a * b) := by
  let b := Module.finBasis ℂ H
  refine ⟨_, b.coord, fun i => f ∘ₗ LinearMap.mulLeft ℂ (b i), fun x y => ?_⟩
  simpa only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.Basis.coord_apply] using
    congrArg (fun t => f (t * y)) (b.sum_repr x)

variable {n : ℕ} (p q : Fin n → H →ₗ[ℂ] ℂ) (f : H →ₗ[ℂ] ℂ)
    (hp : ∀ a b : H, ∑ i, p i a * q i b = f (a * b))

include hp in
lemma reverse_sum (ht : ∀ a b, f (a * b) = f (b * a)) :
    ∑ k, slice (q k ∘ₗ antipode ℂ) * slice (p k) = f 1 • (1 : Module.End ℂ H) := by
  ext x
  let r := ℛ ℂ x
  simp only [LinearMap.sum_apply, Module.End.mul_apply, slice_sum r, map_sum, map_smul,
    slice_sum (ℛ ℂ (r.left _)), LinearMap.comp_apply, Finset.smul_sum, smul_smul,
    LinearMap.smul_apply, Module.End.one_apply]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n)), ← Finset.sum_smul, hp]
  simp_rw [ht (r.right _) (antipode ℂ _)]
  exact contract r (f ∘ₗ LinearMap.mul' ℂ H ∘ₗ (antipode ℂ).rTensor H) (f 1)
    (fun z => by simp [Algebra.algebraMap_eq_smul_one])

include hp in
lemma forward_sum (a : H) :
    ∑ k, slice (p k) * Algebra.lmul ℂ H a * slice (q k ∘ₗ antipode ℂ) =
      Algebra.lmul ℂ H (slice f a) := by
  ext x
  let r := ℛ ℂ x
  let t := ℛ ℂ a
  have hl : ∀ x y : H, Algebra.lmul ℂ H x y = x * y := fun _ _ => rfl
  simp only [LinearMap.sum_apply, Module.End.mul_apply, slice_sum r, map_sum, map_smul,
    LinearMap.comp_apply, hl,
    slice_sum (t.mul (ℛ ℂ (r.left _))), Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left,
    Coalgebra.Repr.mul_right, Finset.sum_product, Finset.smul_sum, smul_smul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n)),
    mul_comm (q _ _), ← Finset.sum_smul, hp, mul_assoc]
  rw [Finset.sum_comm, slice_sum t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g := f ∘ₗ LinearMap.mulLeft ℂ (t.right i)
  have h := contract r (g ∘ₗ LinearMap.mul' ℂ H ∘ₗ (antipode ℂ).lTensor H) (g 1)
    (fun z => by simp [Algebra.algebraMap_eq_smul_one])
  simpa only [g, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    LinearMap.mulLeft_apply, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
    mul_one] using congrArg (fun y => t.left i * y) h

/-- 对左乘算子的分解取迹，循环移动最后一个因子，再用反向求和公式。 -/
lemma invariant [Module.Finite ℂ H] (ht : ∀ a b, f (a * b) = f (b * a)) (a : H) :
    reg (slice f a) = f 1 * reg a := by
  obtain ⟨n, p, q, hp⟩ := separate f
  change LinearMap.trace ℂ H (Algebra.lmul ℂ H (slice f a)) = _
  rw [← forward_sum p q f hp, map_sum]
  simp_rw [LinearMap.trace_mul_cycle ℂ (slice (p _)) (Algebra.lmul ℂ H a) (slice _)]
  rw [← map_sum, ← Finset.sum_mul, reverse_sum p q f hp ht, smul_mul_assoc, one_mul,
    map_smul]
  rfl

variable [Module.Finite ℂ H]

/-- 在张量积的第一个因子上取正则迹。 -/
def proj : H ⊗[ℂ] H →ₗ[ℂ] H :=
  TensorProduct.lift (LinearMap.lsmul ℂ H ∘ₗ reg)

omit [Module.Finite ℂ H] in
@[simp] lemma proj_tmul (a b : H) : proj (a ⊗ₜ[ℂ] b) = reg a • b := rfl

lemma square (a : H) : reg (proj (comul a)) = reg (1 : H) * reg a := by
  have h := invariant (reg (A := H)) reg_comm a
  rw [slice_sum (ℛ ℂ a)] at h
  rw [← (ℛ ℂ a).eq]
  simpa only [map_sum, map_smul, proj_tmul, smul_eq_mul, mul_comm] using h

lemma twice (a : H) :
    proj (comul (proj (comul a))) = reg (1 : H) • proj (comul a) := by
  let r := ℛ ℂ a
  let u : H ⊗[ℂ] (H ⊗[ℂ] H) →ₗ[ℂ] H := proj ∘ₗ (proj (H := H)).lTensor H
  have h := congrArg u (sum_tmul_tmul_eq r (fun i => ℛ ℂ (r.left i)) (fun i => ℛ ℂ (r.right i)))
  simp only [u, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, proj_tmul] at h
  have hl (x : H) : ∑ i ∈ (ℛ ℂ x).index,
      reg ((ℛ ℂ x).left i) * reg ((ℛ ℂ x).right i) = reg (1 : H) * reg x := by
    simpa only [← (ℛ ℂ x).eq, map_sum, proj_tmul, map_smul, smul_eq_mul] using square x
  have hr (x : H) : ∑ i ∈ (ℛ ℂ x).index, reg ((ℛ ℂ x).left i) • (ℛ ℂ x).right i =
      proj (comul x) := by rw [← (ℛ ℂ x).eq, map_sum]; simp only [proj_tmul]
  simp_rw [smul_smul, ← Finset.sum_smul, hl] at h
  simp_rw [← smul_smul, ← Finset.smul_sum, hr] at h
  rw [← r.eq]
  simpa only [map_sum, proj_tmul, map_smul] using h.symm

variable [StarRing H] [StarModule ℂ H]

omit [Module.Finite ℂ H] in
/-- 用张量积基把乘积迹作用于 T* T 的结果写为坐标模平方和。 -/
lemma product_faithful (b : Module.Basis (Fin n) ℂ H)
    (hb : ∀ x i, b.repr x i = reg (star (b i) * x))
    (T : H ⊗[ℂ] H) (hz : reg (proj (star T * T)) = 0) : T = 0 := by
  let B := b.tensorProduct b
  have coord (i : Fin n × Fin n) (U : H ⊗[ℂ] H) :
      reg (proj (star (B i) * U)) = B.repr U i := by
    obtain ⟨j, k⟩ := i
    induction U using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [mul_add, map_add, hu, hv, Finsupp.add_apply]
    | tmul u v =>
      simp [B, Module.Basis.tensorProduct_repr_tmul_apply, hb, mul_comm]
  have he : ∑ i, star (B.repr T i) * B.repr T i = 0 := by
    have h := congrArg (fun U => reg (proj (star U * T))) (B.sum_repr T)
    simpa only [star_sum, Finset.sum_mul, star_smul, smul_mul_assoc,
      map_sum, map_smul, smul_eq_mul, coord, hz] using h
  apply B.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => star_mul_self_nonneg (B.repr T j))).mp he i (Finset.mem_univ i)
  simpa using hi

/-- 由归一化正则迹的卷积幂等性和忠实性推导 Haar 不变性。
令 u = (reg ⊗ id) Δ(a)，先证 Δ(u) - 1 ⊗ u 的范数平方为零，再应用余单位。 -/
lemma haar (b : Module.Basis (Fin n) ℂ H)
    (hb : ∀ x i, b.repr x i = reg (star (b i) * x))
    (hstar : ∀ x : H, reg (star x) = star (reg x))
    (hc : ∀ x : H, comul (R := ℂ) (star x) = star (comul x))
    (a : H) : proj (comul a) = reg a • (1 : H) := by
  let u := proj (comul a)
  have hu : proj (comul u) = reg (1 : H) • u := twice a
  have h₁ (T : H ⊗[ℂ] H) :
      proj ((1 ⊗ₜ[ℂ] star u) * T) = star u * proj T := by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h k => simp only [mul_add, map_add, h, k]
    | tmul x y => simp
  have h₂ (T : H ⊗[ℂ] H) :
      proj (star T * (1 ⊗ₜ[ℂ] u)) = star (proj T) * u := by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h k => simp only [star_add, add_mul, map_add, h, k]
    | tmul x y => simp [star_smul, hstar]
  have he : comul u = 1 ⊗ₜ[ℂ] u := by
    apply sub_eq_zero.mp
    apply product_faithful b hb
    rw [star_sub, sub_mul, mul_sub, TensorProduct.star_tmul, star_one, map_sub proj,
      map_sub proj, h₁, map_sub proj, hu, proj_tmul, sub_self, mul_zero, sub_zero,
      h₂, hu, star_smul, ← hstar, star_one, smul_mul_assoc,
      ← hc, ← comul_mul, map_sub, square, map_smul, smul_eq_mul, sub_self]
  have h := lTensor_counit_comul (R := ℂ) u
  rw [he, LinearMap.lTensor_tmul] at h
  have he' : counit (R := ℂ) u = reg a := by
    have ht := congrArg (counit (R := ℂ)) (show u = proj (comul a) from rfl)
    rw [← (ℛ ℂ a).eq, map_sum, map_sum] at ht
    have ht' := congrArg (TensorProduct.rid ℂ H) (sum_tmul_counit_eq (ℛ ℂ a))
    rw [ht]
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul, map_smul, proj_tmul, smul_eq_mul,
      mul_comm] using congrArg reg ht'
  simpa only [TensorProduct.rid_tmul, one_smul, he'] using
    (congrArg (TensorProduct.rid ℂ H) h).symm

omit [Module.Finite ℂ H] [StarRing H] [StarModule ℂ H] in
/-- 利用恒等映射的卷积逆推导强不变性。 -/
lemma strong (hi : ∀ y : H, proj (comul y) = reg y • (1 : H)) {a x : H} {ι κ : Type}
    (r : Coalgebra.Repr ℂ a ι) (s : Coalgebra.Repr ℂ x κ) :
    ∑ i ∈ r.index, reg (r.left i * x) • r.right i =
      ∑ j ∈ s.index, reg (a * s.left j) • antipode ℂ (s.right j) := by
  let F : H →ₗ[ℂ] H := ∑ i ∈ r.index,
    (reg ∘ₗ LinearMap.mulLeft ℂ (r.left i)).smulRight (r.right i)
  let G : H →ₗ[ℂ] H := (reg ∘ₗ LinearMap.mulLeft ℂ a).smulRight (1 : H)
  have hF (y : H) : F y = ∑ i ∈ r.index, reg (r.left i * y) • r.right i := by
    simp [F]
  have hG (y : H) : G y = reg (a * y) • (1 : H) := rfl
  have hf : toConv F * toConv LinearMap.id = toConv G := by
    ext y
    rw [(ℛ ℂ y).convMul_apply]
    change ∑ i ∈ (ℛ ℂ y).index, F ((ℛ ℂ y).left i) * (ℛ ℂ y).right i = G y
    simp only [hF, hG, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    have hi' := hi (a * y)
    rw [← (r.mul (ℛ ℂ y)).eq, map_sum] at hi'
    simpa only [proj_tmul, Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left,
      Coalgebra.Repr.mul_right, Finset.sum_product] using hi'
  have hg : toConv F = toConv G * toConv (antipode ℂ (A := H)) := by
    rw [← hf, mul_assoc, LinearMap.id_mul_antipode, mul_one]
  have he := congrArg (fun z : WithConv (H →ₗ[ℂ] H) => z x) hg
  dsimp only at he
  rw [s.convMul_apply] at he
  change F x = ∑ i ∈ s.index, G (s.left i) * antipode ℂ (s.right i) at he
  simpa only [hF, hG, smul_mul_assoc, one_mul] using he

omit [StarModule ℂ H] in
/-- 取余单位在非退化迹配对下的代表元 t。
将 t 分别代入强不变性公式的两个位置，得到 S² = id。 -/
lemma involutive (hi : ∀ y : H, proj (comul y) = reg y • (1 : H))
    (hd : ∀ x : H, reg (star x * x) = 0 → x = 0) : Function.Involutive (antipode ℂ (A := H)) := by
  let m : H →ₗ[ℂ] Module.Dual ℂ H := (LinearMap.mul ℂ H).compr₂ reg
  have hm : Function.Injective m := by
    refine (injective_iff_map_eq_zero m).mpr fun z hz => hd z ?_
    rw [reg_comm]
    exact DFunLike.congr_fun hz (star z)
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hm counit
  have he (a : H) : reg (t * a) = counit a := DFunLike.congr_fun ht a
  intro x
  let r := ℛ ℂ x
  let s := ℛ ℂ t
  have h₁ := strong hi s r
  have h₂ := strong hi r s
  simp_rw [he, ← map_smul, ← map_sum, sum_counit_smul] at h₁
  simp_rw [reg_comm (r.left _) t, he, sum_counit_smul] at h₂
  rw [← h₁, map_sum]
  simp_rw [map_smul, reg_comm (s.left _) x]
  exact h₂.symm

end Hopf

section Flip
variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

lemma lift_inverse (j : H →ₐ[ℂ] H ⊗[ℂ] H) :
    toConv (j.toLinearMap ∘ₗ antipode ℂ) * toConv j.toLinearMap = 1 := by
  ext x
  rw [(ℛ ℂ x).convMul_apply, LinearMap.convOne_apply]
  change ∑ i ∈ (ℛ ℂ x).index, j (antipode ℂ ((ℛ ℂ x).left i)) * j ((ℛ ℂ x).right i) =
    algebraMap ℂ _ (counit x)
  simp_rw [← map_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes]

/-- 将余乘法写成两个嵌入的卷积，再按相反顺序取卷积逆。 -/
lemma flip_comul {x : H} {ι : Type} (r : Coalgebra.Repr ℂ x ι) :
    ∑ i ∈ r.index, antipode ℂ (r.right i) ⊗ₜ[ℂ] antipode ℂ (r.left i) = comul (antipode ℂ x) := by
  let j : H →ₐ[ℂ] H ⊗[ℂ] H := Algebra.TensorProduct.includeLeft
  let k : H →ₐ[ℂ] H ⊗[ℂ] H := Algebra.TensorProduct.includeRight
  have hk : toConv j.toLinearMap * toConv k.toLinearMap = toConv comul := by
    ext y
    rw [(ℛ ℂ y).convMul_apply]
    change ∑ i ∈ (ℛ ℂ y).index, j ((ℛ ℂ y).left i) * k ((ℛ ℂ y).right i) = comul y
    simpa [j, k, Algebra.TensorProduct.tmul_mul_tmul] using (ℛ ℂ y).eq
  have hi : (toConv (k.toLinearMap ∘ₗ antipode ℂ) * toConv (j.toLinearMap ∘ₗ antipode ℂ)) *
      toConv comul = 1 := by
    rw [← hk, ← mul_assoc, mul_assoc _ _ (toConv j.toLinearMap),
      lift_inverse, mul_one, lift_inverse]
  have h := left_inv_eq_right_inv hi LinearMap.comul_right_inv
  have he := congrArg (fun z : WithConv (H →ₗ[ℂ] H ⊗[ℂ] H) => z x) h
  dsimp only at he
  rw [r.convMul_apply] at he
  change ∑ i ∈ r.index, k (antipode ℂ (r.left i)) * j (antipode ℂ (r.right i)) =
    comul (antipode ℂ x) at he
  simpa [j, k, Algebra.TensorProduct.tmul_mul_tmul] using he

end Flip

section Basis
variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H]
    [Module.Finite ℂ H]

lemma basis_of_reg (hstar : ∀ a : H, reg (star a) = star (reg a))
    (hp : ∀ x : H, 0 ≤ reg (star x * x))
    (hd : ∀ x : H, reg (star x * x) = 0 → x = 0) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ H),
      ∀ x i, b.repr x i = reg (star (b i) * x) := by
  let c : InnerProductSpace.Core ℂ H :=
    { inner := fun x y => reg (star x * y)
      conj_inner_symm := fun x y => by
        change star (reg (star y * x)) = reg (star x * y)
        rw [← hstar, star_mul, star_star]
      re_inner_nonneg := fun x => (Complex.nonneg_iff.mp (hp x)).1
      add_left := fun x y z => by simp [add_mul]
      smul_left := fun x y z => by simp
      definite := hd }
  let : NormedAddCommGroup H := InnerProductSpace.Core.toNormedAddCommGroup (cd := c)
  let : InnerProductSpace ℂ H := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ H
  refine ⟨_, b.toBasis, fun x i => ?_⟩
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

variable {n : ℕ} (b : Module.Basis (Fin n) ℂ H)
    (hb : ∀ x i, b.repr x i = reg (star (b i) * x))

omit [Module.Finite ℂ H] [StarModule ℂ H] in
include hb in
lemma mul_cyclic : IsCyclic (mulStarConstants b) := by
  intro i j k
  simp only [mulStarConstants, hb, star_mul]
  rw [← mul_assoc, reg_comm]

omit [StarModule ℂ H] in
include hb in
lemma comul_cyclic (hi : ∀ a : H, proj (comul a) = reg a • (1 : H))
    (hd : ∀ x : H, reg (star x * x) = 0 → x = 0) :
    IsCyclic (comulAntipodeStarConstants b) := by
  intro i j k
  have hs := involutive hi hd
  let x := star (b i)
  let y := star (b j)
  let z := star (b k)
  let r := ℛ ℂ (antipode ℂ z)
  let s := ℛ ℂ x
  have ht (a : H) : reg (antipode ℂ z * a) = reg (z * antipode ℂ a) := by
    rw [← reg_antipode hs hd (antipode ℂ z * a), antipode_mul_antidistrib, hs z, reg_comm]
  have h := congrArg (reg ∘ₗ LinearMap.mulLeft ℂ y) (strong hi r s)
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ht] at h
  change (b.tensorProduct b).repr (comul (antipode ℂ z)) (i, j) =
    (b.tensorProduct b).repr (comul (antipode ℂ x)) (j, k)
  rw [← r.eq, ← flip_comul s]
  simp only [map_sum, Finsupp.finsetSum_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    hb, smul_eq_mul]
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [reg_comm (r.left u) x, mul_comm]

end Basis
end CyclicBasis

open CyclicBasis

theorem OMA.solution : type_of% @OMA.S_mo_292132_c2.main := by
  intro A _ _ _ _ _ _ _ hnorm hc
  let ca : CStarAlgebra A := { norm_smul_le := hnorm }
  let order := CStarAlgebra.spectralOrder A
  let so := CStarAlgebra.spectralOrderedRing A
  have hp (x : A) := reg_pos (star x * x) (star_mul_self_nonneg x)
  have hd (x : A) (h : reg (star x * x) = 0) : x = 0 :=
    (CStarRing.star_mul_self_eq_zero_iff x).mp ((hp x).2 h)
  obtain ⟨n, b, hb⟩ := basis_of_reg (reg_star (A := A)) (fun x => (hp x).1) hd
  have hi := haar b hb (reg_star (A := A)) hc
  exact ⟨n, b, mul_cyclic b hb, comul_cyclic b hb hi hd⟩
