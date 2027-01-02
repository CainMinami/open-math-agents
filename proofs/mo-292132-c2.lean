import OMAStatements.S_mo_292132_c2

/-!
取左正则表示的迹 h，按内积 h(x* y) 选正交归一基。
Galois 映射 x ⊗ y ↦ Δx (1 ⊗ y) 可逆，所以 Δa 与 a ⊗ 1 的左乘迹相同，即 h ⋆ h = h(1) h，
再由 C* 正性推出 Haar 不变性。将强不变性公式与第三个基向量配对，
即可逐项比较循环置换前后的余乘法系数。
-/

noncomputable section

open OMA.S_mo_292132_c2 HopfAlgebra Coalgebra Bialgebra WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct RingTheory.LinearMap

namespace CyclicBasis

open scoped ComplexOrder

def reg {A : Type} [Ring A] [Algebra ℂ A] : A →ₗ[ℂ] ℂ :=
  LinearMap.trace ℂ A ∘ₗ (Algebra.lmul ℂ A).toLinearMap

section Positivity
open scoped CStarAlgebra
variable {A : Type} [CStarAlgebra A] [Module.Finite ℂ A] [PartialOrder A] [StarOrderedRing A]

/-- 正元的左乘算子的特征值非负，且包含该正元的范数。 -/
lemma reg_pos (a : A) (ha : 0 ≤ a) : 0 ≤ reg a ∧ (reg a = 0 → a = 0) := by
  have roots (z : ℂ) : z ∈ (Algebra.lmul ℂ A a).charpoly.roots ↔ z ∈ spectrum ℂ a := by
    rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← Module.End.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, spectrum.mem_iff,
      ← (Algebra.lmul ℂ A).commutes, ← map_sub, Algebra.lmul_isUnit_iff]
  have hn : ∀ z ∈ (Algebra.lmul ℂ A a).charpoly.roots, 0 ≤ z :=
    fun z hz => spectrum_nonneg_of_nonneg ha ((roots z).mp hz)
  rw [show reg a = _ from Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine ⟨Multiset.sum_nonneg hn, fun hz => ?_⟩
  nontriviality A
  simpa using Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hn hz _ ((roots _).mpr
    (spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg ha)))

lemma reg_star (a : A) : reg (star a) = star (reg a) :=
  map_star (PositiveLinearMap.mk₀ (reg (A := A)) fun x hx => (reg_pos x hx).1) a

end Positivity

section Hopf
variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

lemma reg_comm (a b : H) : reg (a * b) = reg (b * a) := by
  simp only [reg, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact LinearMap.trace_mul_comm ..

/-- 代数同态与 `S` 的复合是它的卷积左逆。 -/
lemma inv_left {B : Type} [Ring B] [Algebra ℂ B] (j : H →ₐ[ℂ] B) :
    toConv (j.toLinearMap ∘ₗ antipode ℂ) * toConv j.toLinearMap = 1 := by
  ext x
  simp [(ℛ ℂ x).convMul_apply, ← map_mul, ← map_sum, sum_antipode_mul_eq_algebraMap_counit]

lemma split : toConv (comul (R := ℂ) (A := H)) =
    toConv (includeLeft : H →ₐ[ℂ] H ⊗[ℂ] H).toLinearMap *
      toConv (includeRight : H →ₐ[ℂ] H ⊗[ℂ] H).toLinearMap := by
  ext x
  simp [(ℛ ℂ x).convMul_apply, (ℛ ℂ x).eq]

/-- 将余乘法写成两个嵌入的卷积，再按相反顺序取卷积逆。 -/
lemma flip_comul {x : H} {ι : Type} (r : Coalgebra.Repr ℂ x ι) :
    ∑ i ∈ r.index, antipode ℂ (r.right i) ⊗ₜ[ℂ] antipode ℂ (r.left i) = comul (antipode ℂ x) := by
  let j : H →ₐ[ℂ] H ⊗[ℂ] H := includeLeft
  let k : H →ₐ[ℂ] H ⊗[ℂ] H := includeRight
  have hi : toConv (k.toLinearMap ∘ₗ antipode ℂ) * toConv (j.toLinearMap ∘ₗ antipode ℂ) *
      toConv comul = 1 := by
    rw [split, ← mul_assoc, mul_assoc _ _ (toConv j.toLinearMap), inv_left, mul_one, inv_left]
  have he := congr($(left_inv_eq_right_inv hi LinearMap.comul_right_inv) x)
  simpa [r.convMul_apply, j, k] using he

/-- 在张量积的第一个因子上取正则迹。 -/
def proj {B M : Type} [Ring B] [Algebra ℂ B] [AddCommGroup M] [Module ℂ M] :
    B ⊗[ℂ] M →ₗ[ℂ] M :=
  TensorProduct.lift (LinearMap.lsmul ℂ M ∘ₗ reg)

@[simp] lemma proj_tmul {B M : Type} [Ring B] [Algebra ℂ B] [AddCommGroup M] [Module ℂ M]
    (a : B) (b : M) : proj (a ⊗ₜ[ℂ] b) = reg a • b := rfl

/-- 利用恒等映射的卷积逆推导强不变性。 -/
lemma strong (hi : ∀ y : H, proj (comul y) = reg y • (1 : H)) {a x : H} {ι κ : Type}
    (r : Coalgebra.Repr ℂ a ι) (s : Coalgebra.Repr ℂ x κ) :
    ∑ i ∈ r.index, reg (r.left i * x) • r.right i =
      ∑ j ∈ s.index, reg (a * s.left j) • antipode ℂ (s.right j) := by
  let F : H →ₗ[ℂ] H := proj ∘ₗ LinearMap.mulLeft ℂ (comul a) ∘ₗ
    (includeLeft : H →ₐ[ℂ] H ⊗[ℂ] H).toLinearMap
  let G : H →ₗ[ℂ] H := Algebra.linearMap ℂ H ∘ₗ reg ∘ₗ LinearMap.mulLeft ℂ a
  have hf : toConv F * toConv LinearMap.id = toConv G := by
    ext y
    have h (z : H ⊗[ℂ] H) (w : H) : proj z * w = proj (z * (1 ⊗ₜ w)) := by
      induction z using TensorProduct.induction_on <;> simp_all [add_mul]
    simp [(ℛ ℂ y).convMul_apply, F, G, h, mul_assoc, ← map_sum, ← Finset.mul_sum, (ℛ ℂ y).eq,
      ← comul_mul, hi, Algebra.algebraMap_eq_smul_one]
  have hg : toConv F = toConv G * toConv (antipode ℂ (A := H)) := by
    rw [← hf, mul_assoc, LinearMap.id_mul_antipode, mul_one]
  have he := congr($hg x)
  simpa [F, G, s.convMul_apply, ← r.eq, Finset.sum_mul, Algebra.algebraMap_eq_smul_one,
    Algebra.smul_mul_assoc] using he

variable [Module.Finite ℂ H]

lemma reg_tmul (a b : H) : reg (a ⊗ₜ[ℂ] b) = reg a * reg b := by
  refine (congrArg (LinearMap.trace ℂ _) ?_).trans (LinearMap.trace_tensorProduct' _ _)
  ext; simp

lemma reg_proj (z : H ⊗[ℂ] H) : reg (proj z) = reg z := by
  induction z using TensorProduct.induction_on <;> simp_all [reg_tmul]

/-- Galois 映射可逆，故 `Δa` 与 `a ⊗ 1` 的左乘迹相同。 -/
lemma square (a : H) : reg (comul (R := ℂ) a) = reg a * reg (1 : H) := by
  let k : H →ₐ[ℂ] H ⊗[ℂ] H := includeRight
  let T := LinearMap.mul' ℂ (H ⊗[ℂ] H) ∘ₗ TensorProduct.map comul k.toLinearMap
  have h : toConv comul * toConv (k.toLinearMap ∘ₗ antipode ℂ) =
      toConv (includeLeft : H →ₐ[ℂ] H ⊗[ℂ] H).toLinearMap := by
    have hk : toConv k.toLinearMap * toConv (k.toLinearMap ∘ₗ antipode ℂ) = 1 := by
      ext x
      simp [(ℛ ℂ x).convMul_apply, ← map_mul, ← map_sum, sum_mul_antipode_eq_algebraMap_counit]
    rw [split, mul_assoc, hk, mul_one]
  have hT : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    refine ⟨∑ i ∈ (ℛ ℂ x).index, (ℛ ℂ x).left i ⊗ₜ (antipode ℂ ((ℛ ℂ x).right i) * y), ?_⟩
    have := congr($h x)
    rw [(ℛ ℂ x).convMul_apply] at this
    simp [T, ← mul_assoc, ← Finset.sum_mul]
    erw [this]
    simp [k]
  let e := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hT, hT⟩
  have he : e.conj (Algebra.lmul ℂ _ (a ⊗ₜ[ℂ] 1)) = Algebra.lmul ℂ _ (comul a) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.comp_toLinearMap_symm_eq]
    show T ∘ₗ _ = _ ∘ₗ T
    ext
    simp [T, mul_assoc]
  rw [← reg_tmul]
  exact (congrArg _ he).symm.trans (LinearMap.trace_conj' _ e)

lemma twice (a : H) : proj (comul (proj (comul a))) = reg (1 : H) • proj (comul (R := ℂ) a) := by
  have h₁ : comul ∘ₗ proj = proj ∘ₗ (comul (R := ℂ) (A := H)).lTensor H := by ext; simp
  have h₂ : proj ∘ₗ proj ∘ₗ (TensorProduct.assoc ℂ H H H).toLinearMap = proj := by
    ext; simp [reg_tmul, mul_smul]
  have h₃ : proj ∘ₗ (comul (R := ℂ) (A := H)).rTensor H = reg (1 : H) • proj := by
    ext; simp [square, ← mul_smul, mul_comm]
  have h := LinearMap.congr_fun h₁ (comul a)
  simp only [LinearMap.comp_apply] at h
  rw [h, ← coassoc_apply]
  exact (LinearMap.congr_fun h₂ _).trans (LinearMap.congr_fun h₃ _)

variable [StarRing H] [StarModule ℂ H] {n : ℕ} (b : Module.Basis (Fin n) ℂ H)
    (hb : ∀ x i, b.repr x i = reg (star (b i) * x))

include hb in
/-- 用张量积基把乘积迹作用于 T* T 的结果写为坐标模平方和。 -/
lemma faithful (T : H ⊗[ℂ] H) (hz : reg (star T * T) = 0) : T = 0 := by
  let B := b.tensorProduct b
  have coord (i) (U : H ⊗[ℂ] H) : reg (star (B i) * U) = B.repr U i := by
    have : reg ∘ₗ LinearMap.mulLeft ℂ (star (B i)) = B.coord i := by
      obtain ⟨j, k⟩ := i
      ext; simp [B, hb, reg_tmul, mul_comm]
    exact LinearMap.congr_fun this U
  have h := congrArg (fun U => reg (star U * T)) (B.sum_equivFun T)
  simp [Finset.sum_mul, coord, hz, -Module.Basis.equivFun_apply] at h
  exact B.equivFun.map_eq_zero_iff.mp (dotProduct_star_self_eq_zero.mp h)

include hb in
/-- 由归一化正则迹的卷积幂等性和忠实性推导 Haar 不变性。
令 u = (reg ⊗ id) Δ(a)，先证 Δ(u) - 1 ⊗ u 的范数平方为零，再应用余单位。 -/
lemma haar (hstar : ∀ x : H, reg (star x) = star (reg x))
    (hc : ∀ x : H, comul (R := ℂ) (star x) = star (comul x))
    (a : H) : proj (comul a) = reg a • (1 : H) := by
  let u := proj (comul (R := ℂ) a)
  have hu : proj (comul u) = reg (1 : H) • u := twice a
  have h₁ (T : H ⊗[ℂ] H) : proj ((1 ⊗ₜ[ℂ] star u) * T) = star u * proj T := by
    induction T using TensorProduct.induction_on <;> simp_all [mul_add]
  have h₂ (T : H ⊗[ℂ] H) : proj (star T * (1 ⊗ₜ[ℂ] u)) = star (proj T) * u := by
    induction T using TensorProduct.induction_on <;> simp_all [add_mul, star_smul]
  have he : comul u = 1 ⊗ₜ[ℂ] u := by
    apply sub_eq_zero.mp
    apply faithful b hb
    rw [← reg_proj, star_sub, sub_mul, mul_sub, TensorProduct.star_tmul, star_one, map_sub proj,
      map_sub proj, h₁, map_sub proj, hu, proj_tmul, sub_self, mul_zero, sub_zero,
      h₂, hu, star_smul, ← hstar, star_one, smul_mul_assoc,
      ← hc, ← comul_mul, map_sub, reg_proj, square, map_smul, smul_eq_mul, mul_comm, sub_self]
  have h := lTensor_counit_comul (R := ℂ) u
  rw [he, LinearMap.lTensor_tmul] at h
  have he' := LinearMap.congr_fun (show counit (R := ℂ) ∘ₗ proj =
    reg ∘ₗ (TensorProduct.rid ℂ H).toLinearMap ∘ₗ (counit (R := ℂ) (A := H)).lTensor H by
      ext; simp [mul_comm]) (comul a)
  simp at he'
  simpa [u, he'] using (congrArg (TensorProduct.rid ℂ H) h).symm

include hb in
/-- 取 `t = ∑ ε(bᵢ) bᵢ*`，则 `h(t a) = ε a`。
将 t 分别代入强不变性公式的两个位置，得到 S² = id。 -/
lemma involutive (hi : ∀ y : H, proj (comul y) = reg y • (1 : H)) :
    Function.Involutive (antipode ℂ (A := H)) := by
  let t := ∑ i, counit (R := ℂ) (b i) • star (b i)
  have he (a : H) : reg (t * a) = counit a := by
    conv_rhs => rw [← b.sum_repr a]
    simp [t, Finset.sum_mul, hb, mul_comm]
  intro x
  have h₁ := strong hi (ℛ ℂ t) (ℛ ℂ x)
  have h₂ := strong hi (ℛ ℂ x) (ℛ ℂ t)
  simp_rw [he, ← map_smul, ← map_sum, sum_counit_smul] at h₁
  simp_rw [reg_comm _ t, he, sum_counit_smul] at h₂
  rw [← h₁, map_sum]
  simp_rw [map_smul, reg_comm _ x]
  exact h₂.symm

end Hopf
end CyclicBasis

open CyclicBasis

lemma basis_of_reg {H : Type} [Ring H] [Algebra ℂ H] [StarRing H] [StarModule ℂ H]
    [Module.Finite ℂ H] (hstar : ∀ a : H, reg (star a) = star (reg a))
    (hp : ∀ x : H, 0 ≤ (reg (star x * x)).re)
    (hd : ∀ x : H, reg (star x * x) = 0 → x = 0) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ H), ∀ x i, b.repr x i = reg (star (b i) * x) := by
  let c : InnerProductSpace.Core ℂ H :=
    { inner := fun x y => reg (star x * y)
      conj_inner_symm := fun x y => (hstar _).symm.trans (by simp)
      re_inner_nonneg := hp
      add_left := fun x y z => by simp [add_mul]
      smul_left := fun x y z => by simp
      definite := hd }
  let : NormedAddCommGroup H := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ H := .ofCore c.toCore
  let b := stdOrthonormalBasis ℂ H
  exact ⟨_, b.toBasis, fun x i => by rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]; rfl⟩

open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_292132_c2.main := by
  intro A _ _ _ _ _ _ _ hnorm hc
  let ca : CStarAlgebra A := { norm_smul_le := hnorm }
  let order := CStarAlgebra.spectralOrder A
  let so := CStarAlgebra.spectralOrderedRing A
  have hp (x : A) := reg_pos (star x * x) (star_mul_self_nonneg x)
  have hd (x : A) (h : reg (star x * x) = 0) : x = 0 :=
    (CStarRing.star_mul_self_eq_zero_iff x).mp ((hp x).2 h)
  obtain ⟨n, b, hb⟩ := basis_of_reg (reg_star (A := A)) (fun x => (hp x).1.1) hd
  have hi := haar b hb (reg_star (A := A)) hc
  have hs := involutive b hb hi
  have hn : reg (1 : A) ≠ 0 := fun h => by
    simpa using congrArg (counit (R := ℂ)) (hd 1 (by simpa using h))
  have hS (x : A) : reg (antipode ℂ x) = reg x := by
    have h := congrArg (fun z => reg (antipode ℂ (proj z))) (flip_comul (ℛ ℂ x))
    have h' := congrArg (fun z => reg (antipode ℂ z)) (hi x)
    rw [← (ℛ ℂ x).eq] at h'
    simp [hi, hs _, mul_comm] at h h'
    exact mul_left_cancel₀ hn ((h.symm.trans h').trans (mul_comm ..))
  refine ⟨n, b, fun i j k => ?_, fun i j k => ?_⟩
  · simp only [mulStarConstants, hb, star_mul]
    rw [← mul_assoc, reg_comm]
  have h := congrArg (reg ∘ₗ LinearMap.mulLeft ℂ (star (b j)))
    (strong hi (ℛ ℂ (antipode ℂ (star (b k)))) (ℛ ℂ (star (b i))))
  have ht (a : A) : reg (antipode ℂ (star (b k)) * a) = reg (star (b k) * antipode ℂ a) := by
    rw [← hS, antipode_mul_antidistrib, hs, reg_comm]
  change (b.tensorProduct b).repr (comul (antipode ℂ (star (b k)))) (i, j) =
    (b.tensorProduct b).repr (comul (antipode ℂ (star (b i)))) (j, k)
  rw [← (ℛ ℂ (antipode ℂ (star (b k)))).eq, ← flip_comul (ℛ ℂ (star (b i)))]
  simp [Module.Basis.tensorProduct_repr_tmul_apply, hb, ht, reg_comm (star (b i)), mul_comm] at h ⊢
  exact h

end
