import OMAStatements.S_mo_317257_c2

noncomputable section
namespace OMA.S_mo_317257_c2

open ExteriorAlgebra
open CliffordAlgebra (contractLeft contractLeft_ι_mul left_induction)
variable {n : ℕ}

private theorem lower_mul (v : Model n) (a : Fiber n) :
    lower n (ι ℝ v * a) = contractLeft (poisson v) a + ι ℝ v * lower n a := by
  simp [lower, poisson, interior, contractLeft_ι_mul, Finset.mul_sum]
  abel

private theorem pair (v : Model n) (i : Fin n) :
    poisson v (unitVec (.inl i)) = v (.inr i) ∧ poisson v (unitVec (.inr i)) = -v (.inl i) := by
  simp [poisson, unitVec, Pi.single_apply]

private theorem expand (v : Model n) :
    ∑ i : Fin n, (v (.inr i) • unitVec (.inr i) + v (.inl i) • unitVec (.inl i)) = v := by
  funext j
  cases j <;> simp [Finset.sum_apply, unitVec, Pi.single_apply]

-- 辛张量与其逆互消，故 [ι_{π(v,-)}, L] 正是 v 的外乘。
private theorem sharp_omega (v : Model n) (a : Fiber n) :
    contractLeft (poisson v) (omega n * a) =
      ι ℝ v * a + omega n * contractLeft (poisson v) a := by
  nth_rw 2 [← expand v]
  simp [omega, Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, contractLeft_ι_mul,
    pair, mul_sub]
  abel

private theorem omega_mul (v : Model n) (a : Fiber n) :
    omega n * (ι ℝ v * a) = ι ℝ v * (omega n * a) := by
  have swap (w : Model n) (b : Fiber n) : ι ℝ w * (ι ℝ v * b) = -(ι ℝ v * (ι ℝ w * b)) :=
    CliffordAlgebra.ι_mul_ι_mul_of_isOrtho b (add_zero 0).symm
  simp [omega, Finset.sum_mul, Finset.mul_sum, mul_assoc, swap]

private def weight (n : ℕ) : Module.End ℝ (Fiber n) :=
  LinearMap.mulLeft ℝ (omega n) * lower n - lower n * LinearMap.mulLeft ℝ (omega n)

private theorem weight_one (n : ℕ) : weight n 1 = (n : ℝ) • (1 : Fiber n) := by
  simp [weight, lower, interior, omega, unitVec, contractLeft_ι_mul, Pi.single_apply,
    Algebra.smul_def, apply_ite]

-- 交换子对外乘生成元作用为负恒等，真空权重为 n，遂决定所有次数。
private theorem weight_mul (v : Model n) (a : Fiber n) :
    weight n (ι ℝ v * a) = ι ℝ v * weight n a - ι ℝ v * a := by
  simp [weight, lower_mul, omega_mul, sharp_omega, mul_add, mul_sub]
  abel

private theorem weight_degree (a : Fiber n) (k : ℕ) (ha : a ∈ ⋀[ℝ]^k (Model n)) :
    weight n a = ((n : ℝ) - k) • a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, weight_one, smul_comm c]
  | add x y i _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul m hm i x _ hx =>
    obtain ⟨v, rfl⟩ := hm
    rw [weight_mul, hx, mul_smul_comm, Nat.cast_succ]
    module

private theorem weight_ins (d : Module.Dual ℝ (Model n)) (a : Fiber n) :
    weight n (contractLeft d a) = contractLeft d (weight n a) + contractLeft d a := by
  induction a using left_induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, weight_one]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul a v ha =>
    simp only [contractLeft_ι_mul, map_sub, map_smul, weight_mul, ha, mul_add]
    abel

private theorem raise_weight (a : Fiber n) :
    omega n * weight n a - weight n (omega n * a) = (2 : ℝ) • (omega n * a) := by
  simp only [omega, Finset.sum_mul, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    mul_assoc, weight_mul, mul_sub, two_smul]
  congr; ext; abel

private theorem lower_weight (a : Fiber n) :
    lower n (weight n a) - weight n (lower n a) = (-2 : ℝ) • lower n a := by
  simp only [lower, interior, LinearMap.sum_apply, Module.End.mul_apply, map_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, weight_ins, map_add, neg_smul, two_smul]
  congr; ext; abel

-- 辛线性换图下的自然性。先处理一次收缩，再用它决定二次收缩。
private theorem ins_natural (g : Module.End ℝ (Model n))
    (hg : ∀ v w, poisson (g v) (g w) = poisson v w) (v : Model n) (a : Fiber n) :
    ExteriorAlgebra.map g (contractLeft (poisson v) a) =
      contractLeft (poisson (g v)) (ExteriorAlgebra.map g a) := by
  induction a using left_induction with
  | algebraMap c => simp
  | add x y hx hy => simp [hx, hy]
  | ι_mul a w ha => simp [contractLeft_ι_mul, ha, hg]

private theorem lower_natural (g : Module.End ℝ (Model n))
    (hg : ∀ v w, poisson (g v) (g w) = poisson v w) (a : Fiber n) :
    ExteriorAlgebra.map g (lower n a) = lower n (ExteriorAlgebra.map g a) := by
  induction a using left_induction with
  | algebraMap c => simp [lower, interior]
  | add x y hx hy => simp [hx, hy]
  | ι_mul a w ha => simp [lower_mul, ins_natural g hg, ha]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]

-- 局部常系数线性算子只要与过渡映射相容，就将光滑截面映为光滑截面。
private def onForms (h : Darboux n M) (T : Module.End ℝ (Fiber n))
    (hT : ∀ g : Module.End ℝ (Model n), ExteriorAlgebra.map g (omega n) = omega n →
      (∀ v w, poisson (g v) (g w) = poisson v w) →
      ∀ a, ExteriorAlgebra.map g (T a) = T (ExteriorAlgebra.map g a)) :
    Module.End ℝ (forms n M) :=
  (T.compLeft M).restrict fun a ha x f => (ha x (f.comp T)).congr fun u hu => by
    have hz := h x _ _ ((chartAt (Model n) x).map_target hu) (mem_chart_source (Model n) _)
    exact congrArg f (hT _ hz.1 hz.2 _)

end OMA.S_mo_317257_c2

open OMA.S_mo_317257_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_317257_c2.main := by
  intro n M _ _ _ h
  let L := onForms h (LinearMap.mulLeft ℝ (omega n)) fun g hg _ a => by simp [hg]
  let Λ := onForms h (lower n) fun g _ hg => lower_natural g hg
  refine ⟨L, Λ, L * Λ - Λ * L, fun _ _ => rfl, fun _ _ => rfl,
    fun a x => weight_degree (a.val x), rfl, ?_, ?_⟩ <;>
    refine LinearMap.ext fun a => Subtype.ext <| funext fun x => ?_
  exacts [raise_weight (a.val x), lower_weight (a.val x)]
