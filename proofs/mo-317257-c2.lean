import OMAStatements.S_mo_317257_c2

noncomputable section
namespace OMA.S_mo_317257_c2

open ExteriorAlgebra
variable {n : ℕ}

-- 使用外代数的生成元和 Clifford 反对易关系。
private abbrev ins (d : Module.Dual ℝ (Model n)) : Module.End ℝ (Fiber n) :=
  CliffordAlgebra.contractLeft d

private theorem ins_mul (d : Module.Dual ℝ (Model n)) (v : Model n) (a : Fiber n) :
    ins d (ι ℝ v * a) = d v • a - ι ℝ v * ins d a :=
  CliffordAlgebra.contractLeft_ι_mul d v a

private theorem ins_one (d : Module.Dual ℝ (Model n)) :
    ins d 1 = 0 := CliffordAlgebra.contractLeft_one _ d

private theorem lower_mul (v : Model n) (a : Fiber n) :
    lower n (ι ℝ v * a) = ins (poisson v) a + ι ℝ v * lower n a := by
  simp only [lower, poisson, ins, interior, LinearMap.sum_apply, Module.End.mul_apply,
    map_sum, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, LinearMap.proj_apply]
  abel

private theorem lower_one (n : ℕ) : lower n 1 = 0 := by
  simp [lower, interior, LinearMap.sum_apply, Module.End.mul_apply]

private theorem pair_p (v : Model n) (i : Fin n) :
    poisson v (unitVec (.inl i)) = v (.inr i) := by
  simp [poisson, LinearMap.sum_apply, unitVec, Pi.single_apply]

private theorem pair_q (v : Model n) (i : Fin n) :
    poisson v (unitVec (.inr i)) = -v (.inl i) := by
  simp [poisson, LinearMap.sum_apply, unitVec, Pi.single_apply]

private theorem expand (v : Model n) :
    ∑ i : Fin n, (v (.inr i) • unitVec (.inr i) + v (.inl i) • unitVec (.inl i)) = v := by
  funext j
  cases j <;> simp [Finset.sum_apply, unitVec, Pi.single_apply]

-- 辛张量与其逆互消，故 [ι_{π(v,-)}, L] 正是 v 的外乘。
private theorem sharp_omega (v : Model n) (a : Fiber n) :
    ins (poisson v) (omega n * a) = ι ℝ v * a + omega n * ins (poisson v) a := by
  have hv := congrArg (fun w : Model n => ι ℝ w * a) (expand v)
  rw [← hv]
  simp only [omega, map_sum, Finset.sum_mul, map_add, map_smul, add_mul, smul_mul_assoc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ins_mul, ins_mul, pair_p, pair_q, mul_sub, neg_smul, mul_neg,
    mul_smul_comm, mul_assoc]
  abel

private theorem omega_mul (v : Model n) (a : Fiber n) :
    omega n * (ι ℝ v * a) = ι ℝ v * (omega n * a) := by
  have swap (w : Model n) : ι ℝ w * ι ℝ v = -(ι ℝ v * ι ℝ w) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap w v)
  simp only [omega, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc]
  rw [mul_assoc _ _ (ι ℝ v), swap, mul_neg, ← mul_assoc, swap]
  simp only [neg_mul, neg_neg]

private def weight (n : ℕ) : Module.End ℝ (Fiber n) :=
  LinearMap.mulLeft ℝ (omega n) * lower n - lower n * LinearMap.mulLeft ℝ (omega n)

private theorem weight_apply (a : Fiber n) :
    weight n a = omega n * lower n a - lower n (omega n * a) := rfl

private theorem weight_one (n : ℕ) : weight n 1 = (n : ℝ) • (1 : Fiber n) := by
  have h (i : Fin n) :
      lower n (ι ℝ (unitVec (.inl i)) * ι ℝ (unitVec (.inr i))) = -1 := by
    rw [← mul_one (ι ℝ (unitVec (.inr i))), lower_mul, lower_mul, ins_mul,
      pair_q, ins_one, ins_one, lower_one]
    simp [unitVec]
  rw [weight_apply, lower_one, mul_zero, mul_one, omega, map_sum]
  simp [h, Algebra.smul_def]

-- 交换子对外乘生成元作用为负恒等，真空权重为 n，遂决定所有次数。
private theorem weight_mul (v : Model n) (a : Fiber n) :
    weight n (ι ℝ v * a) = ι ℝ v * weight n a - ι ℝ v * a := by
  rw [weight_apply, weight_apply, lower_mul, mul_add, omega_mul, omega_mul, lower_mul,
    sharp_omega, mul_sub]
  abel


private theorem weight_wedge (k : ℕ) (v : Fin k → Model n) :
    weight n (ιMulti ℝ k v) = ((n : ℝ) - k) • ιMulti ℝ k v := by
  induction k with
  | zero => simp [weight_one]
  | succ k ih =>
    rw [ιMulti_succ_apply, weight_mul, ih, mul_smul_comm, Nat.cast_succ, ← sub_sub,
      sub_smul ((n : ℝ) - k) 1, one_smul]

private theorem weight_degree (a : Fiber n) (k : ℕ) (ha : a ∈ ⋀[ℝ]^k (Model n)) :
    weight n a = ((n : ℝ) - k) • a := by
  rw [← ιMulti_span_fixedDegree] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact weight_wedge k v
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

private theorem weight_ins (d : Module.Dual ℝ (Model n)) (a : Fiber n) :
    weight n (ins d a) = ins d (weight n a) + ins d a := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, ins_one, weight_one,
      smul_zero, map_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul a v ha =>
    rw [ins_mul, map_sub, map_smul, weight_mul, ha, weight_mul, map_sub, ins_mul, ins_mul, mul_add]
    abel

private theorem raise_weight (a : Fiber n) :
    omega n * weight n a - weight n (omega n * a) = (2 : ℝ) • (omega n * a) := by
  simp only [omega, Finset.sum_mul, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, mul_assoc, weight_mul, weight_mul, mul_sub, two_smul]
  abel

private theorem lower_weight (a : Fiber n) :
    lower n (weight n a) - weight n (lower n a) = (-2 : ℝ) • lower n a := by
  simp only [lower, LinearMap.sum_apply, Module.End.mul_apply, map_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ins (LinearMap.proj (.inl i)) (ins (LinearMap.proj (.inr i)) (weight n a)) -
    weight n (ins (LinearMap.proj (.inl i)) (ins (LinearMap.proj (.inr i)) a)) = _
  rw [weight_ins, weight_ins, map_add, neg_smul, two_smul]
  unfold interior ins
  abel


-- 辛线性换图下的自然性。先处理一次收缩，再用它决定二次收缩。
private theorem ins_natural (g : Module.End ℝ (Model n))
    (hg : ∀ v w, poisson (g v) (g w) = poisson v w) (v : Model n) (a : Fiber n) :
    ExteriorAlgebra.map g (ins (poisson v) a) =
      ins (poisson (g v)) (ExteriorAlgebra.map g a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ins_one, smul_zero, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul a w ha =>
    rw [ins_mul, map_sub, map_smul, map_mul, map_apply_ι, ha,
      map_mul, map_apply_ι, ins_mul, hg]

private theorem lower_natural (g : Module.End ℝ (Model n))
    (hg : ∀ v w, poisson (g v) (g w) = poisson v w) (a : Fiber n) :
    ExteriorAlgebra.map g (lower n a) = lower n (ExteriorAlgebra.map g a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, lower_one, smul_zero, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul a w ha =>
    rw [lower_mul, map_add, ins_natural g hg, map_mul, map_apply_ι, ha,
      map_mul, map_apply_ι, lower_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]

-- 局部常系数线性算子只要与过渡映射相容，就将光滑截面映为光滑截面。
private def onForms (h : Darboux n M) (T : Module.End ℝ (Fiber n))
    (hT : ∀ g : Module.End ℝ (Model n), ExteriorAlgebra.map g (omega n) = omega n →
      (∀ v w, poisson (g v) (g w) = poisson v w) →
      ∀ a, ExteriorAlgebra.map g (T a) = T (ExteriorAlgebra.map g a)) :
    Module.End ℝ (forms n M) :=
  (T.compLeft M).restrict (p := forms n M) (q := forms n M) (by
    intro a ha x f
    apply (ha x (f.comp T)).congr
    intro u hu
    let z := (chartAt (Model n) x).symm u
    have hz := h x z z ((chartAt (Model n) x).map_target hu) (mem_chart_source (Model n) z)
    change f (ExteriorAlgebra.map (pull n x z z) (T (a z))) =
      f (T (ExteriorAlgebra.map (pull n x z z) (a z)))
    rw [hT _ hz.1 hz.2])

end OMA.S_mo_317257_c2

open OMA.S_mo_317257_c2

theorem OMA.solution : type_of% @OMA.S_mo_317257_c2.main := by
  intro n M top charts smooth h
  let L := onForms h (LinearMap.mulLeft ℝ (omega n)) (by
    intro g hg _ a
    change ExteriorAlgebra.map g (omega n * a) = omega n * ExteriorAlgebra.map g a
    rw [map_mul, hg])
  let Λ := onForms h (lower n) (fun g _ hg => lower_natural g hg)
  let H := L * Λ - Λ * L
  refine ⟨L, Λ, H, fun _ _ => rfl, fun _ _ => rfl, ?_, rfl, ?_, ?_⟩
  · intro a x k hk
    exact weight_degree (a.val x) k hk
  · apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext x
    exact raise_weight (a.val x)
  · apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext x
    exact lower_weight (a.val x)

