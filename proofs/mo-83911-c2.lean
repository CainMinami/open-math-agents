import OMAStatements.S_mo_83911_c2

open OMA.S_mo_83911_c2 Matrix Filter Topology
open scoped Matrix.Norms.Operator
namespace Three

/- 若有按包含关系最大的定义域，它就包含每个基下的对角矩阵，
因为固定基下轮换三个对角元给出满足全部条件的三阶映射。 -/
abbrev I3 := Fin 3
abbrev E (i j : I3) : Mat := single i j 1
def rot (d : I3 → ℂ) : I3 → ℂ := ![d 1, d 2, d 0]

def locus : Set Mat := {A | ∃ P Q : Mat, P * Q = 1 ∧ Q * P = 1 ∧
  ∃ d : I3 → ℂ, A = P * diagonal d * Q}

lemma rotate_domain (P Q : Mat) (hp : P * Q = 1) (hq : Q * P = 1) :
    Admissible (Set.range fun d : I3 → ℂ => P * diagonal d * Q) := by
  let g := fun A : Mat => P * diagonal (rot (Q * A * P).diag) * Q
  have hg (d : I3 → ℂ) : g (P * diagonal d * Q) = P * diagonal (rot d) * Q := by
    simp [g, Matrix.mul_assoc, hq, ← Matrix.mul_assoc Q P]
  have inj (a b : I3 → ℂ) (h : P * diagonal a * Q = P * diagonal b * Q) : a = b := by
    have k := congrArg (fun M : Mat => (Q * M * P).diag) h
    simpa [Matrix.mul_assoc, hq, ← Matrix.mul_assoc Q P] using k
  let G : Mat →ₗ[ℂ] Mat :=
    { toFun := g
      map_add' := by
        intro A B
        have r (a b : I3 → ℂ) : rot (a + b) = rot a + rot b := by
          funext i; fin_cases i <;> rfl
        have w (a b : I3 → ℂ) : diagonal (a + b) = diagonal a + diagonal b :=
          (diagonalLinearMap I3 ℂ ℂ).map_add a b
        simp only [g, mul_add, add_mul, diag_add, r, w]
      map_smul' := by
        intro c A
        have r (a : I3 → ℂ) : rot (c • a) = c • rot a := by
          funext i; fin_cases i <;> rfl
        simp [g, r] }
  refine ⟨g, ?_, fun A _ => (G.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact ⟨rot d, (hg d).symm⟩
  · rintro _ ⟨d, rfl⟩
    simp only [hg]
    have : rot (rot (rot d)) = d := by funext i; fin_cases i <;> rfl
    rw [this]
  · let d : I3 → ℂ := ![0, 1, 0]
    refine ⟨_, ⟨d, rfl⟩, ?_⟩
    rw [hg]
    intro h
    have := congrFun (inj _ _ h) 0
    norm_num [rot, d] at this
  · rintro _ ⟨d, rfl⟩ x
    rw [hg, hg]
    have sub (u : I3 → ℂ) : x • (1 : Mat) - P * diagonal u * Q =
        P * diagonal (fun i => x - u i) * Q := by
      have he : diagonal (fun i => x - u i) = x • (1 : Mat) - diagonal u := by
        rw [smul_one_eq_diagonal, ← diagonal_sub]
      rw [he, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hp]
    have prod (U V : Mat) : P * U * Q * (P * V * Q) = P * (U * V) * Q := by
      simp [Matrix.mul_assoc, ← Matrix.mul_assoc Q P, hq]
    have detp (U : Mat) : (P * U * Q).det = U.det := by
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, hp, det_one, one_mul]
    rw [sub, sub, sub, prod, prod, detp, diagonal_mul_diagonal, diagonal_mul_diagonal,
      det_diagonal, Fin.prod_univ_three]
    let c := (x - d 0) * (x - d 1) * (x - d 2)
    have r : (fun i => (x - d i) * (x - rot d i) * (x - rot (rot d) i)) =
        fun _ : I3 => c := by
      funext i; fin_cases i <;> simp [rot, c] <;> ring
    rw [r, ← smul_one_eq_diagonal, mul_smul_comm, mul_one, smul_mul_assoc, hp]


lemma in_locus (d : I3 → ℂ) : diagonal d ∈ locus :=
  ⟨1, 1, mul_one _, mul_one _, d, by simp⟩

lemma shear (d : I3 → ℂ) (i j : I3) (h : d j ≠ d i) (z : ℂ) :
    diagonal d + z • E i j ∈ locus := by
  let U := E i j
  let a := z / (d j - d i)
  have hne : j ≠ i := fun e => h (congrArg d e)
  have sq : U * U = 0 := single_mul_single_of_ne _ _ _ _ hne _
  have left : U * diagonal d = d j • U := by
    ext k l
    by_cases e : j = l
    · subst l; simp [mul_diagonal, mul_comm]
    · simp [mul_diagonal, U, E, e]
  have right : diagonal d * U = d i • U := by
    ext k l
    by_cases e : i = k
    · subst k; simp [diagonal_mul]
    · simp [diagonal_mul, U, E, e]
  refine ⟨1 + a • U, 1 - a • U, ?_, ?_, d, ?_⟩
  · simp [mul_sub, add_mul, sq]
  · simp [mul_add, sub_mul, sq]
  · rw [add_mul, one_mul, smul_mul_assoc, left, mul_sub, mul_one, add_mul,
        mul_smul_comm, right, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, sq]
    have eq : z = a * d j - a * d i := by
      rw [← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    change diagonal d + z • U = _
    conv_lhs => rw [eq]
    module

/- 取闭包只用于导数满足的连续恒等式。原定义域无需闭。
对角矩阵加上任意单个矩阵元的扰动都属于这个闭包。 -/
def test := closure locus
lemma perturb (d : I3 → ℂ) (i j : I3) (z : ℂ) :
    diagonal d + z • E i j ∈ test := by
  by_cases e : i = j
  · subst j
    apply subset_closure
    convert in_locus (fun k => d k + if i = k then z else 0) using 1
    ext k l
    by_cases q : k = l
    · subst l; by_cases v : i = k <;> simp [E, v]
    · simp [E, q, show ¬ (i = k ∧ i = l) by grind]
  by_cases h : d j = d i
  · let F := fun t : ℂ => diagonal (fun k => d k + if i = k then t else 0) + z • E i j
    have hc : Continuous F := by
      unfold F
      apply Continuous.add _ continuous_const
      apply (diagonalLinearMap I3 ℂ ℂ).continuous_of_finiteDimensional.comp
      apply continuous_pi
      intro k
      by_cases r : i = k <;> simp [r] <;> fun_prop
    have h0 : F 0 = diagonal d + z • E i j := by simp [F]
    rw [← h0]
    apply mem_closure_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (b := 𝓝[≠] (0 : ℂ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply shear
    simp [e, h, show t ≠ 0 from ht]
  exact subset_closure (shear d i j h z)

def Fact (A B C : Mat) := ∀ x : ℂ,
    (x • (1 : Mat) - A) * (x • (1 : Mat) - B) * (x • (1 : Mat) - C) =
      (x • (1 : Mat) - A).det • (1 : Mat)

lemma adjshift (A : Mat) (x : ℂ) :
    (x • (1 : Mat) - A).adjugate = (x*x) • (1 : Mat) - x • (A.trace • (1 : Mat) - A) +
      A.adjugate := by
  rw [adjugate_fin_three, adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace, Fin.sum_univ_three] <;> ring

/- 与 adj(xI - A) 比较。在 x = 0, 1, -1 处消去两边的公共项，
得到轨道和及相邻两项的有序乘积，无需假定矩阵两两交换。 -/
lemma coeff {A B C : Mat} (hf : Fact A B C) :
    A + B + C = A.trace • (1 : Mat) ∧ B * C = A.adjugate := by
  let U := A.trace • (1 : Mat) - A - (B + C)
  let V := B * C - A.adjugate
  have aux (x : ℂ) : (x • (1 : Mat) - A) * (x • U + V) = 0 := by
    have k : x • U + V = (x • (1 : Mat) - B) * (x • (1 : Mat) - C) -
        (x • (1 : Mat) - A).adjugate := by
      rw [adjshift, sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm,
          mul_one, smul_mul_assoc, one_mul]
      unfold U V
      module
    rw [k, mul_sub, ← mul_assoc, hf, mul_adjugate, sub_self]
  have h0 : A * V = 0 := by simpa using aux 0
  have h1 : U + V - A * U = 0 := by
    have k := aux 1
    simp [sub_mul, mul_add, h0] at k
    exact (show U + V - A * U = U - A * U + V by abel).trans k
  have h2 : U - V + A * U = 0 := by
    have k := aux (-1)
    simp [sub_mul, mul_add, h0] at k
    exact (show U - V + A * U = A * U + U + -V by abel).trans k
  have u : U = 0 := by
    have k : U + U = 0 := by
      calc
        _ = (U + V - A * U) + (U - V + A * U) := by abel
        _ = 0 := by rw [h1, h2, zero_add]
    ext i j
    have w := congrArg (fun M : Mat => M i j) k
    simp only [Matrix.add_apply, Matrix.zero_apply] at w ⊢
    linear_combination w / 2
  have v : V = 0 := by simpa [u] using h1
  exact ⟨by
            unfold U at u
            have k := sub_eq_zero.mp u
            rw [add_assoc, ← k]; abel, sub_eq_zero.mp v⟩


lemma along (A : Mat) (hA : A ∈ locus) (t : ℂ) : t • A ∈ locus := by
  obtain ⟨P,Q,p,q,d,rfl⟩ := hA
  refine ⟨P,Q,p,q,t • d, ?_⟩
  have w : diagonal (t • d) = t • diagonal d :=
    (diagonalLinearMap I3 ℂ ℂ).map_smul t d
  simp [w]

lemma zero_locus : (0 : Mat) ∈ locus := by
  simpa using along _ (in_locus fun _ => 1) 0

lemma single_test (i j : I3) (z : ℂ) : single i j z ∈ test := by
  simpa [E, smul_single] using perturb (fun _ => 0) i j z

lemma extend {F G : Mat → Mat} (hf : Continuous F) (hg : Continuous G)
    (a : ∀ X Y, F (X+Y) = F X + F Y) (b : ∀ X Y, G (X+Y) = G X + G Y)
    (k : ∀ A ∈ locus, F A = G A) : ∀ A, F A = G A := by
  intro A
  induction A using Matrix.induction_on with
  | h_add X Y u v => rw [a, b, u, v]
  | h_std_basis i j z => exact Set.EqOn.closure (show locus.EqOn F G from fun _ h => k _ h) hf hg (single_test i j z)

lemma along_real (A : Mat) (ha : A ∈ locus) (t : ℝ) : t • A ∈ locus := by
  simpa only [Complex.coe_smul] using along A ha (t : ℂ)

lemma ray (A : Mat) : HasDerivAt (fun t : ℝ => t • A) A 0 := by
  simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const A

lemma sandwich (N : Mat) (h : ∀ Y : Mat, N * Y * N = 0) : N = 0 := by
  ext i j
  have k := congrArg (fun A : Mat => A i j) (h (E j i))
  simp only [Matrix.zero_apply, E, Matrix.mul_apply, single_apply] at k ⊢
  simp [ite_and, Finset.sum_ite_eq] at k
  exact k

lemma along_deriv {S : Set Mat} (sub : locus ⊆ S) {f : Mat → Mat} {L : Mat →L[ℝ] Mat}
    (hf : HasFDerivWithinAt f L S 0) (A : Mat) (ha : A ∈ locus) :
    HasDerivAt (fun t : ℝ => f (t • A)) (L A) 0 := by
  have k : HasFDerivWithinAt f L S ((0 : ℝ) • A) := by
    rw [zero_smul]; exact hf
  exact k.comp_hasDerivAt 0 (ray A) (Eventually.of_forall fun t => sub (along_real A ha t))

lemma tangent_cube {S : Set Mat} (sub : locus ⊆ S) (f : Mat → Mat) (maps : Set.MapsTo f S S)
    (hf : DifferentiableWithinAt ℝ f S 0)
    (hg : DifferentiableWithinAt ℝ f S (f 0)) (hk : DifferentiableWithinAt ℝ f S (f (f 0)))
    (h : ∀ A ∈ locus, f (f (f A)) = A) :
    ∀ A, fderivWithin ℝ f S (f (f 0)) (fderivWithin ℝ f S (f 0) (fderivWithin ℝ f S 0 A)) = A := by
  apply extend (by fun_prop) (by fun_prop) (by intros; simp) (by intros; rfl)
  intro A ha
  have a : HasDerivAt (fun t : ℝ => f (f (f (t • A))))
      (fderivWithin ℝ f S (f (f 0)) (fderivWithin ℝ f S (f 0) (fderivWithin ℝ f S 0 A))) 0 := by
    have u := hk.hasFDerivWithinAt.comp 0 (hg.hasFDerivWithinAt.comp 0 hf.hasFDerivWithinAt maps) (maps.comp maps)
    exact along_deriv sub u A ha
  simp_rw [fun t => h _ (along_real A ha t)] at a
  exact a.unique (ray A)

/- 设 N = f(0)。轨道和及乘积给出 f²(0) = -N 和 N² = 0。
对 f(A) f²(A) = adj(A) 沿直线求导，左乘 N 得 N Df(0)[A] N = 0。
三次迭代的导数保证 Df(0) 满射，故 N = 0。 -/
set_option maxHeartbeats 800000 in
lemma fixed_zero {S : Set Mat} (sub : locus ⊆ S) (f : Mat → Mat) (maps : Set.MapsTo f S S)
    (hf : DifferentiableWithinAt ℝ f S 0)
    (hg : DifferentiableWithinAt ℝ f S (f 0)) (surj : Function.Surjective (fderivWithin ℝ f S 0))
    (h : ∀ A ∈ locus, A + f A + f (f A) = A.trace • (1 : Mat) ∧
        f A * f (f A) = A.adjugate) : f 0 = 0 := by
  have sum := (h 0 zero_locus).1
  have prod := (h 0 zero_locus).2
  have neg : f (f 0) = -f 0 := by
    simp only [zero_add, trace_zero, zero_smul] at sum
    exact eq_neg_of_add_eq_zero_right sum
  have sq : f 0 * f 0 = 0 := by
    rw [neg, mul_neg] at prod
    simpa [adjugate_fin_three] using prod
  have all : ∀ A, f 0 * fderivWithin ℝ f S 0 A * f 0 = (0 : Mat) := by
    refine extend (F := fun A => f 0 * fderivWithin ℝ f S 0 A * f 0) (G := fun _ => 0)
      ((continuous_const.mul (fderivWithin ℝ f S 0).continuous).mul continuous_const)
      continuous_const (by intros; simp [mul_add, add_mul]) (by intros; simp) ?_
    intro A ha
    have p := (along_deriv sub hf.hasFDerivWithinAt A ha).mul
      (along_deriv sub (hg.hasFDerivWithinAt.comp 0 hf.hasFDerivWithinAt maps) A ha)
    have eq : (fun t : ℝ => f (t • A)) * (fun t : ℝ => (f ∘ f) (t • A)) =
        (fun t : ℝ => (t*t) • A.adjugate) := by
      funext t
      rw [Pi.mul_apply, Function.comp_apply, (h _ (along_real A ha t)).2]
      have u := adjugate_smul (t : ℂ) A
      simpa [pow_two, ← Complex.ofReal_mul, Complex.coe_smul] using u
    rw [eq] at p
    have r := p.unique (((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).smul_const A.adjugate)
    simp only [Function.comp_apply, zero_smul, neg, mul_neg, mul_zero, zero_mul, add_zero] at r
    have t := congrArg (fun X : Mat => f 0 * X) r
    simpa only [mul_add, mul_neg, ← mul_assoc, sq, zero_mul, mul_zero, add_zero, neg_eq_zero] using t
  apply sandwich
  intro Y
  obtain ⟨A,rfl⟩ := surj Y
  exact all A

structure Cycle (A B C : Mat) : Prop where
  sum : A + B + C = A.trace • (1 : Mat)
  ab : A * B = C.adjugate
  bc : B * C = A.adjugate
  ca : C * A = B.adjugate

lemma Cycle.scale {A B C : Mat} (k : Cycle A B C) (z : ℂ) :
    Cycle (z • A) (z • B) (z • C) := by
  constructor
  · rw [← smul_add, ← smul_add, k.sum, trace_smul, smul_assoc]
  · simp [smul_smul, adjugate_smul, pow_two, k.ab]
  · simp [smul_smul, adjugate_smul, pow_two, k.bc]
  · simp [smul_smul, adjugate_smul, pow_two, k.ca]

def cycles : Set (Mat × Mat × Mat) := {t | Cycle t.1 t.2.1 t.2.2}

lemma closed_cycles : IsClosed cycles := by
  have eq : cycles =
      {t : Mat × Mat × Mat | t.1 + t.2.1 + t.2.2 = t.1.trace • (1 : Mat)} ∩
      {t | t.1 * t.2.1 = t.2.2.adjugate} ∩
      {t | t.2.1 * t.2.2 = t.1.adjugate} ∩
      {t | t.2.2 * t.1 = t.2.1.adjugate} := by
    ext t
    exact ⟨fun k => ⟨⟨⟨k.sum, k.ab⟩, k.bc⟩, k.ca⟩, fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩⟩
  rw [eq]
  refine ((IsClosed.inter (isClosed_eq (by fun_prop) ?_) (isClosed_eq (by fun_prop) ?_)).inter
      (isClosed_eq (by fun_prop) ?_)).inter (isClosed_eq (by fun_prop) ?_)
  · exact (continuous_fst.matrix_trace).smul continuous_const
  all_goals apply Continuous.matrix_adjugate; fun_prop

/- 沿可对角化方向缩放，再令实参数趋于零。
三个二次恒等式因此传给实线性映射 L = Df(0)。 -/
lemma tangent {S : Set Mat} (sub : locus ⊆ S) (f : Mat → Mat) (maps : Set.MapsTo f S S)
    (hf : DifferentiableWithinAt ℝ f S 0) (h0 : f 0 = 0)
    (h : ∀ A ∈ locus, Cycle A (f A) (f (f A))) :
    ∀ A ∈ test, Cycle A (fderivWithin ℝ f S 0 A) (fderivWithin ℝ f S 0 (fderivWithin ℝ f S 0 A)) := by
  let L := fderivWithin ℝ f S 0
  have hc : IsClosed {A | Cycle A (L A) (L (L A))} :=
    closed_cycles.preimage (show Continuous (fun A => (A, L A, L (L A))) by fun_prop)
  suffices locus ⊆ {A | Cycle A (L A) (L (L A))} from fun _ ha => closure_minimal this hc ha
  intro A ha
  have a := along_deriv sub hf.hasFDerivWithinAt A ha
  have hg : HasFDerivWithinAt f L S (f 0) := by rw [h0]; exact hf.hasFDerivWithinAt
  have hd := hg.comp 0 hf.hasFDerivWithinAt maps
  have b := along_deriv sub hd A ha
  have a := hasDerivAt_iff_tendsto_slope_zero.mp a
  have b := hasDerivAt_iff_tendsto_slope_zero.mp b
  simp only [zero_add, zero_smul, Function.comp_apply, h0, sub_zero] at a b
  refine closed_cycles.mem_of_tendsto
    ((tendsto_const_nhds (x := A)).prodMk_nhds (a.prodMk_nhds b)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have k := (h _ (along_real A ha t)).scale ((t⁻¹ : ℝ) : ℂ)
  simp only [Complex.coe_smul, inv_smul_smul₀ (show t ≠ 0 from ht)] at k
  exact k

lemma Cycle.dets {A B C : Mat} (k : Cycle A B C) :
    B.det = A.det ∧ C.det = A.det := by
  have tr (X Y Z : Mat) (h : Y * Z = X.adjugate) :
      (X * Y * Z).trace = X.det * 3 := by
    rw [mul_assoc, h, mul_adjugate, trace_smul, trace_one]
    simp
  have eq1 := trace_mul_cycle B C A
  have eq2 := trace_mul_cycle A B C
  rw [tr _ _ _ k.ca, tr _ _ _ k.bc] at eq1
  rw [tr _ _ _ k.bc, tr _ _ _ k.ab] at eq2
  exact ⟨mul_right_cancel₀ (by norm_num : (3:ℂ) ≠ 0) eq1,
    mul_right_cancel₀ (by norm_num : (3:ℂ) ≠ 0) eq2.symm⟩

set_option maxHeartbeats 800000 in
lemma det_diff (X Y : Mat) : (X + Y).det - (X - Y).det =
    2 * (Y * X.adjugate).trace + 2 * Y.det := by
  simp [det_fin_three, adjugate_fin_three, trace, Fin.sum_univ_three, mul_apply]
  ring

lemma unit_diag (i : I3) :
    E i i = diagonal (fun k => if i = k then (1:ℂ) else 0) := by
  ext k l
  simp only [E, single_apply, diagonal_apply]
  split_ifs <;> grind

lemma unit_test (i k l : I3) (z : ℂ) : E i i + z • E k l ∈ test := by
  rw [unit_diag]
  exact perturb _ _ _ _

lemma unit_adj (i j : I3) : (E i j).adjugate = 0 := by
  rw [adjugate_fin_three]
  have z : (!![0,0,0;0,0,0;0,0,0] : Mat) = 0 := by
    ext k l; fin_cases k <;> fin_cases l <;> rfl
  fin_cases i <;> fin_cases j <;> simp [E, z]

lemma trace_ext (X : Mat) (h : ∀ Y : Mat, (Y * X).trace = 0) : X = 0 := by
  ext i j
  simpa [E, trace_single_mul] using h (E j i)

/- 行列式在 Eᵢᵢ 处的一阶项消失。利用正负扰动取差和 L 的满射性，
同一性质传给 L(Eᵢᵢ)。 -/
lemma adj_image (L : Mat →L[ℝ] Mat) (s : Function.Surjective L)
    (h : ∀ A ∈ test, (L A).det = A.det) (i : I3) : (L (E i i)).adjugate = 0 := by
  apply trace_ext
  intro Y
  obtain ⟨A,rfl⟩ := s Y
  induction A using Matrix.induction_on with
  | h_add X Y a b => rw [map_add, add_mul, trace_add, a, b, add_zero]
  | h_std_basis j k z =>
    have p : E i i + single j k z ∈ test := by
      simpa [E, smul_single] using unit_test i j k z
    have m : E i i - single j k z ∈ test := by
      simpa [sub_eq_add_neg, neg_smul, E, smul_single] using unit_test i j k (-z)
    have u := det_diff (L (E i i)) (L (single j k z))
    rw [← map_add, ← map_sub, h _ p, h _ m, h _ (single_test _ _ _), det_diff, unit_adj,
      mul_zero, trace_zero] at u
    linear_combination -u / 2

lemma tr_unit (i : I3) : (E i i).trace = 1 := by
  rw [unit_diag, trace_diagonal]
  simp

lemma split_one : E 0 0 + E 1 1 + E 2 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E]

lemma sum_linear (L : Mat →L[ℝ] Mat) (h : ∀ A ∈ test, Cycle A (L A) (L (L A))) :
    ∀ A : Mat, A + L A + L (L A) = A.trace • (1 : Mat) := by
  intro A
  induction A using Matrix.induction_on with
  | h_add X Y u v =>
    rw [trace_add, add_smul, ← u, ← v, map_add, map_add]
    abel
  | h_std_basis i j z => exact (h _ (single_test i j z)).sum

lemma rc (i : I3) (B C : Mat) (k : Cycle (E i i) B C)
    (b : B.adjugate = 0) (c : C.adjugate = 0) :
    (∀ j, B i j = 0) ∧ (∀ j, B j i = 0) := by
  have ab := k.ab.trans c
  have ca := k.ca.trans b
  have s := k.sum
  rw [tr_unit, one_smul] at s
  constructor
  · intro j
    have u := congrArg (fun A : Mat => A i j) ab
    simpa only [E, single_mul_apply_same, one_mul, Matrix.zero_apply] using u
  · intro j
    have u := congrArg (fun A : Mat => A j i) ca
    simp only [E, mul_single_apply_same, mul_one, Matrix.zero_apply] at u
    have v := congrArg (fun A : Mat => A j i) s
    simpa [E, u, single_apply, Matrix.one_apply, eq_comm] using v

lemma diag_pieces (B : I3 → Mat) (s : B 0 + B 1 + B 2 = 1)
    (r : ∀ i, (∀ j, B i i j = 0) ∧ (∀ j, B i j i = 0)) (i : I3) :
    B i = diagonal (B i).diag := by
  ext j k
  by_cases e : j = k
  · subst k; simp
  rw [diagonal_apply_ne _ e]
  have a := congrArg (fun A : Mat => A j k) s
  simp only [Matrix.add_apply, Matrix.one_apply, if_neg e] at a
  by_cases x : i = j
  · subst i; exact (r j).1 k
  by_cases y : i = k
  · subst i; exact (r k).2 j
  have z : B j j k = 0 := (r j).1 k
  have w : B k j k = 0 := (r k).2 j
  have m : B i j k + B j j k + B k j k = B 0 j k + B 1 j k + B 2 j k := by
    have perms : ({i,j,k} : Finset I3) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [x, y, e, I3]
    have q := congrArg (fun T : Finset I3 => ∑ t ∈ T, B t j k) perms
    simpa [x, y, e, Fin.sum_univ_three, add_assoc] using q
  simpa [z, w, a] using m

lemma unit_plus_adj (i j : I3) :
    (E i i + E i j).adjugate = 0 ∧ (E j j + E i j).adjugate = 0 := by
  have z : (!![0,0,0;0,0,0;0,0,0] : Mat) = 0 := by
    ext k l; fin_cases k <;> fin_cases l <;> rfl
  rw [adjugate_fin_three, adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [E, z]

lemma cross (L : Mat →L[ℝ] Mat) (h : ∀ A ∈ test, Cycle A (L A) (L (L A)))
    (i j k : I3) (e : (E k k + E i j).adjugate = 0) :
    L (E k k) * L (L (E i j)) + L (E i j) * L (L (E k k)) = 0 := by
  have a := (h (E k k) (single_test _ _ _)).bc
  have b := (h (E i j) (single_test _ _ _)).bc
  have c := (h (E k k + E i j) (by simpa using unit_test k i j 1)).bc
  rw [map_add, map_add, add_mul, mul_add, mul_add, a, b, unit_adj, unit_adj,
      zero_add, add_zero, e] at c
  exact c

/- 对 Eᵢᵢ + Eᵢⱼ 和 Eⱼⱼ + Eᵢⱼ 分别使用乘积恒等式。
若两个指定对角元都非零，则 L(Eᵢⱼ) 与 L²(Eᵢⱼ) 的 (i,j) 元都为零，
与轨道和的 (i,j) 元矛盾。 -/
lemma impossible_entry (L : Mat →L[ℝ] Mat)
    (h : ∀ A ∈ test, Cycle A (L A) (L (L A)))
    (db : ∀ k, L (E k k) = diagonal (L (E k k)).diag)
    (dc : ∀ k, L (L (E k k)) = diagonal (L (L (E k k))).diag)
    (rb : ∀ k, L (E k k) k k = 0)
    (rc' : ∀ k, L (L (E k k)) k k = 0)
    (i j : I3) (x : L (E j j) i i ≠ 0) (y : L (L (E i i)) j j ≠ 0) : False := by
  have aux (k : I3) (e : (E k k + E i j).adjugate = 0) :
      L (E k k) i i * L (L (E i j)) i j + L (E i j) i j * L (L (E k k)) j j = 0 := by
    have u := cross L h i j k e
    rw [dc k] at u
    nth_rw 1 [db k] at u
    have v := congrArg (fun A : Mat => A i j) u
    simpa only [Matrix.add_apply, Matrix.zero_apply, diagonal_mul, mul_diagonal, diag_apply] using v
  have p := aux i (unit_plus_adj i j).1
  have q := aux j (unit_plus_adj i j).2
  rw [rb, zero_mul, zero_add] at p
  rw [rc', mul_zero, add_zero] at q
  have ne : j ≠ i := by rintro rfl; exact x (rb _)
  have t := congrArg (fun A : Mat => A i j) (sum_linear L h (E i j))
  simp only [Matrix.add_apply, (mul_eq_zero.mp p).resolve_right y,
    (mul_eq_zero.mp q).resolve_left x, add_zero, Matrix.smul_apply, Matrix.one_apply,
    if_neg (Ne.symm ne), smul_zero] at t
  simp [E] at t

lemma obstruction (L : Mat →L[ℝ] Mat) (cube : ∀ A, L (L (L A)) = A)
    (h : ∀ A ∈ test, Cycle A (L A) (L (L A))) : False := by
  let B := fun i => L (E i i)
  let C := fun i => L (B i)
  have surj : Function.Surjective L := fun A => ⟨L (L A), cube A⟩
  have ab (i : I3) : (B i).adjugate = 0 :=
    adj_image L surj (fun _ ha => (h _ ha).dets.1) i
  have ac (i : I3) : (C i).adjugate = 0 :=
    adj_image (L.comp L) (surj.comp surj) (fun _ ha => (h _ ha).dets.2) i
  have s (i : I3) : E i i + B i + C i = 1 := by
    simpa only [tr_unit, one_smul] using (sum_linear L h (E i i))
  have fix : L 1 = 1 := by
    have a := congrArg L (s 0)
    rw [map_add, map_add] at a
    change B 0 + C 0 + L (L (L (E 0 0))) = L 1 at a
    rw [cube] at a
    exact a.symm.trans ((show B 0 + C 0 + E 0 0 = E 0 0 + B 0 + C 0 by abel).trans (s 0))
  have sb : B 0 + B 1 + B 2 = 1 := by
    unfold B; rw [← map_add, ← map_add, split_one, fix]
  have sc : C 0 + C 1 + C 2 = 1 := by
    unfold C; rw [← map_add, ← map_add, sb, fix]
  have r (i : I3) := rc i (B i) (C i) (h _ (single_test i i 1)) (ab i) (ac i)
  have w (i : I3) : (∀ j, C i i j = 0) ∧ (∀ j, C i j i = 0) := by
    have u := s i
    constructor
    · intro j
      have v := congrArg (fun A : Mat => A i j) u
      simpa [E, (r i).1 j, single_apply, Matrix.one_apply] using v
    · intro j
      have v := congrArg (fun A : Mat => A j i) u
      simpa [E, (r i).2 j, single_apply, Matrix.one_apply, eq_comm] using v
  have bad := impossible_entry L h (diag_pieces B sb r) (diag_pieces C sc w)
    (fun k => (r k).1 k) (fun k => (w k).1 k)
  have tr (i : I3) : (B i).trace = 1 := by
    have a := sum_linear L h (L (E i i))
    rw [cube] at a
    have u : (B i).trace • (1 : Mat) = 1 :=
      a.symm.trans ((show B i + C i + E i i = E i i + B i + C i by abel).trans (s i))
    simpa using congrArg (fun A : Mat => A 0 0) u
  have bs (i : I3) : B 0 i i + B 1 i i + B 2 i i = 1 := by
    simpa using congrArg (fun A : Mat => A i i) sb
  have cs (i : I3) (hi : (0:I3) ≠ i) : B 0 i i + C 0 i i = 1 := by
    simpa [E, hi] using congrArg (fun A : Mat => A i i) (s 0)
  have t1 := tr 1
  have t2 := tr 2
  simp only [trace, Fin.sum_univ_three, diag_apply] at t1 t2
  have a : C 0 1 1 = B 1 0 0 := by
    linear_combination (cs 1 (by decide)) - (bs 1) + (r 1).1 1 + t2 - (r 2).1 2 -
      (bs 0) + (r 0).1 0
  have b : C 0 2 2 = B 2 0 0 := by
    linear_combination (cs 2 (by decide)) - (bs 2) + (r 2).1 2 + t1 - (r 1).1 1 -
      (bs 0) + (r 0).1 0
  by_cases x : B 1 0 0 = 0
  · have y : B 2 0 0 ≠ 0 := by
      intro u
      have v := bs 0
      rw [(r 0).1 0, x, u] at v
      norm_num at v
    exact bad 0 2 y (by change C 0 2 2 ≠ 0; rwa [b])
  exact bad 0 1 x (by change C 0 1 1 ≠ 0; rwa [a])

end Three

open Three

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83911_c2.main) := by
  rintro ⟨S, ⟨f, maps, diff, cube, _, fact⟩, greatest⟩
  have sub : locus ⊆ S := by
    rintro A ⟨P, Q, p, q, d, rfl⟩
    exact greatest _ (rotate_domain P Q p q) ⟨d, rfl⟩
  have a := sub zero_locus
  have b := maps a
  have d := diff _ a
  have e := diff _ b
  have tc := tangent_cube sub f maps d e (diff _ (maps b)) (fun _ h => cube _ (sub h))
  have inj : Function.Injective (fderivWithin ℝ f S 0) := by
    intro X Y u
    calc
      X = _ := (tc X).symm
      _ = _ := by rw [u, tc]
  have surj : Function.Surjective (fderivWithin ℝ f S 0) :=
    LinearMap.surjective_of_injective (f := (fderivWithin ℝ f S 0).toLinearMap) inj
  have fixed := fixed_zero sub f maps d e surj (fun A h => coeff (fact A (sub h)))
  simp only [fixed] at tc
  apply obstruction _ tc
  apply tangent sub f maps d fixed
  intro A ha
  have h := sub ha
  have k := coeff (fact _ h)
  refine ⟨k.1, ?_, k.2, ?_⟩
  · simpa only [cube A h, cube (f A) (maps h)] using (coeff (fact _ (maps (maps h)))).2
  · simpa only [cube A h] using (coeff (fact _ (maps h))).2

