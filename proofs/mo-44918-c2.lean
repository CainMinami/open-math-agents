import OMAStatements.S_mo_44918_c2

/-!
证明使用有限生成性和投射性提供的两对映射 p、s，只要求 p ∘ s = id。
投影 p 可以有非平凡的核，生成元无须线性无关。因子交换公式把任意模自同态
的行列式转到辅助函数模上，再把结果传回去。

矩阵仅用于辅助函数模之间的运算，指标来自生成族。用 Matrix.det_det
计算交换分块的行列式，无须为 A 或 B 选基，也无须取塔基。
-/

namespace NormTransfer
open LinearMap
variable {C B : Type} [CommRing C] [CommRing B] [Algebra C B]

/- 在直和上以两种顺序消元。只需要三个映射的行列式可交换。 -/
theorem swap {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module C P] [Module C Q]
    [Module.Free C P] [Module.Finite C P] [Module.Free C Q] [Module.Finite C Q]
    (f : P →ₗ[C] Q) (g : Q →ₗ[C] P) :
    LinearMap.det (LinearMap.id + g.comp f) = LinearMap.det (LinearMap.id + f.comp g) := by
  let x := fst C P Q
  let y := snd C P Q
  let U := (x - g.comp y).prod y
  let L := x.prod (y + f.comp x)
  let T := (x + g.comp y).prod (y - f.comp x)
  have hP : U.comp (T.comp L) = prodMap (LinearMap.id + g.comp f) (LinearMap.id : Q →ₗ[C] Q) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply Prod.ext <;> simp [U, T, L, x, y]
    abel
  have hQ : L.comp (T.comp U) = prodMap (LinearMap.id : P →ₗ[C] P) (LinearMap.id + f.comp g) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply Prod.ext <;> simp [U, T, L, x, y]
    abel
  have h : LinearMap.det (U.comp (T.comp L)) = LinearMap.det (L.comp (T.comp U)) := by
    simp only [det_comp]
    ac_rfl
  rwa [hP, hQ, det_prodMap, det_prodMap, det_id, det_id, mul_one, one_mul] at h

variable {n m : Type}
variable (p : (n → C) →ₗ[C] B) (s : B →ₗ[C] (n → C)) (h : p.comp s = LinearMap.id)

/- 在 s 的像上由 b 乘，在 p 的核上由 c 乘。这样得到保幺的环同态。 -/
noncomputable def act (z : B × C) : Module.End C (n → C) :=
  s.comp ((mulLeft C z.1).comp p) + z.2 • (LinearMap.id - s.comp p)

lemma act_apply (z : B × C) (x : n → C) :
    act p s z x = s (z.1 * p x) + z.2 • (x - s (p x)) := by
  rfl

include h in
lemma split_apply (x : B) : p (s x) = x := DFunLike.congr_fun h x

variable [Fintype n] [DecidableEq n]

noncomputable def rep (hs : p.comp s = LinearMap.id) : B × C →+* Matrix n n C where
  toFun z := toMatrix' (act p s z)
  map_zero' := by
    rw [show act p s (0 : B × C) = 0 by ext x i; simp [act_apply], map_zero]
  map_one' := by
    rw [show act p s (1 : B × C) = LinearMap.id by ext x i; simp [act_apply], toMatrix'_id]
  map_add' a b := by
    rw [← map_add]
    congr 1
    ext x i
    simp [act_apply, add_mul, add_smul]
    abel
  map_mul' a b := by
    rw [← toMatrix'_comp]
    congr 1
    ext x i
    simp [act_apply, split_apply p s hs, mul_assoc, mul_smul]

lemma rep_det [Module.Free C B] [Module.Finite C B] (b : B) :
    (rep p s h (b, 1)).det = Algebra.norm C b := by
  have he : act p s (b, 1) = LinearMap.id + s.comp ((mulLeft C (b - 1)).comp p) := by
    ext x i
    simp [act_apply, sub_mul]
    abel
  change (toMatrix' (act p s (b, 1))).det = _
  rw [det_toMatrix', he, swap]
  have he' : LinearMap.id + ((mulLeft C (b - 1)).comp p).comp s = mulLeft C b := by
    ext x
    simp [split_apply p s h, sub_mul]
  rw [he']
  rfl

noncomputable def projectRows : (m × n → C) →ₗ[C] (m → B) where
  toFun x i := p (fun j => x (i, j))
  map_add' x y := by
    funext i
    exact p.map_add (fun j => x (i, j)) (fun j => y (i, j))
  map_smul' r x := by
    funext i
    exact p.map_smul r (fun j => x (i, j))

noncomputable def sectionRows : (m → B) →ₗ[C] (m × n → C) where
  toFun x i := s (x i.1) i.2
  map_add' x y := by funext i; simp
  map_smul' r x := by funext i; simp

include h in
omit [Fintype n] [DecidableEq n] in
lemma rows_comp (x : m → B) :
    projectRows p (sectionRows s x) = x := by
  funext i
  exact split_apply p s h (x i)

open scoped Matrix
variable [Fintype m] [DecidableEq m]

/- 将 B 上的任意有限数组 X 与单位数组配对。第二个分量在投影的核上
   恒等作用，因而允许生成族带有任意关系。 -/
def paired (X : Matrix m m B) (C : Type) [CommRing C] : Matrix m m (B × C) :=
  Matrix.of fun i j => (X i j, (1 : Matrix m m C) i j)

omit [Algebra C B] in
lemma paired_det (X : Matrix m m B) :
    (paired X C).det = (X.det, 1) := by
  apply Prod.ext
  · change RingHom.fst B C (paired X C).det = X.det
    rw [RingHom.map_det]
    rfl
  · change RingHom.snd B C (paired X C).det = 1
    rw [RingHom.map_det]
    exact Matrix.det_one

lemma block_apply (X : Matrix m m B) (x : m × n → C) (i : m) (k : n) :
    (Matrix.comp m m n n C ((paired X C).map (rep p s h)) *ᵥ x) (i, k) =
      ∑ j, act p s (X i j, (1 : Matrix m m C) i j) (fun l => x (j, l)) k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (toMatrix'_mulVec (act p s (X i j, (1 : Matrix m m C) i j))
    (fun l => x (j, l))) k

lemma block_eq (X : Matrix m m B) :
    Matrix.toLin' (Matrix.comp m m n n C ((paired X C).map (rep p s h))) =
      LinearMap.id + (sectionRows s).comp
        (((X.toLin').restrictScalars C - LinearMap.id).comp (projectRows p)) := by
  apply LinearMap.ext
  intro x
  funext ⟨i, k⟩
  rw [Matrix.toLin'_apply, block_apply]
  simp only [act_apply, Pi.add_apply, Finset.sum_add_distrib, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Pi.zero_apply, ite_apply, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  change _ = x (i, k) + s ((X *ᵥ projectRows p x) i - projectRows p x i) k
  simp [Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, projectRows]
  abel

variable [Module.Free C B] [Module.Finite C B]

lemma transfer_array (X : Matrix m m B) :
    (X.toLin'.restrictScalars C).det = Algebra.norm C X.det := by
  obtain ⟨l, q, t, _, _, ht⟩ := Module.Finite.exists_comp_eq_id_of_projective C B
  rw [← rep_det q t ht, ← paired_det, Matrix.det_det, ← det_toLin', block_eq, swap]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, LinearMap.id_apply, comp_apply, rows_comp q t ht, LinearMap.sub_apply]
  abel

lemma transfer_pi (f : (m → B) →ₗ[B] (m → B)) :
    (f.restrictScalars C).det = Algebra.norm C f.det := by
  simpa only [Matrix.toLin'_toMatrix', det_toMatrix'] using
    transfer_array (C := C) (toMatrix' f)

variable {A : Type} [CommRing A] [Algebra B A] [Algebra C A] [IsScalarTower C B A]
  [Module.Free B A] [Module.Finite B A]

/- 用任意分裂满射分解 f - id。两个底环上的因子交换都不要求截面满射。 -/
lemma transfer (f : A →ₗ[B] A) :
    (f.restrictScalars C).det = Algebra.norm C f.det := by
  let : Module.Free C A := Module.Free.trans (S := B)
  let : Module.Finite C A := Module.Finite.trans B A
  obtain ⟨l, q, t, _, _, ht⟩ := Module.Finite.exists_comp_eq_id_of_projective B A
  let d := t.comp (f - LinearMap.id)
  have hf : f = LinearMap.id + q.comp d := by
    rw [show q.comp d = f - LinearMap.id by
      dsimp only [d]
      rw [← comp_assoc, ht, id_comp]]
    abel
  rw [hf, restrictScalars_add, restrictScalars_id, restrictScalars_comp, swap, swap d q]
  exact transfer_pi (C := C) (LinearMap.id + d.comp q)

end NormTransfer

theorem OMA.solution : type_of% @OMA.S_mo_44918_c2.main := by
  intro C B A _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro M _ _ _ _ u v
    rw [NormTransfer.transfer, NormTransfer.swap u v]
  · intro a
    exact NormTransfer.transfer (C := C) (Algebra.lmul B A a)
