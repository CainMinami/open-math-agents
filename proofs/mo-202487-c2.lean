import OMAStatements.S_mo_202487_c2

noncomputable section
open OMA.S_mo_202487_c2 Metric NormedSpace
open scoped RealInnerProductSpace
namespace OMA.S_mo_202487_c2

/- 在四维空间中，逆球极投影把一个圆变成两个仿射方程在 S³ 上的公共解集。 -/
def Round.row₁ (C : Round) (N : S) : E :=
  (2 : ℝ) • (frame N C.n : E) + ⟪C.n, C.c⟫ • (N : E)

def Round.row₂ (C : Round) (N : S) : E :=
  (4 - ‖C.c‖ ^ 2 + C.r ^ 2) • (N : E) - (4 : ℝ) • (frame N C.c : E)

def Round.equations (C : Round) (N : S) (p : E) : Prop :=
  ⟪C.row₁ N, p⟫ = ⟪C.n, C.c⟫ ∧ ⟪C.row₂ N, p⟫ = C.r ^ 2 - ‖C.c‖ ^ 2 - 4

def ballTest (N : S) (A B : Round) : Prop :=
  ∃ p : E, ‖p‖ < 1 ∧ A.equations N p ∧ B.equations N p

end OMA.S_mo_202487_c2

namespace CircleLink

variable (N : S) (C : Round)

lemma orth (x : Space) : ⟪(N : E), (frame N x : E)⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (frame N x).property

lemma orth' (x : Space) : ⟪(frame N x : E), (N : E)⟫ = 0 := by
  rw [real_inner_comm, orth]

lemma frame_inner (x y : Space) : ⟪(frame N x : E), (frame N y : E)⟫ = ⟪x,y⟫ :=
  (frame N).inner_map_map x y

lemma north : ⟪(N : E), (N : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

/- t = ‖x‖² 给出逆球极投影。增大 t 可得到开球内的点。 -/
def param (x : Space) (t : ℝ) : E :=
  (t + 4)⁻¹ • ((4 : ℝ) • (frame N x : E) + (t - 4) • (N : E))

lemma param_eq (x : Space) (t : ℝ) (ht : 0 ≤ t) :
    C.equations N (param N x t) ↔
    ⟪C.n, x - C.c⟫ = 0 ∧ t - 2 * ⟪C.c, x⟫ + ‖C.c‖ ^ 2 = C.r ^ 2 := by
  have ht' : 0 < t + 4 := by linarith
  simp only [Round.equations, Round.row₁, Round.row₂, param, inner_add_left,
    inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, orth, orth', frame_inner, north]
  apply and_congr <;> field_simp <;> constructor <;> intro h <;> linarith only [h]

lemma param_embed (x : Space) : (embed N x : E) = param N x (‖x‖ ^ 2) := by
  simp [embed, stereoInvFun_apply, param]

lemma embed_eq (x : Space) : C.equations N (embed N x) ↔ x ∈ C.points := by
  rw [param_embed, param_eq N C x _ (sq_nonneg _)]
  simp only [Round.points, Set.mem_ofPred_eq, norm_sub_sq_real, real_inner_comm x C.c]

lemma mem_component (x : S) : x ∈ C.linkComponent N ↔ C.equations N x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (embed_eq N C y).mpr hy
  · intro h
    have hn : (x : E) ≠ N := by
      intro e
      have hw := h.2
      rw [e, Round.row₂, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, north, orth'] at hw
      linarith
    let y := (frame N).symm (stereoToFun (N : E) x)
    have he : embed N y = x := by
      unfold embed y
      rw [LinearIsometryEquiv.apply_symm_apply, stereo_left_inv _ hn]
    exact ⟨y, (embed_eq N C y).mp (he.symm ▸ h), he⟩

lemma separate_components {A B : Round} (h : Disjoint A.points B.points) :
    Disjoint (A.linkComponent N) (B.linkComponent N) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have hxy := congrArg (fun q : S => stereoToFun (N : E) q) e
  simp only [embed, stereo_right_inv] at hxy
  have e' := (frame N).injective hxy
  exact Set.disjoint_left.mp h hx (e' ▸ hy)

lemma param_inside (x : Space) (t : ℝ) (ht : 0 ≤ t) :
    ‖param N x t‖ < 1 ↔ ‖x‖ ^ 2 < t := by
  have hp : 0 < t + 4 := by linarith
  rw [param, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_lt_iff₀ hp, mul_one, ← sq_lt_sq₀ (norm_nonneg _) hp.le,
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, orth',
    norm_smul, norm_smul, norm_eq_of_mem_sphere, ← Submodule.coe_norm,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, sq_abs]
  norm_num
  constructor <;> intro h <;> nlinarith

lemma inside : ∃ p : E, ‖p‖ < 1 ∧ C.equations N p := by
  let t := ‖C.c‖ ^ 2 + C.r ^ 2
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨param N C.c t, (param_inside N C.c t ht).mpr ?_, (param_eq N C C.c t ht).mpr ?_⟩
  · exact lt_add_of_pos_right _ (sq_pos_of_pos C.radius_pos)
  · simp only [sub_self, inner_zero_right, real_inner_self_eq_norm_sq, true_and]
    unfold t
    ring

lemma param_onto (p : E) (hp : ‖p‖ < 1) :
    ∃ (x : Space) (t : ℝ), 0 ≤ t ∧ param N x t = p := by
  let s := ⟪(N : E), p⟫
  have hs : |s| < 1 := by
    apply lt_of_le_of_lt (abs_real_inner_le_norm (N : E) p)
    rwa [norm_eq_of_mem_sphere, one_mul]
  have h₁ := sub_pos.mpr (abs_lt.mp hs).2
  have h₂ : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
  let t := 4 * (1+s) / (1-s)
  have ht : 0 < t := by unfold t; positivity
  let y : (ℝ ∙ (N : E))ᗮ := ⟨p - s • N.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [inner_sub_right, real_inner_smul_right, north, mul_one, sub_self])⟩
  let x := (frame N).symm ((2 / (1-s)) • y)
  refine ⟨x, t, ht.le, ?_⟩
  have hu : (t + 4)⁻¹ * (4 * (2 / (1 - s))) = 1 := by
    apply mul_left_cancel₀ (by positivity : t + 4 ≠ 0)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    unfold t
    field_simp
    ring
  have hv : (t + 4)⁻¹ * (t - 4) = s := by
    apply mul_left_cancel₀ (by positivity : t + 4 ≠ 0)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    unfold t
    field_simp
    ring
  unfold param x
  rw [LinearIsometryEquiv.apply_symm_apply, Submodule.coe_smul_of_tower, smul_add,
    smul_smul (4 : ℝ), smul_smul, smul_smul, hu, hv, one_smul]
  exact sub_add_cancel _ _

lemma powers (A B : Round) : test A B ↔ ballTest N A B := by
  constructor
  · rintro ⟨x, ha, hb, he, hi⟩
    rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_comm x A.c,
      ← real_inner_comm x B.c] at he
    let t := ‖x‖ ^ 2 + (A.r ^ 2 - ‖x - A.c‖ ^ 2)
    have hx : ‖x‖ ^ 2 < t := lt_add_of_pos_right _ (sub_pos.mpr hi)
    have ht := (sq_nonneg _).trans hx.le
    refine ⟨param N x t, (param_inside N x t ht).mpr hx, ?_, ?_⟩
    · apply (param_eq N A x t ht).mpr
      refine ⟨ha, ?_⟩
      unfold t
      rw [norm_sub_sq_real, ← real_inner_comm x A.c]
      ring
    · apply (param_eq N B x t ht).mpr
      refine ⟨hb, ?_⟩
      unfold t
      rw [norm_sub_sq_real, ← real_inner_comm x A.c]
      linarith
  · rintro ⟨p, hp, ha, hb⟩
    obtain ⟨x, t, ht, rfl⟩ := param_onto N p hp
    have hx := (param_inside N x t ht).mp hp
    obtain ⟨ha, h₁⟩ := (param_eq N A x t ht).mp ha
    obtain ⟨hb, h₂⟩ := (param_eq N B x t ht).mp hb
    refine ⟨x, ha, hb, ?_, ?_⟩
    · rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_comm x A.c,
        ← real_inner_comm x B.c]
      linarith
    · rw [norm_sub_sq_real, ← real_inner_comm x A.c]
      linarith

/- 从开球内任一点作射线。每条射线恰有一个球面交点。 -/
variable {p : E}

lemma ray (hp : ‖p‖ < 1) {v : E} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ‖p + r • v‖ = 1 := by
  have hn := norm_pos_iff.mpr hv
  let R := 2 / ‖v‖
  have hr : 0 < R := by unfold R; positivity
  have hu : 1 ≤ ‖p + R • v‖ := by
    have h := norm_sub_norm_le (R • v) (-p)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, show R * ‖v‖ = 2 from div_mul_cancel₀ _ hn.ne'] at h
    linarith
  obtain ⟨r, hr', he⟩ := intermediate_value_Icc hr.le
    (f := fun t : ℝ => ‖p + t • v‖) (by fun_prop)
    (show (1 : ℝ) ∈ Set.Icc ‖p + (0 : ℝ) • v‖ ‖p + R • v‖ from
      ⟨by simpa using hp.le, hu⟩)
  refine ⟨r, lt_of_le_of_ne hr'.1 ?_, he⟩
  rintro rfl
  simp only [zero_smul, add_zero] at he
  exact hp.ne he

lemma smaller (hp : ‖p‖ < 1) (x y : S) {r : ℝ} (hr : 0 < r)
    (e : (x : E) - p = r • ((y : E) - p)) : 1 ≤ r := by
  by_contra! h
  have hc : (x : E) = r • (y : E) + (1-r) • p := by
    rw [smul_sub] at e
    rw [sub_smul, one_smul, sub_eq_iff_eq_add.mp e]
    abel
  have ha := norm_add_le (r • (y : E)) ((1-r) • p)
  rw [← hc, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos (sub_pos.mpr h)] at ha
  nlinarith

lemma off (hp : ‖p‖ < 1) (x : S) : (x : E) - p ≠ 0 := by
  intro h
  exact hp.ne (by rw [← sub_eq_zero.mp h, norm_eq_of_mem_sphere])

variable {L : E →ₗ[ℝ] E}

lemma nz (hp : ‖p‖ < 1) (hi : Function.Injective L) (x : S) :
    L (x.val - p) ≠ 0 := by
  exact fun h => off hp x (hi (h.trans (map_zero L).symm))

def radial (hp : ‖p‖ < 1) (hi : Function.Injective L) (x : S) : S :=
  ⟨normalize (L (x.val - p)), mem_sphere_zero_iff_norm.mpr (norm_normalize (nz hp hi x))⟩

lemma radial_bound (hp : ‖p‖ < 1) (hi : Function.Injective L) {x y : S}
    (e : radial hp hi x = radial hp hi y) :
    ‖L (y.val - p)‖ ≤ ‖L (x.val - p)‖ := by
  have hx := norm_pos_iff.mpr (nz hp hi x)
  have hy := norm_pos_iff.mpr (nz hp hi y)
  have h : x.val - p = (‖L (x.val - p)‖ / ‖L (y.val - p)‖) • (y.val - p) := by
    apply hi
    rw [map_smul, div_eq_mul_inv, mul_smul]
    change L (x.val - p) = ‖L (x.val - p)‖ • (radial hp hi y).val
    rw [← e]
    exact (norm_smul_normalize _).symm
  exact (one_le_div hy).mp (smaller hp x y (div_pos hx hy) h)

lemma radial_bij (hp : ‖p‖ < 1) (hi : Function.Injective L) :
    Function.Bijective (radial hp hi) := by
  constructor
  · intro x y e
    have he := le_antisymm (radial_bound hp hi e.symm) (radial_bound hp hi e)
    have eq : ‖L (x.val - p)‖ • (radial hp hi x).val =
        ‖L (y.val - p)‖ • (radial hp hi y).val := by rw [he, e]
    simp only [radial, norm_smul_normalize] at eq
    exact Subtype.ext (sub_left_inj.mp (hi eq))
  · intro y
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hi y.val
    have hn : v ≠ 0 := fun h => ne_zero_of_mem_unit_sphere y (by rw [← hv, h, map_zero])
    obtain ⟨r, hr, he⟩ := ray hp hn
    refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr he⟩, Subtype.ext ?_⟩
    change normalize (L ((p + r • v) - p)) = y.val
    rw [add_sub_cancel_left, map_smul, hv, normalize_smul_of_pos hr,
      normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere y)]

def radialHomeo (hp : ‖p‖ < 1) (hi : Function.Injective L) : S ≃ₜ S :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (radial_bij hp hi)) (by
    change Continuous (radial hp hi)
    have hc := L.continuous_of_finiteDimensional
    unfold radial NormedSpace.normalize
    exact (Continuous.smul ((hc.comp (continuous_subtype_val.sub continuous_const)).norm.inv₀
      fun x : S => norm_ne_zero_iff.mpr (nz hp hi x))
      (hc.comp (continuous_subtype_val.sub continuous_const))).subtype_mk _)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev I := unitInterval

lemma mat_path (M : Mat) (hM : M.det ≠ 0) :
    ∃ (d : Fin 4 → ℝ) (m : I → Mat), Continuous m ∧
      m 0 = Matrix.diagonal d ∧ m 1 = M ∧ ∀ t, (m t).det ≠ 0 := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun X : Mat => ∃ (d : Fin 4 → ℝ) (m : I → Mat), Continuous m ∧
      m 0 = Matrix.diagonal d ∧ m 1 = X ∧ ∀ t, (m t).det ≠ 0) M hM ?_ ?_ ?_
  · intro d hd
    exact ⟨d, fun _ => Matrix.diagonal d, continuous_const, rfl, rfl, fun _ => hd⟩
  · rintro ⟨i,j,h,c⟩
    refine ⟨fun _ => 1, fun t => Matrix.transvection i j (t.val * c), ?_, ?_, ?_, ?_⟩
    · apply continuous_matrix
      intro a b
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      split <;> fun_prop
    · simp
    · simp
    · intro t
      rw [Matrix.det_transvection_of_ne _ _ h]
      exact one_ne_zero
  · rintro A B _ _ ⟨d, m, hm, hm₀, hm₁, hm'⟩ ⟨e, n, hn, hn₀, hn₁, hn'⟩
    exact ⟨fun i => d i * e i, fun t => m t * n t, hm.mul hn,
      by simp only [hm₀, hn₀, Matrix.diagonal_mul_diagonal], by simp only [hm₁, hn₁],
      fun t => by rw [Matrix.det_mul]; exact mul_ne_zero (hm' t) (hn' t)⟩

lemma det_iff (T : E →ₗ[ℝ] E) : T.det ≠ 0 ↔ Function.Injective T := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]

lemma norm_cont {X : Type} [TopologicalSpace X] {f : X → E} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous (fun x => NormedSpace.normalize (f x)) :=
  (hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul hf

def cylinder (F : I → S ≃ₜ S) (hc : Continuous fun q : I × S => F q.1 q.2) :
    (I × S) ≃ₜ (I × S) :=
  Continuous.homeoOfEquivCompactToT2
    (f := show (I × S) ≃ (I × S) from
      { toFun := fun q => (q.1, F q.1 q.2)
        invFun := fun q => (q.1, (F q.1).symm q.2)
        left_inv := fun q => Prod.ext rfl ((F q.1).symm_apply_apply q.2)
        right_inv := fun q => Prod.ext rfl ((F q.1).apply_symm_apply q.2) })
    (continuous_fst.prodMk hc)

lemma normalize_coord {w : E} (hw : w ≠ 0) (i : Fin 4) :
    (NormedSpace.normalize w) i = 0 ↔ w i = 0 := by
  rw [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul, mul_eq_zero]
  simp [hw]

/- 对角矩阵保持两个坐标圆。将整条路径左复合初始同胚的逆，
   就得到从恒等映射出发的同痕，无需指定分量的定向。 -/
lemma deform (hp : ‖p‖ < 1) (hi : Function.Injective L) :
    ∃ H : (I × S) ≃ₜ (I × S), (∀ q, (H q).1 = q.1) ∧
      (∀ x, H (0, x) = (0, x)) ∧
      ∀ (x : S) (i : Fin 4), (H (1, x)).2.val i = 0 ↔ L (x.val - p) i = 0 := by
  let M : Mat := (Matrix.toLpLin 2 2).symm L
  have hM : Matrix.toLpLin 2 2 M = L := LinearEquiv.apply_symm_apply _ _
  have hdet : M.det ≠ 0 := by
    rw [← LinearMap.det_toLpLin 2, hM, det_iff]
    exact hi
  obtain ⟨d, m, hc, h₀, h₁, hd⟩ := mat_path M hdet
  let T (t : I) : E →ₗ[ℝ] E := Matrix.toLpLin 2 2 (m t)
  have ht (t : I) : Function.Injective (T t) := by
    unfold T; rw [← det_iff, LinearMap.det_toLpLin]
    exact hd t
  have hh (t : I) : ‖t.val • p‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hp
  let F (t : I) : S ≃ₜ S := radialHomeo (hh t) (ht t)
  have hfc : Continuous (fun q : I × S => F q.1 q.2) := by
    have hvec : Continuous fun q : I × S => T q.1 (q.2.val - q.1.val • p) := by
      simp only [T, Matrix.toLpLin_apply]
      apply (PiLp.continuous_toLp 2 _).comp
      apply (hc.comp continuous_fst).matrix_mulVec
      exact (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
    exact (norm_cont hvec fun q => nz (hh q.1) (ht q.1) q.2).subtype_mk _
  have hcoord (t : I) (x : S) (i : Fin 4) :
      (F t x).val i = 0 ↔ T t (x.val - t.val • p) i = 0 :=
    normalize_coord (nz (hh t) (ht t) x) i
  have hbase (x : S) (i : Fin 4) : (F 0 x).val i = 0 ↔ x.val i = 0 := by
    have hn := hd 0
    rw [h₀, Matrix.det_diagonal] at hn
    have hdi := Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
    simp only [hcoord, T, h₀, Matrix.toLpLin_apply]
    change (Matrix.diagonal d).mulVec (WithLp.ofLp (x.val - (0 : ℝ) • p)) i = 0 ↔ _
    rw [zero_smul, sub_zero, Matrix.mulVec_diagonal, mul_eq_zero]
    simp [hdi]
  refine ⟨(cylinder F hfc).trans ((Homeomorph.refl I).prodCongr (F 0).symm),
    fun _ => rfl, fun x => Prod.ext rfl ((F 0).symm_apply_apply x), ?_⟩
  intro x i
  change ((F 0).symm (F 1 x)).val i = 0 ↔ _
  rw [← hbase, Homeomorph.apply_symm_apply, hcoord]
  simp only [T, h₁, hM]
  change L (x.val - (1 : ℝ) • p) i = 0 ↔ _
  rw [one_smul]

variable (A B : Round)

def joint : E →ₗ[ℝ] E where
  toFun v := WithLp.toLp 2 ![⟪A.row₁ N, v⟫, ⟪A.row₂ N, v⟫, ⟪B.row₁ N, v⟫, ⟪B.row₂ N, v⟫]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [inner_add_right]
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [real_inner_smul_right]

lemma joint_left (ha : A.equations N p) (x : E) :
    A.equations N x ↔ joint N A B (x - p) 0 = 0 ∧ joint N A B (x - p) 1 = 0 := by
  change _ ↔ ⟪A.row₁ N, x - p⟫ = 0 ∧ ⟪A.row₂ N, x - p⟫ = 0
  rw [inner_sub_right, inner_sub_right, ha.1, ha.2, sub_eq_zero, sub_eq_zero]
  rfl

lemma joint_right (hb : B.equations N p) (x : E) :
    B.equations N x ↔ joint N A B (x - p) 2 = 0 ∧ joint N A B (x - p) 3 = 0 := by
  change _ ↔ ⟪B.row₁ N, x - p⟫ = 0 ∧ ⟪B.row₂ N, x - p⟫ = 0
  rw [inner_sub_right, inner_sub_right, hb.1, hb.2, sub_eq_zero, sub_eq_zero]
  rfl

lemma hopf_of_test (h : Disjoint A.points B.points) (hyes : ballTest N A B) :
    Hopf (A.linkComponent N) (B.linkComponent N) := by
  obtain ⟨p, hp, ha, hb⟩ := hyes
  have hi : Function.Injective (joint N A B) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    obtain ⟨r, _, he⟩ := ray hp hn
    let x : S := ⟨_, mem_sphere_zero_iff_norm.mpr he⟩
    have hz : joint N A B (x.val - p) = 0 := by
      change joint N A B (p + r • v - p) = 0
      rw [add_sub_cancel_left, map_smul, hv, smul_zero]
    refine Set.disjoint_left.mp (separate_components N h) (show x ∈ A.linkComponent N from ?_) ?_
    · rw [mem_component, joint_left N A B ha, hz]
      exact ⟨rfl,rfl⟩
    · rw [mem_component, joint_right N A B hb, hz]
      exact ⟨rfl,rfl⟩
  obtain ⟨H, ht, h₀, h₁⟩ := deform hp hi
  refine ⟨H, ht, h₀, ?_, ?_⟩
  · intro x
    change _ ↔ (H (1, x)).2.val 0 = 0 ∧ (H (1, x)).2.val 1 = 0
    rw [mem_component, joint_left N A B ha, h₁, h₁]
  · intro x
    change _ ↔ (H (1, x)).2.val 2 = 0 ∧ (H (1, x)).2.val 3 = 0
    rw [mem_component, joint_right N A B hb, h₁, h₁]

/- 不存在共同内点时，两个闭圆盘可以严格分离。 -/
def disk : Set E := closedBall (0 : E) 1 ∩ {x | C.equations N x}

lemma disk_convex : Convex ℝ (disk N C) := by
  apply (convex_closedBall (0 : E) 1).inter
  intro x hx y hy a b _ _ hab
  change C.equations N x at hx
  change C.equations N y at hy
  change C.equations N _
  simp only [Round.equations, inner_add_right, real_inner_smul_right, hx.1, hx.2, hy.1, hy.2,
    ← add_mul, hab, one_mul, and_self]

lemma disk_compact : IsCompact (disk N C) := by
  apply (isCompact_closedBall (0 : E) 1).inter_right
  exact (isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

lemma disk_boundary {x : S} (hx : x ∈ C.linkComponent N) : x.val ∈ disk N C :=
  ⟨sphere_subset_closedBall x.property, (mem_component N C x).mp hx⟩

lemma disk_inner : ∃ x ∈ ball (0 : E) 1, x ∈ disk N C := by
  obtain ⟨x,hx,he⟩ := inside N C
  have hm : x ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr hx
  exact ⟨x, hm, ball_subset_closedBall hm, he⟩

lemma split_of_not_test (h : Disjoint A.points B.points) (hno : ¬ballTest N A B) :
    Split (A.linkComponent N) (B.linkComponent N) := by
  have hd : Disjoint (disk N A) (disk N B) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hx,ha⟩ ⟨_,hb⟩
    rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hlt | he
    · exact hno ⟨x, hlt, ha, hb⟩
    · let y : S := ⟨x, mem_sphere_zero_iff_norm.mpr he⟩
      exact Set.disjoint_left.mp (separate_components N h) ((mem_component N A y).mpr ha)
        ((mem_component N B y).mpr hb)
  obtain ⟨f,u,v,hl,hu,hr⟩ := geometric_hahn_banach_compact_closed
    (disk_convex N A) (disk_compact N A) (disk_convex N B) (disk_compact N B).isClosed hd
  obtain ⟨a,ha,ha'⟩ := disk_inner N A
  obtain ⟨b,hb,hb'⟩ := disk_inner N B
  have hua := hl a ha'
  have hub := hu.trans (hr b hb')
  obtain ⟨p,hp,he⟩ := isPreconnected_ball.intermediate_value ha hb f.continuous.continuousOn
    (show u ∈ Set.Icc (f a) (f b) from ⟨hua.le, hub.le⟩)
  have hp' := mem_ball_zero_iff.mp hp
  let g := radialHomeo hp' (L := LinearMap.id) (fun _ _ e => e)
  have hg (x : S) : f (g x : E) = ‖x.val - p‖⁻¹ * (f x.val - u) := by
    change f (‖x.val - p‖⁻¹ • (x.val - p)) = _
    rw [map_smul, map_sub, he, smul_eq_mul]
  refine ⟨g, f, ?_, ?_, ?_⟩
  · intro hf
    rw [hf] at hua hub
    exact (lt_asymm hua hub)
  · intro x hx
    rw [hg]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (off hp' x)))
      (sub_neg.mpr (hl _ (disk_boundary N A hx)))
  · intro y hy
    rw [hg]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (off hp' y)))
      (sub_pos.mpr (hu.trans (hr _ (disk_boundary N B hy))))

/- 如果圆上的恒等映射可缩，就可沿指数覆盖将其提升至实直线。
   把提升与指数映射复合，所得函数的周期性和提升唯一性矛盾。 -/
lemma no_shrink (G : C(I × Circle, Circle)) (h₀ : ∀ z, G (0, z) = G (0, 1))
    (h₁ : ∀ z, G (1, z) = z) : False := by
  obtain ⟨r, hr⟩ := Circle.exp_surjective (G (0, 1))
  let b := ContinuousMap.const Circle r
  have hz (z : Circle) : G (0, z) = Circle.exp (b z) := (h₀ z).trans hr.symm
  let W := Circle.isCoveringMap_exp.liftHomotopy G b hz
  let f (t : ℝ) := W (1, Circle.exp t)
  have hf : Continuous f :=
    W.continuous.comp (continuous_const.prodMk Circle.exp.continuous)
  have he : Circle.exp ∘ f = Circle.exp ∘ (id : ℝ → ℝ) := by
    funext t
    exact (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G b hz)
      (1, Circle.exp t)).trans (h₁ _)
  have hfix : f (f 0) = f 0 := by
    have h : Circle.exp (f 0) = Circle.exp 0 := congrFun he 0
    change W (1, Circle.exp (f 0)) = W (1, Circle.exp 0)
    rw [h]
  have hi := Circle.isCoveringMap_exp.eq_of_comp_eq hf continuous_id he (f 0) hfix
  have hper : f (2 * Real.pi) = f 0 := by
    unfold f
    rw [Circle.exp_two_pi, Circle.exp_zero]
  rw [hi, id_eq, id_eq] at hper
  exact (by positivity : 0 < 2 * Real.pi).ne' hper

def inc (z : Circle) : E :=
  WithLp.toLp 2 ![0, 0, (z : ℂ).re, (z : ℂ).im]

def coords (v : E) : ℂ := Complex.equivRealProdCLM.symm (v 2, v 3)

lemma coords_inc (z : Circle) : coords (inc z) = (z : ℂ) :=
  Complex.equivRealProdCLM.symm_apply_apply _

lemma coords_cont : Continuous coords :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 _ 2).prodMk (PiLp.continuous_apply 2 _ 3))

lemma coords_zero (x : S) : coords x.val = 0 ↔ x ∈ second := by
  rw [coords, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective]
  exact Prod.mk_eq_zero

lemma inc_nz (z : Circle) : inc z ≠ 0 := by
  intro h
  apply Circle.coe_ne_zero z
  rw [← coords_inc, h]
  exact map_zero Complex.equivRealProdCLM.symm

def loopS (z : Circle) : S :=
  ⟨NormedSpace.normalize (inc z), mem_sphere_zero_iff_norm.mpr (norm_normalize (inc_nz z))⟩

lemma loop_cont : Continuous loopS := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hi : Continuous inc := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_re.comp hc
    · exact Complex.continuous_im.comp hc
  exact (norm_cont hi inc_nz).subtype_mk _

lemma loop_mem (z : Circle) : loopS z ∈ first :=
  ⟨(normalize_coord (inc_nz z) 0).mpr rfl, (normalize_coord (inc_nz z) 1).mpr rfl⟩

lemma loop_id (z : Circle) :
    NormedSpace.normalize (coords (loopS z).val) = (z : ℂ) := by
  have he (r : ℝ) (v : E) : coords (r • v) = r • coords v := by
    unfold coords
    rw [PiLp.smul_apply, PiLp.smul_apply, ← Prod.smul_mk, map_smul]
  change NormedSpace.normalize (coords (‖inc z‖⁻¹ • inc z)) = _
  rw [he, coords_inc, normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (inc_nz z))),
    normalize_eq_self_of_norm_eq_one (Circle.norm_coe z)]

/- 若两个标准坐标圆可分开，在负半球内收缩第一个圆，再投影到
   最后两个实坐标并归一化，就得到 S¹ 上不可能存在的收缩。 -/
lemma standard_not_split : ¬ Split first second := by
  rintro ⟨g,f,_,ha,hb⟩
  let u (z : Circle) := (g (loopS z)).val
  have hu (z : Circle) : f (u z) < 0 := ha _ (loop_mem z)
  have huc : Continuous u := continuous_subtype_val.comp (g.continuous.comp loop_cont)
  let v (q : I × Circle) : E := (1 - q.1.val) • u 1 + q.1.val • u q.2
  have hvc : Continuous v := by
    unfold v
    fun_prop
  have hneg (q : I × Circle) : f (v q) < 0 := by
    exact (convex_halfSpace_lt f.toLinearMap.isLinear 0) (hu 1) (hu q.2)
      (sub_nonneg.mpr q.1.property.2) q.1.property.1 (sub_add_cancel _ _)
  have hv (q : I × Circle) : v q ≠ 0 := by
    intro h
    have hn := hneg q
    rw [h, map_zero] at hn
    exact lt_irrefl _ hn
  let w (q : I × Circle) : S :=
    ⟨NormedSpace.normalize (v q), mem_sphere_zero_iff_norm.mpr (norm_normalize (hv q))⟩
  have hwc : Continuous w := (norm_cont hvc hv).subtype_mk _
  let a (q : I × Circle) := coords (g.symm (w q)).val
  have hac : Continuous a :=
    coords_cont.comp (continuous_subtype_val.comp (g.symm.continuous.comp hwc))
  have han (q : I × Circle) : a q ≠ 0 := by
    intro hz
    have hpos := hb _ ((coords_zero (g.symm (w q))).mp hz)
    rw [Homeomorph.apply_symm_apply] at hpos
    change 0 < f (‖v q‖⁻¹ • v q) at hpos
    rw [map_smul, smul_eq_mul] at hpos
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (hv q))) (hneg q)).not_gt hpos
  let G : C(I × Circle, Circle) :=
    ⟨fun q => ⟨NormedSpace.normalize (a q), mem_sphere_zero_iff_norm.mpr
        (norm_normalize (han q))⟩,
      ((hac.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (han q))).smul hac).subtype_mk _⟩
  apply no_shrink G
  · intro z
    have he : w (0,z) = w (0,1) := by
      apply Subtype.ext
      change NormedSpace.normalize (v _) = NormedSpace.normalize (v _)
      simp [v]
    apply Circle.ext
    change NormedSpace.normalize (a _) = NormedSpace.normalize (a _)
    unfold a
    rw [he]
  · intro z
    have he : w (1,z) = g (loopS z) := by
      apply Subtype.ext
      change NormedSpace.normalize (v _) = _
      have hv1 : v (1,z) = u z := by simp [v]
      rw [hv1]
      exact normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)
    apply Circle.ext
    change NormedSpace.normalize (a _) = _
    unfold a
    rw [he, Homeomorph.symm_apply_apply, loop_id]

lemma hopf_not_split {U V : Set S} (h : Hopf U V) : ¬ Split U V := by
  obtain ⟨H, ht, _, hu, hv⟩ := h
  have he (x : S) : H (1, (H.symm (1, x)).2) = (1, x) := by
    have hh := ht (H.symm (1, x))
    rw [Homeomorph.apply_symm_apply] at hh
    have hp : ((1 : I), (H.symm (1, x)).2) = H.symm (1, x) := Prod.ext hh rfl
    rw [hp, Homeomorph.apply_symm_apply]
  let e : S ≃ S :=
    { toFun := fun x => (H.symm (1,x)).2
      invFun := fun x => (H (1,x)).2
      left_inv := fun x => congrArg Prod.snd (he x)
      right_inv := fun x => by
        have hp : ((1 : I), (H (1,x)).2) = H (1,x) := Prod.ext (ht (1,x)).symm rfl
        change (H.symm (1, (H (1,x)).2)).2 = x
        rw [hp, Homeomorph.symm_apply_apply] }
  let k : S ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuous_snd.comp (H.symm.continuous.comp (continuous_const.prodMk continuous_id)))
  rintro ⟨g, f, hf, hU, hV⟩
  refine standard_not_split ⟨k.trans g, f, hf, ?_, ?_⟩
  · intro x hx
    apply hU
    apply (hu _).mpr
    change (H (1, (H.symm (1,x)).2)).2 ∈ first
    rw [he]
    exact hx
  · intro x hx
    apply hV
    apply (hv _).mpr
    change (H (1, (H.symm (1,x)).2)).2 ∈ second
    rw [he]
    exact hx

end CircleLink

open CircleLink

theorem OMA.solution : type_of% @OMA.S_mo_202487_c2.main := by
  intro A B h N
  have yes := hopf_of_test N A B h
  have no := split_of_not_test N A B h
  have iff' : ballTest N A B ↔ ¬ Split (A.linkComponent N) (B.linkComponent N) :=
    ⟨fun ht => hopf_not_split (yes ht), fun hn => Classical.byContradiction fun ht => hn (no ht)⟩
  rw [powers N A B]
  exact ⟨iff', yes, fun hh => iff'.mpr (hopf_not_split hh)⟩

