import OMAStatements.S_mo_143083_c2
open OMA.S_mo_143083_c2
open scoped Manifold ContDiff Quaternion
open Bundle
namespace OMA.S_mo_143083_c2
noncomputable section

private def left (a : Torus) : Diffeomorph model model Torus Torus ∞ :=
  ⟨Equiv.mulLeft a, contMDiff_mul_left, contMDiff_mul_left⟩

set_option maxHeartbeats 800000 in
private def framing : Framing := by
  refine ⟨fun x => mfderiv model model (fun y : Torus => x * y) 1, ?_, ?_⟩
  · intro x
    exact ((left x).mfderivToContinuousLinearEquiv (by simp) 1).bijective
  · intro x
    have h : ContMDiffAt (model.prod model) model ∞
        (Function.uncurry (fun x y : Torus => x * y)) (x, 1) :=
      (contMDiff_mul model ∞).contMDiffAt
    have hg : ContMDiffAt model model ∞ (fun _ : Torus => (1 : Torus)) x :=
      contMDiffAt_const
    have hd := ContMDiffAt.mfderiv (fun a b : Torus => a * b)
      (fun _ : Torus => (1 : Torus)) h hg (by simp)
    simp only [mul_one] at hd
    exact hd

/- 四元数表示的核。与 i、j 都交换的四元数为实数。 -/

private abbrev Sp := ↥(Metric.sphere (0 : ℍ) 1)

set_option maxHeartbeats 800000 in
private theorem central (u : Sp) (h : ∀ q : ℍ, (u : ℍ) * q = q * (u : ℍ)) :
    u = 1 ∨ u = -1 := by
  have eqK (q : ℍ) := (Quaternion.imK_mul (u : ℍ) q).symm.trans
    ((congrArg (fun v : ℍ => v.imK) (h q)).trans (Quaternion.imK_mul q (u : ℍ)))
  have eqJ (q : ℍ) := (Quaternion.imJ_mul (u : ℍ) q).symm.trans
    ((congrArg (fun v : ℍ => v.imJ) (h q)).trans (Quaternion.imJ_mul q (u : ℍ)))
  have hiK := eqK ⟨0, 1, 0, 0⟩
  have hiJ := eqJ ⟨0, 1, 0, 0⟩
  have hjK := eqK ⟨0, 0, 1, 0⟩
  simp at hiK hiJ hjK
  have hz : (u : ℍ) = (((u : ℍ).re : ℝ) : ℍ) := by
    apply Quaternion.ext
    · rfl
    · change (u : ℍ).imI = 0
      linarith
    · change (u : ℍ).imJ = 0
      linarith
    · change (u : ℍ).imK = 0
      linarith
  have hn : ‖(u : ℍ)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using u.property
  rw [hz, Quaternion.norm_coe, Real.norm_eq_abs] at hn
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with h1 | h1
  · left
    apply Subtype.ext
    rw [hz, h1]
    simp
  · right
    apply Subtype.ext
    rw [hz, h1]
    simp

private theorem rotate_mul (g h : Spin4) (q : ℍ) :
    rotate (g * h) q = rotate g (rotate h q) := by
  simp [rotate, mul_assoc]

private theorem rotate_one (q : ℍ) : rotate 1 q = q := by simp [rotate]

private theorem kernel (g : Spin4) (h : ∀ q, rotate g q = q) :
    g = 1 ∨ g = -1 := by
  obtain ⟨a, b⟩ := g
  have he (q : ℍ) : (a : ℍ) * q = q * (b : ℍ) :=
    (mul_inv_eq_iff_eq_mul₀ (ne_zero_of_mem_unit_sphere b)).mp (h q)
  have h₁ : a = b := Subtype.ext (by simpa using he 1)
  subst b
  rcases central a he with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sign_mul (g : Spin4) : (-1 : Spin4) * g = -g := by
  apply Prod.ext
  · exact Subtype.ext (neg_one_mul (g.1 : ℍ))
  · exact Subtype.ext (neg_one_mul (g.2 : ℍ))

private theorem rotate_eq (g h : Spin4) : rotate h = rotate g ↔ h = g ∨ h = -g := by
  constructor
  · intro hh
    have hc (q : ℍ) : rotate (h * g⁻¹) q = q := by
      rw [rotate_mul, hh, ← rotate_mul, mul_inv_cancel, rotate_one]
    rcases kernel _ hc with he | he
    · exact Or.inl (mul_inv_eq_one.mp he)
    · right
      rw [mul_inv_eq_iff_eq_mul, sign_mul] at he
      exact he
  · rintro (rfl | rfl)
    · rfl
    · funext q
      simp [rotate]

private def identify : Identification := by
  have h : Module.finrank ℝ ℍ = Module.finrank ℝ Four := by
    simp [Four, Line, Module.finrank_prod, Quaternion.finrank_eq_four]
  exact (LinearEquiv.ofFinrankEq ℍ Four h).toContinuousLinearEquiv

private def flipSign : Torus × Spin4 := (1, -1)

private theorem flip_mul (x : Torus) (g : Spin4) : flipSign * (x, g) = (x, -g) :=
  Prod.ext (one_mul x) (sign_mul g)

private theorem flip_sq : flipSign * flipSign = 1 :=
  (flip_mul 1 (-1)).trans (Prod.ext rfl (neg_neg (1 : Spin4)))

private def deck : Subgroup (Torus × Spin4) where
  carrier := {z | z = 1 ∨ z = flipSign}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [flip_sq]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right flip_sq)

set_option maxHeartbeats 800000 in
private theorem spin_cover : IsCoveringMap spinProjection := by
  have hq : Topology.IsQuotientMap spinProjection := by
    apply Topology.IsQuotientMap.of_surjective_continuous
    · rintro ⟨x, R, g, rfl⟩
      exact ⟨(x, g), rfl⟩
    · apply Continuous.prodMk continuous_fst
      apply Continuous.subtype_mk
      apply continuous_pi
      intro q
      change Continuous (fun z : Torus × Spin4 =>
        (z.2.1 : ℍ) * q * ((z.2.2⁻¹ : Sp) : ℍ))
      exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul continuous_const).mul
        (continuous_subtype_val.comp ((continuous_snd.comp continuous_snd).inv))
  have hd : IsDiscrete (deck : Set (Torus × Spin4)) :=
    (Set.finite_singleton flipSign |>.insert (1 : Torus × Spin4)).isDiscrete
  refine (hq.isQuotientCoveringMap_of_subgroup deck hd ?_).isCoveringMap
  rintro ⟨x, g⟩ ⟨y, h⟩
  rw [eq_comm]
  change (y, (⟨rotate h, h, rfl⟩ : Rotation4)) = (x, ⟨rotate g, g, rfl⟩) ↔
    (y, h) * (x, g)⁻¹ = 1 ∨ (y, h) * (x, g)⁻¹ = flipSign
  rw [Prod.mk.injEq, Subtype.ext_iff, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  change (y = x ∧ rotate h = rotate g) ↔ _
  have pair_eq (t : Spin4) : (y, h) = (x, t) ↔ y = x ∧ h = t :=
    ⟨fun p => ⟨congrArg Prod.fst p, congrArg Prod.snd p⟩, fun p => Prod.ext p.1 p.2⟩
  rw [rotate_eq, flip_mul, pair_eq g, pair_eq (-g), and_or_left]

private theorem spin : HasFramedSpin := by
  refine ⟨spin_cover, framing, identify, fun x g => ⟨?_, ?_, ?_⟩⟩
  · intro h
    have he : (g.1 : ℍ) = -(g.1 : ℍ) :=
      congrArg (fun t : Spin4 => (t.1 : ℍ)) h
    have hz : (2 : ℝ) • (g.1 : ℍ) = 0 := by
      rw [two_smul, ← sub_neg_eq_add]
      exact sub_eq_zero.mpr he
    exact (smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_zero_of_mem_unit_sphere g.1)) hz
  · intro h
    rw [← rotate_eq]
    constructor
    · intro he
      funext q
      exact identify.injective ((framing.bijective x).1 (congrFun he q))
    · intro he
      funext q
      exact congrArg (fun v => framing.map x (identify v)) (congrFun he q)
  · intro h q
    exact congrArg (fun v => framing.map x (identify v)) (rotate_mul g h q)

/- 沿每个圆周坐标提升奇异单形。换提升只改变一个整数常数。 -/

private abbrev U := AddCircle (1 : ℝ)
private abbrev Axis := Fin 4
private def circ : U ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

private def coord (r : Axis) : C(Torus, U) :=
  ⟨fun z => circ.symm (![z.1.1, z.1.2, z.2.1, z.2.2] r), by
    fin_cases r <;> simp <;> fun_prop⟩

private def compCoord {n : ℕ} (s : Sing n) (r : Axis) : C(Δ n, U) := (coord r).comp s

private theorem lifts {n : ℕ} (g : C(Δ n, U)) :
    ∃ L : C(Δ n, ℝ), ∀ t, (L t : U) = g t := by
  let : ContractibleSpace (Δ n) :=
    (convex_stdSimplex ℝ (V n)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  let : LocallyPathConnectedSpace (Δ n) :=
    (convex_stdSimplex ℝ (V n)).locallyPathConnectedSpace
  let v : Δ n := stdSimplex.vertex 0
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (x : U) = g v := QuotientAddGroup.mk_surjective _
  obtain ⟨L, hL, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    g v x hx
  exact ⟨L, fun t => congrFun hL.2 t⟩

private def ht {n : ℕ} (g : C(Δ n, U)) (i : V n) : ℤ :=
  ⌊(lifts g).choose (stdSimplex.vertex i)⌋

private def edge {n : ℕ} (g : C(Δ n, U)) (i j : V n) : ℤ := ht g j - ht g i

private theorem edge_compute {n : ℕ} (g : C(Δ n, U)) (L : C(Δ n, ℝ))
    (h : ∀ t, (L t : U) = g t) (i j : V n) :
    edge g i j = ⌊L (stdSimplex.vertex j)⌋ - ⌊L (stdSimplex.vertex i)⌋ := by
  let D := (lifts g).choose - L
  have hd : ∀ t, (D t : U) = 0 := by
    intro t
    change (((lifts g).choose t - L t : ℝ) : U) = 0
    rw [AddCircle.coe_sub, (lifts g).choose_spec, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hd (stdSimplex.vertex i))
  rw [zsmul_eq_mul, mul_one] at hk
  have hh (t : Δ n) : (lifts g).choose t = L t + (k : ℝ) := by
    have hD := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp D.continuous
      (fun a b => (hd a).trans (hd b).symm) t (stdSimplex.vertex i)
    rw [← hk] at hD
    exact (sub_eq_iff_eq_add'.mp hD)
  simp only [edge, ht, hh, Int.floor_add_intCast]
  omega

private theorem edge_reindex {m n : ℕ} (f : V m →o V n) (s : Sing n) (r : Axis)
    (i j : V m) : edge (compCoord (reindex f s) r) i j =
      edge (compCoord s r) (f i) (f j) := by
  let L := (lifts (compCoord s r)).choose
  let L' : C(Δ m, ℝ) := L.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩
  have h (t : Δ m) : (L' t : U) = compCoord (reindex f s) r t :=
    (lifts (compCoord s r)).choose_spec (stdSimplex.map f t)
  rw [edge_compute _ L' h]
  simp only [L', ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  rfl

/- 两个整系数二余循环分别为第 1、2 坐标和第 3、4 坐标的一余循环的杯积。 -/

private def pairVal {n : ℕ} (s : Sing n) (i j k : V n) : ℤ × ℤ :=
  if i ≤ j ∧ j ≤ k then
    (edge (compCoord s 0) i j * edge (compCoord s 1) j k,
     edge (compCoord s 2) i j * edge (compCoord s 3) j k)
  else 0

private def pairSimplex {n : ℕ} (s : Sing n) : K n where
  val := pairVal s
  norm i j k h := by
    unfold pairVal
    split
    · rename_i hle
      have : i = j ∨ j = k := by
        by_contra! ne
        exact h ⟨lt_of_le_of_ne hle.1 ne.1, lt_of_le_of_ne hle.2 ne.2⟩
      rcases this with rfl | rfl <;> simp [edge]
    · rfl
  cocycle i j k l hij hjk hkl := by
    simp only [pairVal, if_pos, hij, hjk, hkl, hij.trans hjk, hjk.trans hkl,
      and_self, edge]
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero,
      Prod.snd_sub, Prod.snd_add, Prod.snd_zero] <;> ring

private def classify : ClassifyingMap where
  app _ s := pairSimplex s
  natural f s i j k := by
    by_cases h : i ≤ j ∧ j ≤ k
    · have h' := And.intro (f.monotone h.1) (f.monotone h.2)
      simp only [pairSimplex, pairVal, if_pos h, if_pos h', edge_reindex]
    · rw [(pairSimplex _).norm i j k (fun a => h ⟨a.1.le, a.2.le⟩),
        (pairSimplex _).norm (f i) (f j) (f k) (fun a =>
          h ⟨le_of_not_gt (fun t => a.1.not_ge (f.monotone t.le)),
            le_of_not_gt (fun t => a.2.not_ge (f.monotone t.le))⟩)]

/- K(ℤ²,2) 上两个万有二余循环的 Alexander–Whitney 杯积。 -/

private def mixedZ (x : K 4) : ℤ := (x.val 0 1 2).1 * (x.val 2 3 4).2
private def mixed (x : K 4) : ℝ := (mixedZ x : ℝ)

private theorem mixed_closed : Closed4 mixed := by
  intro x
  have a := congrArg Prod.fst (x.cocycle 0 1 2 3 (by decide) (by decide) (by decide))
  have b := congrArg Prod.snd (x.cocycle 2 3 4 5 (by decide) (by decide) (by decide))
  simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero,
    Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at a b
  unfold mixed
  norm_cast
  change (x.val 1 2 3).1 * (x.val 3 4 5).2 - (x.val 0 2 3).1 * (x.val 3 4 5).2 +
    (x.val 0 1 3).1 * (x.val 3 4 5).2 - (x.val 0 1 2).1 * (x.val 2 4 5).2 +
    (x.val 0 1 2).1 * (x.val 2 3 5).2 - (x.val 0 1 2).1 * (x.val 2 3 4).2 = 0
  linear_combination (x.val 3 4 5).2 * a + (x.val 0 1 2).1 * b

private theorem mixed_mod_one : SameMod 1 (@kFace 3) mixed (fun _ => 0) := by
  refine ⟨fun _ => 0, fun x => ?_⟩
  simp only [sub_zero, add_zero, mixed, AddCircle.coe_eq_zero_iff]
  exact ⟨mixedZ x, by simp⟩

/- 自然性直接给出拉回与面算子交换，从而保持余循环及余边界。 -/
private theorem face_natural (f : ClassifyingMap) {n : ℕ} (r : V (n + 1)) (s : Sing (n + 1)) :
    f.app n (reindex (skipVertex r) s) = kFace r (f.app (n + 1) s) := by
  have hv : (f.app n (reindex (skipVertex r) s)).val =
      (kFace r (f.app (n + 1) s)).val :=
    funext fun i => funext fun j => funext fun k => f.natural (skipVertex r) s i j k
  suffices ∀ x y : K n, x.val = y.val → x = y from this _ _ hv
  rintro ⟨a, _, _⟩ ⟨b, _, _⟩ h
  cases h
  rfl

private theorem pull_closed (f : ClassifyingMap) {u : K 4 → ℝ} (hu : Closed4 u) :
    SingularClosed4 (pull f u) := by
  intro x
  simp only [sFace, pull, Function.comp_apply, face_natural]
  exact hu (f.app 5 x)

private theorem pull_same (f : ClassifyingMap) {u v : K 4 → ℝ} {p : ℝ}
    (h : SameMod p (@kFace 3) u v) : SameMod p (@sFace 3) (pull f u) (pull f v) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b ∘ f.app 3, fun x => ?_⟩
  simp only [sFace, pull, Function.comp_apply, face_natural]
  exact hb (f.app 4 x)

/- 在 ℝ⁴ 中作顶点为格点的仿射单形，再投影到四维环面。 -/

private abbrev Lattice := Axis → ℤ

private def affine {n : ℕ} (w : V n → Lattice) (r : Axis) : C(Δ n, ℝ) :=
  ⟨fun t => ∑ i, t.val i * (w i r : ℝ), by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

private def simplex {n : ℕ} (w : V n → Lattice) : Sing n :=
  ⟨fun t => ((circ ↑(affine w 0 t), circ ↑(affine w 1 t)),
             (circ ↑(affine w 2 t), circ ↑(affine w 3 t))), by
    have h : Continuous ((↑) : ℝ → U) := (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous
    fun_prop⟩

private theorem simplex_coord {n : ℕ} (w : V n → Lattice) (r : Axis) (t : Δ n) :
    (affine w r t : U) = compCoord (simplex w) r t := by
  fin_cases r <;> simp [compCoord, simplex, coord]

private theorem affine_vertex {n : ℕ} (w : V n → Lattice) (r : Axis) (i : V n) :
    affine w r (stdSimplex.vertex i) = (w i r : ℝ) := by
  simp [affine, Pi.single_apply]

private theorem simplex_edge {n : ℕ} (w : V n → Lattice) (r : Axis) (i j : V n) :
    edge (compCoord (simplex w) r) i j = w j r - w i r := by
  rw [edge_compute _ _ (simplex_coord w r)]
  simp [affine_vertex]

private theorem affine_map {m n : ℕ} (w : V n → Lattice) (f : V m →o V n)
    (t : Δ m) (r : Axis) :
    affine w r (stdSimplex.map f t) = affine (w ∘ f) r t := by
  change (∑ j, FunOnFinite.linearMap ℝ ℝ f t.val j * (w j r : ℝ)) =
    ∑ i, t.val i * (w (f i) r : ℝ)
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => t.val i * (w (f i) r : ℝ))]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i hi => ?_))
  rw [(Finset.mem_filter.mp hi).2]

private theorem simplex_map {m n : ℕ} (w : V n → Lattice) (f : V m →o V n) :
    reindex f (simplex w) = simplex (w ∘ f) := by
  apply ContinuousMap.ext
  intro t
  simp only [reindex, simplex, ContinuousMap.comp_apply, ContinuousMap.coe_mk, affine_map]

private theorem affine_shift {n : ℕ} (w : V n → Lattice) (a : Lattice) (r : Axis) (t : Δ n) :
    (affine (fun i => a + w i) r t : U) = (affine w r t : U) := by
  have hz : ((a r : ℝ) : U) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨a r, by simp⟩
  simp only [affine, ContinuousMap.coe_mk, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, t.property.2, one_mul, AddCircle.coe_add, hz,
    zero_add]

private theorem simplex_shift {n : ℕ} (w : V n → Lattice) (a : Lattice) :
    simplex (fun i => a + w i) = simplex w := by
  apply ContinuousMap.ext
  intro t
  simp only [simplex, ContinuousMap.coe_mk, affine_shift]

/- 用逐段位移给投影后的单形编号，首面利用整格平移不变性。 -/

private def bar3 (a b c : Lattice) : Sing 3 :=
  simplex ![0, a, a + b, a + b + c]

private def bar4 (a b c d : Lattice) : Sing 4 :=
  simplex ![0, a, a + b, a + b + c, a + b + c + d]

set_option maxHeartbeats 800000 in
private theorem faces (a b c d : Lattice) :
    sFace 0 (bar4 a b c d) = bar3 b c d ∧
    sFace 1 (bar4 a b c d) = bar3 (a + b) c d ∧
    sFace 2 (bar4 a b c d) = bar3 a (b + c) d ∧
    sFace 3 (bar4 a b c d) = bar3 a b (c + d) ∧
    sFace 4 (bar4 a b c d) = bar3 a b c := by
  simp only [sFace, bar4, bar3, simplex_map]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← simplex_shift ![0, b, b + c, b + c + d] a]
    congr 1
    funext i
    fin_cases i <;> simp [skipVertex, Fin.succAbove, add_assoc]
  · rfl
  · simp only [← add_assoc]
    rfl
  · simp only [← add_assoc]
    rfl
  · rfl

private theorem period_bar4 (a b c d : Lattice) :
    pull classify mixed (bar4 a b c d) = ((a 0 * b 1 * (c 2 * d 3) : ℤ) : ℝ) := by
  simp [pull, mixed, mixedZ, classify, pairSimplex, pairVal, bar4, simplex_edge]

/- 对四维立方体的 24 个有向单形作交错求和。按前三个方向依次插入，
每一步把余边界降一次。这样不必分别列出 120 个面。 -/

private abbrev P := AddCircle (2 : ℝ)
private abbrev C₁ := Lattice → P
private abbrev C₂ := Lattice → C₁
private abbrev C₃ := Lattice → C₂
private abbrev C₄ := Lattice → C₃

private def δ₃ (B : C₃) (a b c d : Lattice) : P :=
  B b c d - B (a + b) c d + B a (b + c) d - B a b (c + d) + B a b c

private def δ₂ (B : C₂) (a b c : Lattice) : P :=
  B b c - B (a + b) c + B a (b + c) - B a b

private def δ₁ (B : C₁) (a b : Lattice) : P :=
  B b - B (a + b) + B a

private def ins₄ (a : Lattice) (B : C₄) (b c d : Lattice) : P :=
  B a b c d - B b a c d + B b c a d - B b c d a

private def ins₃ (a : Lattice) (B : C₃) (b c : Lattice) : P :=
  B a b c - B b a c + B b c a

private def ins₂ (a : Lattice) (B : C₂) (b : Lattice) : P :=
  B a b - B b a

set_option maxHeartbeats 800000 in
private theorem lower₃ (a : Lattice) (B : C₃) :
    ins₄ a (δ₃ B) = -δ₂ (ins₃ a B) := by
  funext b c d
  simp only [ins₄, δ₃, δ₂, ins₃, Pi.neg_apply, add_comm b a, add_comm c a, add_comm d a]
  abel

private theorem lower₂ (a : Lattice) (B : C₂) :
    ins₃ a (-(δ₂ B)) = δ₁ (ins₂ a B) := by
  funext b c
  simp only [ins₃, δ₂, δ₁, ins₂, Pi.neg_apply, add_comm b a, add_comm c a]
  abel

private theorem lower₁ (a : Lattice) (B : C₁) : ins₂ a (δ₁ B) = 0 := by
  funext b
  simp only [ins₂, δ₁, Pi.zero_apply, add_comm b a]
  abel

private def basis (r : Axis) : Lattice := Pi.single r 1

private def alternating (B : C₄) : P :=
  ins₂ (basis 2) (ins₃ (basis 1) (ins₄ (basis 0) B)) (basis 3)

private def value (a b c d : Lattice) : P :=
  (((a 0 * b 1 * (c 2 * d 3) : ℤ) : ℝ) : P)

set_option maxHeartbeats 800000 in
private theorem value_one : alternating value = ((1 : ℝ) : P) := by
  have hb : basis = ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp [alternating, ins₂, ins₃, ins₄, value, hb]

private theorem different : ¬ SameMod 2 (@sFace 3) (pull classify mixed)
    (pull classify (fun _ => 0)) := by
  rintro ⟨B, h⟩
  have he : value = δ₃ (fun a b c => B (bar3 a b c)) := by
    funext a b c d
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := faces a b c d
    have eq := h (bar4 a b c d)
    rw [period_bar4, h₀, h₁, h₂, h₃, h₄] at eq
    change (((_ - 0 : ℝ) : P)) = _ at eq
    rw [sub_zero] at eq
    exact eq
  have hz : ((1 : ℝ) : P) = 0 := by
    rw [← value_one, he, alternating, lower₃, lower₂, lower₁]
    rfl
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 : ℝ)).mp hz
  rw [zsmul_eq_mul] at hk
  have : k * 2 = (1 : ℤ) := by exact_mod_cast hk
  omega

end
end OMA.S_mo_143083_c2

theorem OMA.solution : type_of% @OMA.S_mo_143083_c2.main := by
  have hzero : Closed4 (fun _ => 0) := by
    intro x
    simp
  exact ⟨inferInstance, inferInstance, spin, classify, mixed, fun _ => 0, mixed_closed,
    hzero, mixed_mod_one, pull_closed classify mixed_closed, pull_closed classify hzero,
    pull_same classify mixed_mod_one, different⟩
