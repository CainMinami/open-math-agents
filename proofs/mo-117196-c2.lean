import OMAStatements.S_mo_117196_c2

open CategoryTheory AlgebraicTopology ComplexConjugate OMA.S_mo_117196_c2
noncomputable section
namespace PoincareProof
variable {g : ℕ} {b : Marking g}

@[simp] lemma ev_zero (z : V g) : ev 0 z = 0 := by simp [ev]
@[simp] lemma zero_ev (w : V g) : ev w 0 = 0 := by simp [ev]
lemma ev_add (u v z : V g) : ev (u + v) z = ev u z + ev v z := by
  simp [ev, add_mul, Finset.sum_add_distrib]
lemma ev_right (u z t : V g) : ev u (z + t) = ev u z + ev u t := by
  simp [ev, mul_add, Finset.sum_add_distrib]

def B (p m : E g) := ev p.2 m.1 + conj (ev m.2 p.1)
/-- Poincaré 线丛的自守因子。两个周期交换时，指数之差为 2πi 的整数倍。 -/
def U (m p : E g) := Complex.exp (Real.pi * (ev m.2 m.1 + B p m))

lemma char_eq (w l : V g) :
    character w l = Complex.exp (Real.pi * (ev w l - conj (ev w l))) := by
  unfold character
  rw [Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

lemma char_period {u l : V g} (hu : u ∈ periods b) (hl : l ∈ lattice b) :
    character u l = 1 := by
  obtain ⟨k, hk⟩ := hu l hl
  unfold character
  rw [hk, Complex.ofReal_intCast, ← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  ring

lemma char_add (u v l : V g) : character (u + v) l = character u l * character v l := by
  simp only [character, ev_add, Complex.add_im, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

lemma char_right (u l k : V g) : character u (l + k) = character u l * character u k := by
  simp only [character, ev_right, Complex.add_im, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

lemma char_point {u v l : V g} (h : point b u = point b v) (hl : l ∈ lattice b) :
    character u l = character v l := by
  have hp : -u + v ∈ periods b := QuotientAddGroup.eq.mp h
  calc
    _ = character (u + (-u + v)) l := by rw [char_add, char_period hp hl, mul_one]
    _ = _ := by simp

lemma universal (b : Marking g) : LineBundle b U := by
  constructor
  · intro m _
    constructor
    · unfold U
      simp only [B, ev, map_sum, map_mul, starRingEnd_self_apply]
      fun_prop
    · exact fun p => Complex.exp_ne_zero _
  · intro m n hm hn p
    have h := char_period hm.2 hn.1
    rw [char_eq] at h
    unfold U
    rw [← one_mul (Complex.exp _ * Complex.exp _), ← h, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [B, Prod.fst_add, Prod.snd_add, ev_add, ev_right, map_add]
    ring

lemma normalized (b : Marking g) : IdentityClass b U := by
  refine ⟨U, fun _ => 1, B, universal b, ⟨differentiable_const _, fun _ => one_ne_zero⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; simp
  · intro p q r
    simp only [B, Prod.fst_add, Prod.snd_add, ev_add, ev_right, map_add]
    ring
  · intro c p q
    simp only [B, ev, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, starRingEnd_self_apply, mul_add, Finset.mul_sum, mul_assoc]
    simp [mul_left_comm]
  · intro p q
    simp [B, add_comm]
  · intro p q
    simp [B, sub_eq_add_neg]
  · intro m _
    simp [U, B, Complex.norm_exp]
    ring_nf
  · intro m _ p
    simp [U, B, mul_add, Complex.exp_add]

lemma point_cont (b : Marking g) : Continuous (point b) := by
  change Continuous (fun x : V g => (x : Dual b))
  exact continuous_quot_mk

lemma translation (b : Marking g) (a : V g) :
    ∃ Φ : TopCat.of (Dual b) ⟶ TopCat.of (Dual b),
      (∀ w : Dual b, Φ w = point b a + w) ∧
      HomologicalComplex.homologyMap (integralChains.map Φ) 1 = 𝟙 _ := by
  let Φ := TopCat.ofHom (X := Dual b) (Y := Dual b) ⟨fun w => point b a + w, by fun_prop⟩
  refine ⟨Φ, fun _ => rfl, ?_⟩
  have hc := point_cont b
  let H : TopCat.Homotopy (𝟙 (TopCat.of (Dual b))) Φ :=
    { toFun := fun t => point b ((t.1 : ℝ) • a) + t.2
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp
      map_one_left := by intro x; simp [Φ] }
  have he := H.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) 1
  unfold integralChains
  rw [← he, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

/-- 每个实线性泛函都可写成反线性泛函的虚部。 -/
lemma realize (L : V g →ₗ[ℝ] ℝ) : ∃ a : V g, ∀ z, (ev a z).im = L z := by
  let e : Fin g → V g := fun i => Pi.single i 1
  let f : Fin g → V g := fun i => Pi.single i Complex.I
  refine ⟨fun i => ⟨-L (f i), L (e i)⟩, fun z => ?_⟩
  have hz : ∑ i, ((z i).re • e i + (z i).im • f i) = z := by
    funext j
    simp only [e, f, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_ite, smul_zero, Finset.sum_add_distrib]
    simp [Complex.real_smul, Complex.re_add_im]
  conv_rhs => rw [← hz]
  rw [map_sum]
  simp only [ev, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_add, map_smul, Complex.mul_im]
  ring

lemma lift_char (b : Marking g) (c : V g → ℂ)
    (hc : ∀ l ∈ lattice b, ‖c l‖ = 1)
    (ha : ∀ l ∈ lattice b, ∀ k ∈ lattice b, c (l + k) = c l * c k) :
    ∃ a : V g, ∀ l ∈ lattice b, c l = character a l := by
  let L := b.constr ℝ (fun i => (c (b i)).arg / (2 * Real.pi))
  obtain ⟨a, h⟩ := realize L
  have hne (l) (hl : l ∈ lattice b) : c l ≠ 0 := norm_ne_zero_iff.mp (by rw [hc l hl]; norm_num)
  have h0 : c 0 = character a 0 := by
    have ht := ha 0 (zero_mem _) 0 (zero_mem _)
    rw [zero_add] at ht
    have he : c 0 = 1 := mul_left_cancel₀ (hne 0 (zero_mem _)) (by rw [mul_one]; exact ht.symm)
    simp [he, character]
  refine ⟨a, fun l hl => ?_⟩
  induction hl using AddSubgroup.closure_induction with
  | mem l hl =>
    obtain ⟨i, rfl⟩ := hl
    have he := Complex.norm_mul_exp_arg_mul_I (c (b i))
    rw [hc _ (AddSubgroup.subset_closure (Set.mem_range_self i)), Complex.ofReal_one, one_mul] at he
    unfold character
    rw [h, show L (b i) = _ from b.constr_basis ℝ _ i]
    refine he.symm.trans ?_
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  | zero => exact h0
  | add x y hx hy ix iy => rw [ha x hx y hy, ix, iy, char_right]
  | neg x hx ix =>
    apply mul_left_cancel₀ (hne x hx)
    calc
      _ = c (x + -x) := (ha x hx _ (neg_mem hx)).symm
      _ = character a (x + -x) := by simpa using h0
      _ = _ := by rw [char_right, ix]

def gauge (w z : V g) := Complex.exp (-Real.pi * conj (ev w z))

lemma gauge_frame (w : V g) : Frame (gauge w) := by
  constructor
  · unfold gauge
    simp only [ev, map_sum, map_mul, starRingEnd_self_apply]
    fun_prop
  · exact fun z => Complex.exp_ne_zero _

lemma gauge_eq (w z l : V g) :
    gauge w (z + l) * Complex.exp (Real.pi * ev w l) = character w l * gauge w z := by
  rw [char_eq]
  unfold gauge
  rw [← Complex.exp_add, ← Complex.exp_add, ev_right, map_add]
  congr 1
  ring

lemma universal_slice (b : Marking g) (w : V g) : Slice b U w w := by
  refine ⟨gauge w, gauge_frame w, fun l _ z => ?_⟩
  simpa [U, B] using gauge_eq w z l

lemma slice_period {l : V g} (hl : l ∈ lattice b) : Period b (l, 0) :=
  ⟨hl, zero_mem _⟩

/-- 从陈类恢复沿第一因子的指数，再将零点切片的酉特征标提升为平移量 a。 -/
lemma slices {P : Factor g} (h : IdentityClass b P) :
    ∃ a : V g, ∀ w v, point b v = point b a + point b w → Slice b P w v := by
  obtain ⟨Q, D, H, hQ, hD, hPQ, _, hs, _, hi, hn, hF⟩ := h
  have hH (z w l : V g) : H (z,w) (l,0) = ev w l := by
    apply Complex.ext
    · rw [← Complex.I_mul_im, ← hs, hi]
      have sm (c : ℂ) : ev (c • w) l = c * ev w l := by
        simp [ev, Finset.mul_sum, mul_assoc]
      simp [sm]
    · simp [hi]
  obtain ⟨a, ha⟩ := lift_char b (fun l => Q (l, 0) 0) (by
    intro l hl
    rw [hn _ (slice_period hl), hH]
    simp) (by
    intro l hl k hk
    have he := hQ.2 _ _ (slice_period hl) (slice_period hk) 0
    rw [zero_add, hF _ (slice_period hl) (k, 0), hH] at he
    simpa using he)
  refine ⟨a, fun w v hv => ?_⟩
  refine ⟨fun z => gauge w z * D (z, w), ⟨?_, ?_⟩, ?_⟩
  · have h1 := (gauge_frame w).1
    have h2 := hD.1
    fun_prop
  · exact fun z => mul_ne_zero ((gauge_frame w).2 z) (hD.2 _)
  · intro l hl z
    rw [← map_add] at hv
    have he := hPQ _ (slice_period hl) (z, w)
    rw [hF _ (slice_period hl), hH, ha l hl] at he
    simp only [Prod.mk_add_mk, add_zero] at he
    rw [mul_assoc, he, char_point hv hl, char_add]
    linear_combination (character a l * D (z,w)) * gauge_eq w z l

/-- 模长具有格周期，故可在包含基本域的闭球上取界，再应用 Liouville 定理。 -/
lemma unitary_constant (b : Marking g) (F : V g → ℂ) (h : Differentiable ℂ F)
    (hp : ∀ l ∈ lattice b, ∀ z, ‖F (z + l)‖ = ‖F z‖) (z : V g) : F z = F 0 := by
  apply h.apply_eq_apply_of_bounded
  have hc := (isCompact_closedBall (0 : V g) (∑ i, ‖b i‖)).image h.continuous
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hl : (ZSpan.floor b x : V g) ∈ lattice b := by
    rw [lattice, ← Submodule.span_int_eq_addSubgroupClosure]
    exact (ZSpan.floor b x).property
  have he := hp _ hl (ZSpan.fract b x)
  rw [ZSpan.fract_apply, sub_add_cancel] at he
  rw [he]
  apply hC
  refine ⟨ZSpan.fract b x, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ZSpan.norm_fract_le b x

lemma point_of_char {u v : V g} (h : ∀ l ∈ lattice b, character (-u + v) l = 1) :
    point b u = point b v := by
  apply QuotientAddGroup.eq.mpr
  intro l hl
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (h l hl)
  refine ⟨k, ?_⟩
  have hi := congrArg Complex.im hk
  norm_num [Complex.mul_re, Complex.mul_im] at hi
  apply mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  linear_combination hi

lemma unique_slice {P : Factor g} {w u v : V g}
    (hu : Slice b P w u) (hv : Slice b P w v) : point b u = point b v := by
  obtain ⟨f, hf, hfu⟩ := hu
  obtain ⟨k, hk, hkv⟩ := hv
  let F : V g → ℂ := fun z => k z / f z
  have hd : Differentiable ℂ F := by
    unfold F
    simp only [div_eq_mul_inv]
    exact hk.1.mul (hf.1.inv hf.2)
  have ht (l) (hl : l ∈ lattice b) (z) : F (z+l) = character (-u+v) l * F z := by
    have he : character (-u+v) l * character u l = character v l := by
      rw [← char_add, show -u + v + u = v by abel]
    unfold F
    rw [← mul_div_assoc, div_eq_div_iff (hf.2 _) (hf.2 _)]
    apply mul_left_cancel₀ (show character v l ≠ 0 from Complex.exp_ne_zero _)
    calc
      _ = k (z+l) * (character (-u+v) l * character u l * f z) := by rw [he]; ring
      _ = character (-u+v) l * (k (z+l) * P (l,0) (z,w)) * f (z+l) := by
        rw [mul_assoc (character _ _), ← hfu l hl z]
        ring
      _ = _ := by rw [hkv l hl z]; ring
  have hp (l) (hl : l ∈ lattice b) (z) : ‖F (z+l)‖ = ‖F z‖ := by
    rw [ht l hl, norm_mul]
    simp [character, Complex.norm_exp]
  apply point_of_char
  intro l hl
  apply mul_right_cancel₀ (show F 0 ≠ 0 from div_ne_zero (hk.2 _) (hf.2 _))
  rw [← ht l hl, one_mul, unitary_constant b F hd hp (0 + l)]

end PoincareProof

open PoincareProof in
theorem OMA.solution : type_of% @OMA.S_mo_117196_c2.main := by
  intro g b
  refine ⟨⟨U, universal b, normalized b, ?_, universal_slice b⟩, ?_⟩
  · intro u _ w
    simp [U, B]
  · intro P _ h
    obtain ⟨a, ha⟩ := slices h
    obtain ⟨Φ, hΦ, hom⟩ := translation b a
    refine ⟨Φ, ?_, hom⟩
    intro w v
    rw [hΦ]
    refine ⟨ha w v, fun hv => ?_⟩
    exact (unique_slice hv (ha w (a+w) (map_add _ _ _))).trans (map_add _ _ _)
