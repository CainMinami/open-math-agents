import OMAStatements.S_mo_208993_c2

open OMA.S_mo_208993_c2 Real Filter Set
open scoped Topology ContDiff

noncomputable section
namespace EllipticExample

/- 在 y = 1 处令一阶扰动为 cos b，二阶扰动使参考形式的
   第一对角元等于 sin² b + 1/4，混合项等于 −sin b。归一化的二次项来自纤维上的 Dirichlet 能量。 -/
def refPot (y b : ℝ) : ℝ :=
  (y - 1) * cos b + (y - 1)^2 * (5 / 8 - cos b - (cos b)^2 / 2)

def flatPot (y _ : ℝ) : ℝ :=
  -(y - 1)^2 / 8 + (y - 1)^3 - 5 * (y - 1)^4 / 8

lemma compactFiber (L : PeriodPair) : CompactSpace (ℂ ⧸ L.lattice) := by
  let B := Metric.closedBall (0 : ℂ) (∑ i, ‖L.basis i‖)
  have heq : L.lattice.mkQ '' B = univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L.lattice q
    refine ⟨ZSpan.fract L.basis z, ?_, ?_⟩
    · simpa only [B, Metric.mem_closedBall, dist_zero_right] using ZSpan.norm_fract_le L.basis z
    · apply (Submodule.Quotient.eq L.lattice).mpr
      rw [ZSpan.fract_apply, sub_right_comm, sub_self, zero_sub]
      apply L.lattice.neg_mem
      exact L.lattice_eq_span_range_basis.symm ▸ (ZSpan.floor L.basis z).property
  apply isCompact_univ_iff.mp
  rw [← heq]
  exact (isCompact_closedBall _ _).image L.lattice.continuous_mkQ

lemma indep (τ : ℂ) (hy : 0 < τ.im) :
    LinearIndependent ℝ ![(↑(2 * π) : ℂ), ↑(2 * π) * τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hp : (2 : ℝ) * π ≠ 0 := by positivity
  have ht := congrArg Complex.im h
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, zero_mul, add_zero,
    Complex.zero_im, mul_zero, zero_add] at ht
  have ht0 : t = 0 := (mul_eq_zero.mp ht).resolve_right (mul_ne_zero hp hy.ne')
  subst t
  have hs := congrArg Complex.re h
  simp only [zero_smul, add_zero, Complex.smul_re, smul_eq_mul, Complex.ofReal_re, Complex.zero_re] at hs
  exact ⟨(mul_eq_zero.mp hs).resolve_right hp, rfl⟩

lemma descent (τ : ℂ) (hy : 0 < τ.im) (f : Profile)
    (hf : ∀ b : ℝ, ∀ n : ℤ, f τ.im (b + n * (2 * π)) = f τ.im b) :
    Descends f τ ⟨_, _, indep τ hy⟩ := by
  intro p hp z
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hp
  change let d := ((m : ℂ) * ↑(2 * π) + (n : ℂ) * (↑(2 * π) * τ)).im / τ.im
         potential f τ.im (z + ((m : ℂ) * ↑(2 * π) + (n : ℂ) * (↑(2 * π) * τ))).im =
           potential f τ.im z.im + d * z.im + τ.im * d ^ 2 / 2
  simp only [potential, Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
    Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero, zero_add]
  rw [add_div, show (n : ℝ) * (2 * π * τ.im) / τ.im = n * (2 * π) by field_simp, hf]
  field_simp
  ring

lemma along (f : Profile) (b : ℝ) :
    (fun t => potential f t (b * t)) = fun t => t * (b ^ 2 / 2 + f t b) := by
  funext t
  by_cases h : t = 0
  · simp [potential, h]
  · simp [potential, mul_div_cancel_right₀ b h]

def a (y : ℝ) := y - 1 - (y - 1)^2
def d (y : ℝ) := -(y - 1)^2 / 2

/- 计算参考形式在变动标架下的三个系数。 -/
set_option maxHeartbeats 1000000 in
lemma firstRef (y : ℝ) (hy : 0 < y) :
    deriv (potential refPot y) = fun w =>
      w / y - sin (w / y) * (a y + 2 * d y * cos (w / y)) := by
  funext w
  unfold potential refPot a d
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_fun_sub,
    deriv_div_const, deriv_fun_pow, _root_.deriv_cos, deriv_id'', deriv_const]
  norm_num
  generalize w / y = b
  field_simp
  ring

def density (y c : ℝ) := 1 + 2 * d y - a y * c - 4 * d y * c ^ 2

set_option maxHeartbeats 1000000 in
lemma vertRef (y b : ℝ) (hy : 0 < y) :
    vertical refPot y b = density y (cos b) / y := by
  rw [vertical, firstRef y hy]
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_fun_sub,
    deriv_div_const, _root_.deriv_cos, _root_.deriv_sin, deriv_id'', deriv_const, mul_div_cancel_right₀ b hy.ne']
  unfold density
  field_simp
  ring_nf
  rw [Real.sin_sq]
  ring

def crossCoeff (y c : ℝ) := 1 - 2 * (y - 1) - 2 * (y - 1) * c
def baseCoeff (y c : ℝ) := 2 * c + (6 * y - 4) * (5 / 8 - c - c^2 / 2)

lemma mixRef (y b : ℝ) (hy : 0 < y) :
    mixed refPot y b = -sin b * crossCoeff y (cos b) := by
  have he : (fun t => deriv (potential refPot t) (b * t)) =ᶠ[𝓝 y]
      (fun t => b - sin b * (a t + 2 * d t * cos b)) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    simp only [firstRef t ht, mul_div_cancel_right₀ b ht.ne']
  rw [mixed, he.deriv_eq]
  unfold a d crossCoeff
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_fun_sub, deriv.fun_neg,
    deriv_div_const, deriv_fun_pow, deriv_id'', deriv_const]
  ring

lemma derivLeftMul (c x : ℝ) : deriv (HMul.hMul c : ℝ → ℝ) x = c :=
  deriv_const_mul_id c

set_option maxHeartbeats 1000000 in
lemma baseRef (y b : ℝ) : baseEntry refPot y b = baseCoeff y (cos b) := by
  rw [baseEntry, along]
  let C := 5 / 8 - cos b - cos b ^ 2 / 2
  have hd : deriv (fun t : ℝ => t * (b ^ 2 / 2 + refPot t b)) =
      fun t => b ^ 2 / 2 + (2 * t - 1) * cos b + (3 * t ^ 2 - 4 * t + 1) * C := by
    funext t
    unfold refPot C
    simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_fun_sub,
      deriv_fun_pow, deriv_id'', deriv_const]
    ring
  rw [hd]
  unfold baseCoeff C
  simp (disch := fun_prop) only [derivLeftMul, deriv_fun_mul, deriv_fun_add, deriv_fun_sub,
    deriv_fun_pow, deriv_id'', deriv_const]
  ring

lemma firstFlat (y : ℝ) (hy : 0 < y) :
    deriv (potential flatPot y) = fun w => w / y := by
  funext w
  unfold potential flatPot
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_div_const, deriv_fun_pow,
    deriv_id'', deriv_const]
  norm_num
  field_simp

lemma vertFlat (y b : ℝ) (hy : 0 < y) :
    vertical flatPot y b = 1 / y := by
  rw [vertical, firstFlat y hy, deriv_div_const, deriv_id'']

lemma mixFlat (y b : ℝ) (hy : 0 < y) : mixed flatPot y b = 0 := by
  have he : (fun t => deriv (potential flatPot t) (b * t)) =ᶠ[𝓝 y] (fun _ => b) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    simp only [firstFlat t ht, mul_div_cancel_right₀ b ht.ne']
  rw [mixed, he.deriv_eq, deriv_const]

set_option maxHeartbeats 1000000 in
lemma baseFlat (b : ℝ) : baseEntry flatPot 1 b = -(1 / 4) := by
  rw [baseEntry, along]
  have hd : deriv (fun t : ℝ => t * (b ^ 2 / 2 + flatPot t b)) =
      fun t => b ^ 2 / 2 + flatPot t b +
        t * (-(t - 1) / 4 + 3 * (t - 1)^2 - 5 * (t - 1)^3 / 2) := by
    funext t
    unfold flatPot
    simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_fun_sub, deriv.fun_neg,
      deriv_div_const, deriv_fun_pow, deriv_id'', deriv_const]
    ring
  rw [hd]
  unfold flatPot
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_fun_sub, deriv.fun_neg,
    deriv_div_const, deriv_fun_pow, deriv_id'', deriv_const]
  norm_num

/- 用 cos b 的紧值域给出对整条纤维一致的正定邻域。 -/
def detNumerator (y c : ℝ) : ℝ :=
  baseCoeff y c * density y c - y * ((1 - c ^ 2) * (crossCoeff y c) ^ 2)

lemma positiveStrip :
    ∃ S : Set ℝ, IsOpen S ∧ 1 ∈ S ∧ ∀ y ∈ S, 0 < y ∧ Kahler refPot y := by
  let N : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < density p.1 p.2 ∧ 0 < detNumerator p.1 p.2}
  have hN : IsOpen N := by
    have hc : Continuous (fun p : ℝ × ℝ => density p.1 p.2) := by
      unfold density a d
      fun_prop
    have hd : Continuous (fun p : ℝ × ℝ => detNumerator p.1 p.2) := by
      unfold detNumerator baseCoeff density crossCoeff a d
      fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const hd))
  have hsub : ({1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ N := by
    rintro ⟨y,c⟩ ⟨hy, _⟩
    change y = 1 at hy
    subst y
    have he : detNumerator 1 c = 1 / 4 := by
      unfold detNumerator baseCoeff density crossCoeff a d
      ring
    change 0 < (1 : ℝ) ∧ 0 < density 1 c ∧ 0 < detNumerator 1 c
    rw [he]
    norm_num [density, a, d]
  obtain ⟨S, T, hS, _, hs, ht, hst⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hN hsub
  refine ⟨S, hS, hs (mem_singleton 1), ?_⟩
  intro y hy
  have hpos : ∀ b, 0 < y ∧ 0 < density y (cos b) ∧ 0 < detNumerator y (cos b) :=
    fun b => hst (show (y, cos b) ∈ S ×ˢ T from ⟨hy, ht ⟨neg_one_le_cos b, cos_le_one b⟩⟩)
  refine ⟨(hpos 0).1, ?_⟩
  intro b
  obtain ⟨hy', hv, hd⟩ := hpos b
  rw [vertRef y b hy', mixRef y b hy', baseRef, mul_pow, neg_sq, Real.sin_sq,
    ← mul_div_assoc]
  refine ⟨div_pos hv hy', (lt_div_iff₀ hy').mpr ?_⟩
  rw [mul_comm _ y]
  exact sub_pos.mp hd

/- 参考扰动作为 c = cos b 的多项式，其一次、二次系数为 A 和 D。
   校正后的常数项由带权零均值条件确定。下列原函数直接验证这个条件。 -/
def shift (A D : ℝ) := (D - A^2 - D^2) / 2

def primitive (A D b : ℝ) : ℝ :=
  sin b * (-A * (shift A D + 1 + 2 * D) + 10 * A * D / 3
    - shift A D * (1 + 2 * D) * cos b
    + 5 * A * D / 3 * (cos b)^2 + D^2 * (cos b)^3)

set_option maxHeartbeats 1000000 in
lemma primitiveDeriv (A D b : ℝ) :
    HasDerivAt (primitive A D)
      ((shift A D - A * cos b - D * (cos b)^2) *
        (1 + 2 * D - A * cos b - 4 * D * (cos b)^2)) b := by
  have hp : DifferentiableAt ℝ (primitive A D) b := by
    unfold primitive
    fun_prop
  apply hp.hasDerivAt.congr_deriv
  unfold primitive
  simp (disch := fun_prop) only [deriv_fun_mul, deriv_fun_add, deriv_fun_sub,
    deriv_fun_pow, Real.deriv_sin, Real.deriv_cos, deriv_const]
  unfold shift
  ring_nf
  rw [Real.sin_sq]
  ring

lemma normalized (y : ℝ) (hy : 0 < y) : SemiRicciFlat refPot flatPot y := by
  refine ⟨fun b => vertFlat y b hy, ?_⟩
  have he : ∀ b, y * vertical refPot y b = density y (cos b) := by
    intro b
    rw [vertRef y b hy, mul_div_cancel₀ _ hy.ne']
  simp_rw [he]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b => y * primitive (a y) (d y) b)]
  · simp [primitive, Real.sin_two_pi]
  · intro b _
    apply ((primitiveDeriv (a y) (d y) b).const_mul y).congr_deriv
    have hdiff : flatPot y b - refPot y b =
        shift (a y) (d y) - a y * cos b - d y * (cos b)^2 := by
      unfold refPot flatPot shift a d
      ring
    rw [hdiff, density, ← mul_assoc y]
  · apply Continuous.intervalIntegrable
    unfold flatPot refPot density
    fun_prop

end EllipticExample
open EllipticExample

theorem OMA.solution : type_of% @OMA.S_mo_208993_c2.main := by
  obtain ⟨S, hs, hone, hS⟩ := positiveStrip
  refine ⟨Complex.im ⁻¹' S, refPot, flatPot, hs.preimage Complex.continuous_im, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hone
  · unfold refPot
    fun_prop
  · unfold flatPot
    fun_prop
  · intro τ hτ
    obtain ⟨hy, hk⟩ := hS τ.im hτ
    refine ⟨hy, ⟨⟨_, _, indep τ hy⟩, rfl, rfl, compactFiber _, ?_, ?_⟩, hk, normalized τ.im hy⟩
    · apply descent τ hy
      intro b n
      unfold refPot
      rw [Real.cos_add_int_mul_two_pi]
    · exact descent τ hy flatPot (fun _ _ => rfl)
  · refine ⟨Complex.I, by simpa using hone, 0, ?_⟩
    rw [horizontal, Complex.I_im, mixFlat 1 0 one_pos, baseFlat]
    norm_num
