import OMAStatements.S_mo_120901_c2

/-!
取方格复环面作用于自身。次数一的 theta 线丛在实半周期平移下甚至不与其拉回
全纯同构。若有提升，它在复平面上的乘子 a 是整函数，模长下降到紧环面，
从而由 Liouville 定理为常数。但沿虚周期它会变号，与可逆性矛盾。
-/

open OMA.S_mo_120901_c2 Complex Filter Topology
open scoped Real

noncomputable section
namespace SquareTorus

abbrev C := AddCircle (1 : ℝ)
abbrev X := Multiplicative (C × C)

def q (z : ℂ) : X := Multiplicative.ofAdd ((z.re : C), (z.im : C))

lemma q_add (z w : ℂ) : q (z + w) = q z * q w := rfl

lemma q_surj : Function.Surjective q := by
  intro x
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective x.toAdd.1
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective x.toAdd.2
  exact ⟨⟨r,s⟩, congrArg Multiplicative.ofAdd (Prod.ext hr hs)⟩

lemma q_local : IsLocalHomeomorph q := by
  have h : IsLocalHomeomorph (fun p : ℝ × ℝ => ((p.1 : C), (p.2 : C))) := by
    intro p
    obtain ⟨e, he, ae⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) p.1
    obtain ⟨f, hf, af⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) p.2
    refine ⟨e.prod f, ⟨he, hf⟩, ?_⟩
    funext y
    exact Prod.ext (congrFun ae y.1) (congrFun af y.2)
  exact h.comp equivRealProdCLM.toHomeomorph.isLocalHomeomorph

lemma period {z w : ℂ} (h : q z = q w) :
    ∃ m n : ℤ, w = z + (m : ℂ) + (n : ℂ) * I := by
  have hr : ((w.re - z.re : ℝ) : C) = 0 :=
    sub_eq_zero.mpr (congrArg (fun x : X => x.toAdd.1) h.symm)
  have hi : ((w.im - z.im : ℝ) : C) = 0 :=
    sub_eq_zero.mpr (congrArg (fun x : X => x.toAdd.2) h.symm)
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hr
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hi
  simp only [zsmul_eq_mul, mul_one] at hm hn
  refine ⟨m, n, ?_⟩
  apply Complex.ext <;> simp <;> linarith

lemma translate (g : X) {z w : ℂ} (h : g • q z = q w) (t : ℂ) :
    q (t + (w - z)) = g • q t := by
  change g * q z = q w at h
  change _ = g * q t
  have e : q (w - z) * q z = q w := by rw [← q_add, sub_add_cancel]
  rw [q_add, mul_comm, mul_right_cancel (e.trans h.symm)]

def phase (z n : ℂ) : ℂ := -π * I * n * (n * I + 2 * z)
def factor (z w : ℂ) : ℂ := exp (phase z (w - z).im)

lemma factor_self (z : ℂ) : factor z z = 1 := by simp [factor, phase]

lemma factor_mul {z w u : ℂ} (h : q z = q w) (k : q w = q u) :
    factor w u * factor z w = factor z u := by
  obtain ⟨m, n, hw⟩ := period h
  obtain ⟨a, b, hu⟩ := period k
  have e : (w - z).im = (n : ℝ) := by rw [hw]; simp
  have f : (u - w).im = (b : ℝ) := by rw [hu]; simp
  have d : (u - z).im = (b : ℝ) + n := by rw [← f, ← e]; simp
  unfold factor
  rw [e, f, d, ← exp_add, hw]
  push_cast
  have key : phase (z + m + n * I) b + phase z n =
      phase z (b + n) + ((-(m*b) : ℤ) : ℂ) * (2 * π * I) := by
    unfold phase
    push_cast
    ring
  rw [key, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

def theta : HolBundle X Unit ℂ ℂ where
  U _ := Set.univ
  p _ := q
  isOpen _ := isOpen_univ
  localChart _ := q_local.isLocalHomeomorphOn
  cover x := by
    obtain ⟨z, hz⟩ := q_surj x
    exact ⟨(), z, trivial, hz⟩
  T _ _ z w := factor z w • LinearMap.id
  unit _ z _ v := by change factor z z * v = v; rw [factor_self, one_mul]
  cocycle _ _ _ z w u _ _ _ h k v := by
    change factor w u * (factor z w * v) = factor z u * v
    rw [← mul_assoc, factor_mul h k]
  overlap _ _ z w _ _ h := by
    refine ⟨fun t => t + (w - z), by ring, Eventually.of_forall fun t => ⟨trivial, ?_⟩,
      by fun_prop, fun v => ?_⟩
    · simpa using translate 1 (z := z) (w := w) (by simpa using h) t
    · change DifferentiableAt ℂ (fun t => factor t (t + (w - z)) * v) z
      simp only [factor, add_sub_cancel_left, phase]
      fun_prop

lemma hol : theta.baseHol X := by
  intro g i j z w _ _ h
  exact ⟨fun t => t + (w - z), by ring,
    Eventually.of_forall fun t => ⟨trivial, translate g h t⟩, by fun_prop⟩

/-- Jacobi theta 函数按上述余循环变换。将级数指标平移 n，实周期贡献为 1。 -/
lemma theta_glue {z w : ℂ} (h : q z = q w) :
    factor z w * jacobiTheta₂ z I = jacobiTheta₂ w I := by
  obtain ⟨m, n, rfl⟩ := period h
  have d : (z + m + n * I - z).im = (n : ℝ) := by simp
  unfold factor
  rw [d, ofReal_intCast]
  conv_lhs => rw [jacobiTheta₂, ← tsum_mul_left, ← (Equiv.addRight n).tsum_eq]
  unfold jacobiTheta₂
  refine tsum_congr fun k => ?_
  simp only [jacobiTheta₂_term, (show (Equiv.addRight n) k = k + n from rfl), Int.cast_add, ← exp_add]
  have eq : 2 * π * I * k * (z + m + n * I) + π * I * (k : ℂ) ^ 2 * I =
      (phase z n + (2 * π * I * (k + (n : ℂ)) * z + π * I * (k + (n : ℂ)) ^ 2 * I)) +
        ((k*m : ℤ) : ℂ) * (2 * π * I) := by
    unfold phase
    push_cast
    ring
  conv_rhs => rw [eq, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma theta_at_zero : jacobiTheta₂ 0 I ≠ 0 := by
  rw [← jacobiTheta_eq_jacobiTheta₂]
  intro he
  have h := norm_jacobiTheta_sub_one_le (τ := I) (by simp)
  simp only [he, zero_sub, norm_neg, norm_one, I_im, mul_one] at h
  have small : Real.exp (-π) < 1 / 3 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [Real.add_one_le_exp π, Real.pi_gt_three])
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h
  linarith

/-- 反例有非零全纯截面。 -/
lemma hasSections : Nontrivial theta.sections := by
  let s : theta.sections := ⟨fun _ z => jacobiTheta₂ z I,
    fun _ _ h => (h trivial).elim,
    fun _ z _ => differentiableAt_jacobiTheta₂_fst z (by simp),
    fun _ _ _ _ _ _ h => theta_glue h⟩
  exact ⟨s, 0, fun h => theta_at_zero (congrArg (fun t : theta.sections => t.val () 0) h)⟩

/-- 模长沿 q 的纤维不变的整函数是常数。 -/
lemma constant {a : ℂ → ℂ} (ha : Differentiable ℂ a)
    (hn : ∀ z w, q z = q w → ‖a z‖ = ‖a w‖) (z w : ℂ) : a z = a w := by
  let r := Function.surjInv q_surj
  let b : X → ℝ := fun x => ‖a (r x)‖
  have hb : ∀ t, b (q t) = ‖a t‖ := fun t => hn _ _ (Function.surjInv_eq q_surj _)
  have hc : Continuous b := by
    apply (q_local.isOpenMap.isQuotientMap q_local.continuous q_surj).continuous_iff.mpr
    rw [show b ∘ q = fun t => ‖a t‖ from funext hb]
    exact ha.continuous.norm
  obtain ⟨R, hR⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  apply ha.apply_eq_apply_of_bounded _ z w
  refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hR ⟨q t, Set.mem_univ _, hb t⟩

def half : ℂ := 1 / 2
def g : X := q half

lemma action (z : ℂ) : g • q z = q (z + half) := by
  rw [add_comm, q_add]
  rfl

def twist (z w : ℂ) : ℂ := exp (-(π * I) * (w - z).im)

lemma shifted (z w : ℂ) :
    factor (z + half) (w + half) = factor z w * twist z w := by
  unfold factor twist phase half
  rw [add_sub_add_right_eq_sub, ← exp_add]
  congr 1
  ring

variable (L : Linearization X theta)

def a (z : ℂ) : ℂ := L.A g () () z (z + half) 1

lemma entire : Differentiable ℂ (a L) := by
  intro z
  exact L.hol g () () z (fun t => t + half) trivial (by fun_prop)
    (Eventually.of_forall fun t => ⟨trivial, (action t).symm⟩) 1

/-- 先换坐标再平移与先平移再换坐标必须给出同一个纤维映射。 -/
lemma transform (z w : ℂ) (h : q z = q w) : a L w = twist z w * a L z := by
  have k : q (z + half) = q (w + half) := by rw [q_add, q_add, h]
  have left := L.mul g 1 () () () z w (w + half) trivial trivial trivial
    ((one_smul X (q z)).trans h) (action w) 1
  have right := L.mul 1 g () () () z (z + half) (w + half) trivial trivial trivial
    (action z) ((one_smul X _).trans k) 1
  rw [mul_one, L.one () () z w trivial trivial h] at left
  rw [one_mul, L.one () () (z + half) (w + half) trivial trivial k] at right
  have e := left.trans right.symm
  change L.A g () () w (w + half) (factor z w • (1 : ℂ)) =
    factor (z + half) (w + half) * a L z at e
  rw [map_smul, smul_eq_mul, shifted, mul_assoc] at e
  exact mul_left_cancel₀ (exp_ne_zero _) e

lemma nonzero (z : ℂ) : a L z ≠ 0 := by
  intro hz
  have e := L.mul g⁻¹ g () () () z (z + half) z trivial trivial trivial (action z)
    (by change g⁻¹ • q (z + half) = q z; rw [← action, inv_smul_smul]) 1
  rw [inv_mul_cancel, L.one () () z z trivial trivial rfl, theta.unit () z trivial] at e
  change L.A g⁻¹ () () (z + half) z (a L z) = 1 at e
  rw [hz, map_zero] at e
  exact zero_ne_one e

theorem obstruction : IsEmpty (Linearization X theta) := by
  refine ⟨fun L => ?_⟩
  have hn : ∀ z w, q z = q w → ‖a L z‖ = ‖a L w‖ := by
    intro z w h
    rw [transform L z w h, norm_mul]
    simp [twist, norm_exp]
  have h : q 0 = q I := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (by simp [q]) (by simp [q, AddCircle.coe_period])
  have e := transform L 0 I h
  rw [constant (entire L) hn I 0] at e
  have hs : twist 0 I = -1 := by simp [twist, exp_neg, exp_pi_mul_I]
  rw [hs, neg_one_mul] at e
  exact nonzero L 0 (by linear_combination e / 2)

theorem counterexample : Nontrivial theta.sections ∧ IsEmpty (Linearization X theta) :=
  ⟨hasSections, obstruction⟩

end SquareTorus

open SquareTorus in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120901_c2.main) := by
  intro H
  obtain ⟨L, _⟩ := H X X Unit ℂ ℂ theta hol
  exact counterexample.2.false L
